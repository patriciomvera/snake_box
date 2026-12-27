import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11544002650) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 131956697071716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839151171) (lf 134703462531104) (lf 5839151171) (lf 5839151171)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 126454307045478) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 963886874530332756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454570708) (lf 1130522265135022122) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178821) (lf 882806692101259286) (lf 3178821) (lf 3178821))) (node (node (lf 10134659219) (lf 123152416636968) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 1130485978969063432) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 1130522267282505802) (lf 195719848296484) (lf 195719848296484)) (node (lf 3449251) (lf 7969930278730879074340) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 7896161326730020814902) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163810721930) (lf 138001058529300) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669)) (lf 14228185172))) (node (node (node (lf 1335431) (lf 1573020) (lf 1335431) (lf 1335431)) (node (lf 95669055742090) (lf 117660629811286) (lf 95669055742090) (lf 95669055742090)) (node (lf 119311307415701) (lf 134702523777060) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 7453223277486374420500) (lf 3260687) (lf 3260687))) (node (node (lf 7526974222789667537028) (lf 954863182198259752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957927) (lf 9150611997831264501844) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338139) (lf 1103500667773452336) (lf 6510338139) (lf 6510338139)) (node (lf 3342673) (lf 936849887898239002) (lf 3342673) (lf 3342673))) (node (node (lf 85771907383428) (lf 15302230116) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369609413) (lf 1130507969201946632) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015)) (node (lf 11544002699) (lf 7969876236634862157862) (lf 11544002699) (lf 11544002699))) (node (node (lf 12819095703) (lf 8486529194683838267446) (lf 12819095703) (lf 12819095703)) (node (lf 8707800064226900869260) (lf 137998775877654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 8191291192222633558024) (lf 2040053) (lf 2040053)) (lf 131954281341040))) (node (node (node (lf 4630618117) (lf 12886179946) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 125357211336804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 1130496976098770982) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309861) (lf 972878684514615316) (lf 3309861) (lf 3309861))) (node (node (lf 1433739) (lf 112163071557672) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 9150611998930776129622) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018337) (lf 16443621560) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408225) (lf 999892582073188384) (lf 3408225) (lf 3408225))) (node (node (lf 963857191810515078) (lf 1117009267364134996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 98531217821735768159698950) (lf 1130485979237498892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 199018785882154) (lf 6051207670890045292552) (lf 199018785882154) (lf 199018785882154)) (node (lf 112155286634507) (lf 999913478834339920) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 12013854883) (lf 16644571256) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 7674512144379207122956) (lf 16712130743) (lf 16712130743)) (lf 7114276875))) (node (node (node (lf 319495) (lf 1026938373254447190) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 9150548943038434689100) (lf 16040452263) (lf 16040452263)) (node (lf 6510288983) (lf 1103503965637296166) (lf 6510288983) (lf 6510288983)) (node (lf 3260721) (lf 972859988789952534) (lf 3260721) (lf 3260721))) (node (node (lf 5435957257) (lf 963886874261880872) (lf 5435957257) (lf 5435957257)) (node (lf 106115624272048) (lf 131948912394330) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 1103500669115629636) (lf 6913040483) (lf 6913040483)) (node (lf 3441003) (lf 8191102056431446442020) (lf 3441003) (lf 3441003))) (node (node (lf 50029859659795) (lf 123157516910646) (lf 50029859659795) (lf 50029859659795)) (node (lf 1613961) (lf 1130525561656688652) (lf 1613961) (lf 1613961)) (node (lf 24696987696) (lf 972852292208558088) (lf 24696987696) (lf 24696987696)) (lf 12214951990)) (node (node (lf 125355399856260) (lf 14362165334) (lf 125355399856260) (lf 125355399856260)) (node (lf 132506252353743) (lf 1130517866014703642) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007277) (lf 8191093036038052151308) (lf 2007277) (lf 2007277)) (lf 1277992)))) (node (node (node (node (lf 286731) (lf 11544002666) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 16643981418) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 138002668584992) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 747678904554356756) (lf 3227913) (lf 3227913))) (node (node (lf 1206973497100812292) (lf 100067101294632) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 417811) (lf 8855401042256591503444) (lf 417811) (lf 417811)) (node (lf 1558297154224275482) (lf 138004682588202) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439))) (node (node (lf 10403111059) (lf 1117018059967332392) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 137997836353544) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1103500669920936016) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 828755801064947750) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 8855392018564662329398) (lf 2214846487) (lf 2214846487)) (node (lf 44535388921869) (lf 1130512368053829652) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 936849886690279432) (lf 2007219) (lf 2007219)) (lf 737291))) (node (node (node (lf 1597579) (lf 1278042) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 117660629942358) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 1103490771363348516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277079) (lf 1071946881200062484) (lf 3277079) (lf 3277079))) (node (node (lf 647185) (lf 1035927976698888232) (lf 647185) (lf 647185)) (node (lf 135802505339063) (lf 1117009263874359380) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376054863) (lf 138004682637360) (lf 6376054863) (lf 6376054863)) (node (lf 3490133) (lf 101166075904032) (lf 3490133) (lf 3490133))) (node (node (lf 954848892909928580) (lf 16644407416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 1103492968507588616) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 5534689829625983565832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 12886179847) (lf 8191291208715307974694) (lf 12886179847) (lf 12886179847))) (node (node (lf 6509830175) (lf 8855473083357955145782) (lf 6509830175) (lf 6509830175)) (node (lf 1695823) (lf 1130494776001740822) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 5534689831825006821388) (lf 991351) (lf 991351)) (lf 963886877550231636))) (node (node (node (lf 11074084997) (lf 1035940074951065676) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 136352327729258) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 138001058676774) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 123158187999272) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 9150666042126304673878) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315872) (lf 1130512370872401982) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375461) (lf 114361557975072) (lf 3375461) (lf 3375461))) (node (node (lf 2214780949) (lf 1035945573582946390) (lf 2214780949) (lf 2214780949)) (node (lf 15503909063) (lf 1130494775330652172) (lf 15503909063) (lf 15503909063)) (node (lf 15906676941) (lf 7305586267904576503816) (lf 15906676941) (lf 15906676941)) (node (lf 117653515862027) (lf 1071967775276744774) (lf 117653515862027) (lf 117653515862027))) (node (node (lf 8338730055520019054755) (lf 136353133035596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845519) (lf 134706147541014) (lf 16040845519) (lf 16040845519)) (node (lf 1117028512710705334) (lf 675616912067182604) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035951068658057312))) (node (node (node (lf 1368199) (lf 123155772080218) (lf 1368199) (lf 1368199)) (node (lf 62125695688745) (lf 8486511192379956658252) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120901717) (lf 1103478677137915946) (lf 8120901717) (lf 8120901717)) (node (lf 3391797) (lf 828752501456273430) (lf 3391797) (lf 3391797))) (node (node (lf 9731940489) (lf 1035944469373550632) (lf 9731940489) (lf 9731940489)) (node (lf 12953518256) (lf 9150612004428334268512) (lf 12953518256) (lf 12953518256)) (node (lf 7181492323) (lf 138004682801220) (lf 7181492323) (lf 7181492323)) (node (lf 3408241) (lf 7010555471708161441828) (lf 3408241) (lf 3408241))) (node (node (lf 10404368998033136959498) (lf 954868686333313078) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777801) (lf 1130485979774369812) (lf 1777801) (lf 1777801)) (node (lf 16175194289) (lf 828752500516749320) (lf 16175194289) (lf 16175194289)) (lf 918834388602028086)) (node (node (lf 56627600613411) (lf 15301640282) (lf 56627600613411) (lf 56627600613411)) (node (lf 132506252353741) (lf 134701180551200) (lf 132506252353741) (lf 132506252353741)) (node (lf 25636552798) (lf 7674638245168773726220) (lf 25636552798) (lf 25636552798)) (lf 117658213859368)))) (node (node (node (node (lf 548899) (lf 918834390011314230) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 112163071803468) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933972254741) (lf 138003608223776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 972858889278324756) (lf 3178765) (lf 3178765))) (node (node (lf 95118293082253) (lf 117659287601192) (lf 95118293082253) (lf 95118293082253)) (node (lf 417813) (lf 1080980466318393428) (lf 417813) (lf 417813)) (node (lf 15101305045) (lf 1130507971886301232) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 7969903249436533407766) (lf 3293511) (lf 3293511))) (node (node (lf 1220629) (lf 12215222326) (lf 1220629) (lf 1220629)) (node (lf 11953868503918561476612) (lf 1130494775062216712) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65427854647335) (lf 138004682899536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 8855401025763917086774) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082829) (lf 1103500665894404116) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 7969849198544423469064) (lf 2023603) (lf 2023603)) (lf 16644104312))) (node (node (node (lf 7158066364012550996100) (lf 1278058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 126456722931802) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1103496268921569316) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7231871355800711905300) (lf 3162395) (lf 3162395))) (node (node (lf 647215) (lf 14227767336) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 1080981565830021206) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269340878) (lf 138001998348358) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359067) (lf 972867685371379744) (lf 3359067) (lf 3359067))) (node (node (lf 3691241495) (lf 123158188621920) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172895966150788) (lf 1103500665089097736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 6493920521460625080328) (lf 2040039) (lf 2040039)) (node (lf 11543052299) (lf 972878686393663536) (lf 11543052299) (lf 11543052299))) (node (node (lf 2617548835) (lf 14228652116) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 6124985642184786214924) (lf 974951) (lf 974951)) (lf 1117009264881107028))) (node (node (node (lf 13221601413) (lf 116558702264404) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8486457149184428113996) (lf 11879702699) (lf 11879702699)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162411) (lf 8191327227616722354196) (lf 3162411) (lf 3162411))) (node (node (lf 7600842271574581133446) (lf 954875276826345512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1432179319744348190) (lf 1080987063388209242) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025212113) (lf 1103500668712976446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506533) (lf 130855037599776) (lf 3506533) (lf 3506533))) (node (node (lf 5972959255) (lf 1026943871886327904) (lf 5972959255) (lf 5972959255)) (node (lf 1630405) (lf 134702523580428) (lf 1630405) (lf 1630405)) (node (lf 131957436235982) (lf 693629111553441800) (lf 131957436235982) (lf 131957436235982)) (node (lf 131950455947304) (lf 8191327260602071187536) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 6778331173) (lf 126458065109076) (lf 6778331173) (lf 6778331173)) (node (lf 12396644407632502292496) (lf 1130494776270176282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161176) (lf 747674506507845644) (lf 206716307161176) (lf 206716307161176)) (lf 1117015861950873696))) (node (node (node (lf 2751602697) (lf 136349911810138) (lf 2751602697) (lf 2751602697)) (node (lf 11216124826914795094032) (lf 1026932872340865100) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043093) (lf 1103489672254357546) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359031) (lf 828753600967917590) (lf 3359031) (lf 3359031))) (node (node (lf 14026940553) (lf 117653784674344) (lf 14026940553) (lf 14026940553)) (node (lf 5033746499) (lf 8855473108646722584676) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103500669249847366) (lf 15504007363) (lf 15504007363)) (node (lf 3506545) (lf 936849888569327652) (lf 3506545) (lf 3506545))) (node (node (lf 85772310036618) (lf 1026926280371372086) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 8191093033839028895752) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 100061598367751)) (node (node (lf 56628540203047) (lf 16643981402) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948497) (lf 138000118136864) (lf 16174948497) (lf 16174948497)) (node (lf 3162371) (lf 8191327223218675843084) (lf 3162371) (lf 3162371)) (lf 126454307012648)))) (node (node (node (node (lf 1204357) (lf 1026920781068402742) (lf 1204357) (lf 1204357)) (node (lf 1342097980609806346) (lf 1026937276158738516) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531272257522401300) (lf 1130494776941264932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 112710479093893) (lf 11543593000) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 8855446078252865290324) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 1103492971191943216) (lf 14832803997) (lf 14832803997)) (node (lf 3342667) (lf 1071978767171960854) (lf 3342667) (lf 3342667))) (node (node (lf 696341) (lf 13691617356) (lf 696341) (lf 696341)) (node (lf 15369543875) (lf 1130500272620437512) (lf 15369543875) (lf 15369543875)) (node (lf 16040911075) (lf 138004682965080) (lf 16040911075) (lf 16040911075)) (node (lf 3506559) (lf 936849888703545382) (lf 3506559) (lf 3506559))) (node (node (lf 6375858207) (lf 8412724203990356328502) (lf 6375858207) (lf 6375858207)) (node (lf 114912724033677) (lf 134706147524628) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 1071964472581062664) (lf 1859795) (lf 1859795)) (lf 123158188318816))) (node (node (node (lf 2483101701) (lf 117660630351958) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1035951072483262560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 1130525563267301412) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244321) (lf 8191102047635353419796) (lf 3244321) (lf 3244321))) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 8855446079352376918102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 138002669437008) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490139) (lf 882796790993436704) (lf 3490139) (lf 3490139))) (node (node (lf 100615985488019) (lf 131954281644144) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027664488512300269574) (lf 134706147426312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549855972) (lf 7969660047360073564168) (lf 136355549855972) (lf 136355549855972)) (node (lf 12885229575) (lf 8191327243009885143088) (lf 12885229575) (lf 12885229575))) (node (node (lf 11476967587) (lf 15302393956) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 1130512368188047382) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647)) (lf 1026938371845161046))) (node (node (node (lf 7231862348606289805445) (lf 1080980469271363668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 963882476483821644) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 1103496269055787046) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 792716001010778134) (lf 3309867) (lf 3309867))) (node (node (lf 3288473613) (lf 1026932871938015272) (lf 3288473613) (lf 3288473613)) (node (lf 105565935550622) (lf 1080989262411497562) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095056) (lf 1103490773510832196) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424615) (lf 999917870841004064) (lf 3424615) (lf 3424615))) (node (node (lf 5972860937) (lf 12886392886) (lf 5972860937) (lf 5972860937)) (node (lf 1777863) (lf 1103490769752735756) (lf 1777863) (lf 1777863)) (node (lf 1080995317645164718) (lf 792708304429383688) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12886310919)) (node (node (lf 125905692565637) (lf 14362034262) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448525) (lf 1130507970409906202) (lf 14027448525) (lf 14027448525)) (node (lf 16711884985) (lf 909804095509102604) (lf 16711884985) (lf 16711884985)) (lf 1117019160485757030))) (node (node (node (lf 221195) (lf 1035953269090599012) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 8855473095452583051340) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 1103492970789290026) (lf 15101272277) (lf 15101272277)) (node (lf 3277119) (lf 7969759134248457289750) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 1117010363385823272) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 1130480481410842632) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 138004682817606) (lf 55531981545509) (lf 55531981545509)) (node (lf 3252619) (lf 7969876235535350530084) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 8412634131997808754742) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 1130496974890811412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 8191102041038283653128) (lf 811091) (lf 811091)) (lf 1080963975187660854)) (node (node (lf 88859811120685952419553286) (lf 131956428636256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 16845832224) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163)) (lf 1409180))))) (node (node (node (node (node (lf 155653) (lf 123156846313568) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 138001997414432) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 1400971) (lf 1080990364876013670) (lf 1400971) (lf 1400971)) (node (lf 1080961229026328720) (lf 8265105231896812109908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909905995) (lf 1103503965905731626) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195205) (lf 936849887629803542) (lf 3195205) (lf 3195205))) (node (node (lf 10403094675) (lf 1117015860944044072) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 1103466580228128776) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 1130525565817438282) (lf 15369789605) (lf 15369789605)) (node (lf 3473785) (lf 8191291207615796346916) (lf 3473785) (lf 3473785))) (node (node (lf 120956816359564) (lf 8412670160794827784246) (lf 120956816359564) (lf 120956816359564)) (node (lf 113263322349706) (lf 1130507970007253012) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056437) (lf 7969786148149640167432) (lf 2056437) (lf 2056437)) (lf 14227767307))) (node (node (node (lf 1597575) (lf 13691486284) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 1008923977160851542) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406084) (lf 1103486373316771876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293455) (lf 7674584206371291693076) (lf 3293455) (lf 3293455))) (node (node (lf 7527046280383705464964) (lf 963870381587218472) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957911) (lf 1035944469642133588) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338135) (lf 1103503966308384816) (lf 6510338135) (lf 6510338135)) (node (lf 3375445) (lf 8191210137324945391642) (lf 3375445) (lf 3375445))) (node (node (lf 954848892909928580) (lf 15436447846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674949) (lf 1103489669972656136) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959)) (node (lf 100066028216374) (lf 8191237165519779430438) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 14966579351) (lf 1026920777712959542) (lf 14966579351) (lf 14966579351)) (node (lf 8707854109071898132620) (lf 1103472078725873686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 8191327221019652587528) (lf 2007269) (lf 2007269)) (lf 136352327852152))) (node (node (node (lf 4630814725) (lf 136352328024184) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1080989267780304996) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 1103478676869480486) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162407) (lf 7453367392674450538516) (lf 3162407) (lf 3162407))) (node (node (lf 1695883) (lf 116561118134312) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1035945569153761366) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 16846274744) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440993) (lf 972874282441244704) (lf 3440993) (lf 3440993))) (node (node (lf 963870385950048390) (lf 117659287634006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15503777987) (lf 1130488178260787212) (lf 15503777987) (lf 15503777987)) (node (lf 1630361895557480490) (lf 6124994647185017716744) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 116557292929064) (lf 999917876880851032) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 15235080355) (lf 116561923440716) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 1130522263792844822) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975)) (lf 136348502523994))) (node (node (node (lf 581639) (lf 1035945572509204566) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 1026932871938129996) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 1130525563401519142) (lf 8120901719) (lf 8120901719)) (node (lf 3309873) (lf 999881586956828694) (lf 3309873) (lf 3309873))) (node (node (lf 3288604689) (lf 116554273030184) (lf 3288604689) (lf 3288604689)) (node (lf 106115624272048) (lf 8486529217773582450784) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181475939) (lf 1103503967650562116) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 6494019616045590200356) (lf 3457387) (lf 3457387))) (node (node (lf 1270031589404983306) (lf 12214681654) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1777873) (lf 134706147459084) (lf 1777873) (lf 1777873)) (node (lf 202317723467824) (lf 999873890375434248) (lf 202317723467824) (lf 202317723467824)) (lf 105565331185718)) (node (node (lf 1026915284114751620) (lf 131955757547606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206733) (lf 1130522264061280282) (lf 15101206733) (lf 15101206733)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261)) (lf 12886179880)))) (node (node (node (node (lf 548875) (lf 131952939335792) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 136355548954736) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134467) (lf 134704670638112) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 792714901499150356) (lf 3260681) (lf 3260681))) (node (node (lf 9887797105876965343236) (lf 1409064) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 9150548947436481200212) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 134702523875376) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211591) (lf 7969876227838769135638) (lf 3211591) (lf 3211591))) (node (node (lf 12013723795) (lf 126450951569448) (lf 12013723795) (lf 12013723795)) (node (lf 55531042021443) (lf 1103472077786349576) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1103503968455868496) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3219847) (lf 828759099599880230) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 963870381855916086) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 1130514567077117972) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 972878683709308936) (lf 2056439) (lf 2056439)) (lf 1138778))) (node (node (node (lf 1335443) (lf 15033663584) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 1080981571198910550) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834291348) (lf 1130512369127571492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293463) (lf 6494001592850987663380) (lf 3293463) (lf 3293463))) (node (node (lf 253959) (lf 100062672109608) (lf 253959) (lf 253959)) (node (lf 101717107859607) (lf 9150666041026793046100) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 138001461477438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359063) (lf 882795691481792544) (lf 3359063) (lf 3359063))) (node (node (lf 116558702747780) (lf 116561118855252) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111747289221) (lf 1130514566271811592) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175128805) (lf 666607513789169672) (lf 16175128805) (lf 16175128805)) (node (lf 12886179975) (lf 8191327237512327004198) (lf 12886179975) (lf 12886179975))) (node (node (lf 6509830161) (lf 9150620988537844842550) (lf 6509830161) (lf 6509830161)) (node (lf 5436465227) (lf 1130496975025029142) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495)) (lf 1026937272333533268))) (node (node (node (lf 13221568645) (lf 112160655884364) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 7896161338824648720460) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 1103486373450989606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326247) (lf 7674755343157132083220) (lf 3326247) (lf 3326247))) (node (node (lf 1433759) (lf 125357211287592) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 1026943867054456922) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457250336) (lf 1130514569895690302) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391845) (lf 118759604551712) (lf 3391845) (lf 3391845))) (node (node (lf 1543675913) (lf 1080981569856733270) (lf 1543675913) (lf 1543675913)) (node (lf 8486466157489704943750) (lf 1130496974353940492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 7674521149379438624776) (lf 15906676909) (lf 15906676909)) (node (lf 123154362794024) (lf 1071975471858253894) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 138004682424342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 7969669056758351577100) (lf 2039929) (lf 2039929)) (lf 123154362876000))) (node (node (node (lf 1630343) (lf 126454307012698) (lf 1630343) (lf 1630343)) (node (lf 1369121227842846736) (lf 8855446073854818779212) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8120967257) (lf 1130500274902138922) (lf 8120967257) (lf 8120967257)) (node (lf 3473717) (lf 7969732112650693017622) (lf 3473717) (lf 3473717))) (node (node (lf 11879456909) (lf 116555346772008) (lf 11879456909) (lf 11879456909)) (node (lf 1597507) (lf 1035951066711900256) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130514570432561222) (lf 15504023779) (lf 15504023779)) (node (lf 3441009) (lf 7305703376888051138596) (lf 3441009) (lf 3441009))) (node (node (lf 711654513434574986) (lf 963875885588070454) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 972891882010476680) (lf 1130488178797658132) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809)) (lf 918834388870463542)) (node (node (lf 56628003282983) (lf 15435874394) (lf 56628003282983) (lf 56628003282983)) (node (lf 132505178579089) (lf 137999715434528) (lf 132505178579089) (lf 132505178579089)) (node (lf 25636552766) (lf 8191147079233580695564) (lf 25636552766) (lf 25636552766)) (lf 10469720104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863187030343734) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508168) (lf 1117004870659801164) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1531272257522516036) (lf 16443621408) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 999880487445200916) (lf 3195149) (lf 3195149))) (node (node (lf 112710479126669) (lf 11543461928) (lf 112710479126669) (lf 112710479126669)) (node (lf 303125) (lf 1117009263874228308) (lf 303125) (lf 303125)) (node (lf 15101305037) (lf 1103489672657010736) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 7969930271034297679894) (lf 3342663) (lf 3342663))) (node (node (lf 172051) (lf 1026920782142144566) (lf 172051) (lf 172051)) (node (lf 11953940561512599404548) (lf 1103475376321282056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1612353544697692230) (lf 1103503968992739416) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3408255) (lf 882806693175001126) (lf 3408255) (lf 3408255))) (node (node (lf 6375596059) (lf 9150548930943806783542) (lf 6375596059) (lf 6375596059)) (node (lf 121509793849541) (lf 1130522263658627092) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 7453367386077380771848) (lf 2056419) (lf 2056419)) (lf 16643981323))) (node (node (node (lf 1089541) (lf 16107405424) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 131954281152602) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426915254343) (lf 1130517866685792292) (lf 65426915254343) (lf 65426915254343)) (node (lf 3195163) (lf 7305658332095684329492) (lf 3195163) (lf 3195163))) (node (node (lf 81605370723245044590002182) (lf 14362001448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 1117010363385856086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926440472734) (lf 134703731900490) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391835) (lf 999889283538255904) (lf 3391835) (lf 3391835))) (node (node (lf 5838725143) (lf 125357211877476) (lf 5838725143) (lf 5838725143)) (node (lf 1630279) (lf 1130522262853320712) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 828743704423596040) (lf 1974501) (lf 1974501)) (node (lf 100059182333959) (lf 8191237171017337569328) (lf 100059182333959) (lf 100059182333959))) (node (node (lf 2885984291) (lf 14362869846) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 138001058545686) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 6272559594774731063308) (lf 974935) (lf 974935)) (lf 117656804606038))) (node (node (node (lf 11074183301) (lf 1026937273742819412) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 954875278302806092) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061472918) (lf 1130512369261789222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195179) (lf 6125012669280108625942) (lf 3195179) (lf 3195179))) (node (node (lf 1187857) (lf 963882476215304232) (lf 1187857) (lf 1187857)) (node (lf 106115691372719) (lf 1117015860944044122) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025179345) (lf 1130522266477199422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539301) (lf 972888576092618784) (lf 3539301) (lf 3539301))) (node (node (lf 5972877321) (lf 1117015864433901664) (lf 5972877321) (lf 5972877321)) (node (lf 13356277897) (lf 138001058463756) (lf 13356277897) (lf 13356277897)) (node (lf 131957436235950) (lf 828747002958528520) (lf 131957436235950) (lf 131957436235950)) (node (lf 136348502523944) (lf 1071978771064275024) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 6778298373) (lf 14227947604) (lf 6778298373) (lf 6778298373)) (node (lf 12396716465226540220432) (lf 1130496975293464602) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 25233924184) (lf 101164465258508) (lf 25233924184) (lf 25233924184)) (lf 1035953267681312868))) (node (node (node (lf 9740061023700435124228) (lf 1026943870812586080) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1369155862660448272) (lf 8855464088253328293964) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 15101272279) (lf 1130511270018580522) (lf 15101272279) (lf 15101272279)) (node (lf 3424567) (lf 7305658333195195957270) (lf 3424567) (lf 3424567))) (node (node (lf 14027202705) (lf 1008923970718318632) (lf 14027202705) (lf 14027202705)) (node (lf 6644359235) (lf 1080989262411546724) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 1103503967784779846) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 972878685588357156) (lf 3359091) (lf 3359091))) (node (node (lf 86871821664394) (lf 7822338321638029361206) (lf 86871821664394) (lf 86871821664394)) (node (lf 58829979639883) (lf 1130493676355878932) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 828753600028393480) (lf 974947) (lf 974947)) (lf 1008906381149601846)) (node (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8855446076609906966672) (lf 134701985955872) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3187075) (lf 675621310113693716) (lf 3187075) (lf 3187075)) (lf 10469851176)))) (node (node (node (node (lf 1335429) (lf 1035927980323160118) (lf 1335429) (lf 1335429)) (node (lf 1342130966160039946) (lf 1035944475413495892) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311307530389) (lf 1103475378200330276) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 7010501419716539875348) (lf 3162383) (lf 3162383))) (node (node (lf 112711552835717) (lf 136350985551912) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578662) (lf 9150593983432754987092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 747682203089240090) (lf 3178833) (lf 3178833))) (node (node (lf 5704425477) (lf 14362706006) (lf 5704425477) (lf 5704425477)) (node (lf 117111747289283) (lf 134702523547656) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 138004683014238) (lf 15504007335) (lf 15504007335)) (node (lf 9060024331) (lf 972878685722574886) (lf 9060024331) (lf 9060024331))) (node (node (lf 10671579287) (lf 8486511180285328752694) (lf 10671579287) (lf 10671579287)) (node (lf 130306155323533) (lf 138004682407956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7969885227341442498568) (lf 1859763) (lf 1859763)) (lf 125357211574372))) (node (node (node (lf 4630585349) (lf 12886179930) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 123158188081248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 134706147655716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 828759098391920660) (lf 3277089) (lf 3277089))) (node (node (lf 1433745) (lf 868392) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 9150593984532266614870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609909481630) (lf 134704671424600) (lf 122609909481630) (lf 122609909481630)) (node (lf 3277151) (lf 909818389160312864) (lf 3277151) (lf 3277151))) (node (node (lf 118209782145171) (lf 136352328155256) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736546106338197510) (lf 138004682309640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 8191020976244990836744) (lf 58830516477995) (lf 58830516477995)) (node (lf 12886007848) (lf 999907981276201030) (lf 12886007848) (lf 12886007848))) (node (node (lf 12013838499) (lf 15436611686) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 1130514567211335702) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575)) (lf 1035945571099918422))) (node (node (node (lf 1105927) (lf 1117009266290393172) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 8265105227498765598796) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1130517866820010022) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 101165136347158) (lf 3178801) (lf 3178801))) (node (node (lf 5435957261) (lf 1035940071326973992) (lf 5435957261) (lf 5435957261)) (node (lf 105565935485086) (lf 1117018059967332442) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709958062288) (lf 1130512371275055172) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457383) (lf 828753601907441700) (lf 3457383) (lf 3457383))) (node (node (lf 5972959241) (lf 112162400469046) (lf 5972959241) (lf 5972959241)) (node (lf 1630345) (lf 1130512367516958732) (lf 1630345) (lf 1630345)) (node (lf 131407076245678) (lf 101164196823048) (lf 131407076245678) (lf 131407076245678)) (lf 12886310923)) (node (node (lf 94569074278532) (lf 123159664394326) (lf 94569074278532) (lf 94569074278532)) (node (lf 132505178595533) (lf 1130511268944838682) (lf 132505178595533) (lf 132505178595533)) (node (lf 1121531563521802424) (lf 936825693675978764) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136347495776267))) (node (node (node (lf 352267) (lf 125354795417700) (lf 352267) (lf 352267)) (node (lf 132504104607917) (lf 1080976068272013388) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930389) (lf 1130514568553513002) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309887) (lf 7305703369191469744150) (lf 3309887) (lf 3309887))) (node (node (lf 1812127763) (lf 123151745499176) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 1103463281693196296) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542276) (lf 1103496271471706186) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375481) (lf 8191237164420267802660) (lf 3375481) (lf 3375481))) (node (node (lf 86321998758028) (lf 8486421108292781178934) (lf 86321998758028) (lf 86321998758028)) (node (lf 927853687049044106) (lf 1103478675661520916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 1071947979906400264) (lf 811059) (lf 811059)) (lf 1116992772206690358)) (node (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 134702925594656) (lf 5704933443) (lf 5704933443)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935)) (lf 12886311068))))) (node (node (node (node (node (lf 286725) (lf 125355869569124) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 136354877866086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430150867) (lf 138002265882656) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 7969687075554907602964) (lf 3178761) (lf 3178761))) (node (node (lf 1663115) (lf 131951865233514) (lf 1663115) (lf 1663115)) (node (lf 1080969475564880016) (lf 8412679184486756958292) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909840411) (lf 1130525563669954602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227973) (lf 972878684648833046) (lf 3227973) (lf 3227973))) (node (node (lf 12013707411) (lf 1035953265466703912) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 1130488177992351752) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 134706147967050) (lf 15906676933) (lf 15906676933)) (node (lf 3506553) (lf 8191327236412815376420) (lf 3506553) (lf 3506553))) (node (node (lf 1302559) (lf 8486457137089800208438) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 1103489670777962516) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 882806691161735176) (lf 2007267) (lf 2007267)) (lf 14362402902))) (node (node (node (lf 1204363) (lf 14228357204) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 1026938375670366294) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002018649834406036) (lf 1130507971080994852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326223) (lf 7969732111551181389844) (lf 3326223) (lf 3326223))) (node (node (lf 7527046286980775231620) (lf 100061598367784) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 8855473099850629562452) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (node (lf 3391829) (lf 747687700647411744) (lf 3391829) (lf 3391829))) (node (node (lf 116558702747794) (lf 1409130) (lf 116558702747794) (lf 116558702747794)) (node (lf 14295801989) (lf 1103490769484300296) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941351) (lf 7969624018563054534664) (lf 135805726941351) (lf 135805726941351)) (node (lf 1278087) (lf 7969885243834116915238) (lf 1278087) (lf 1278087))) (node (node (lf 14966841503) (lf 8855464076158700388406) (lf 14966841503) (lf 14966841503)) (node (lf 8707854107422429315212) (lf 1130493676490096662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 1071975467697504264) (lf 2007253) (lf 2007253)) (lf 112159514902604))) (node (node (node (lf 9463472261) (lf 1008918477186793548) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 1117018064799334500) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 1130500274633703462) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943))) (node (node (lf 1302663) (lf 117660629778472) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 8855473100950141190230) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 1103489673596534846) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 107764488110112) (lf 3490145) (lf 3490145))) (node (node (lf 963870386419851398) (lf 1008923975818674262) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14430101703) (lf 137998104789004) (lf 14430101703) (lf 14430101703)) (node (lf 16175177933) (lf 6493929528659879837704) (lf 16175177933) (lf 16175177933)) (node (lf 117653515862023) (lf 8191246189211708604484) (lf 117653515862023) (lf 117653515862023))) (node (node (lf 12013887651) (lf 125358016593996) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 1103503964563554326) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943)) (lf 136347495645195))) (node (node (node (lf 1122439) (lf 117658214023254) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 1035940071327088716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 134706147672102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326257) (lf 6125057705276382412822) (lf 3326257) (lf 3326257))) (node (node (lf 5436088337) (lf 1008922871206674472) (lf 5436088337) (lf 5436088337)) (node (lf 12953567416) (lf 1026943867457142880) (lf 12953567416) (lf 12953567416)) (node (lf 6778806339) (lf 1130525565414785092) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 7010528450110397169700) (lf 3285391) (lf 3285391))) (node (node (lf 10404368998033136959498) (lf 131953610063926) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14564335753) (lf 138004682342412) (lf 14564335753) (lf 14564335753)) (node (lf 16175194349) (lf 6125057697579801018376) (lf 16175194349) (lf 16175194349)) (lf 105565330522123)) (node (node (lf 125355869642884) (lf 136353804124246) (lf 125355869642884) (lf 125355869642884)) (node (lf 16174948557) (lf 1130525562596212762) (lf 16174948557) (lf 16174948557)) (node (lf 1941725) (lf 7969741114352389636108) (lf 1941725) (lf 1941725)) (lf 112160655638568)))) (node (node (node (node (lf 286739) (lf 136350985846904) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 1008918479602712652) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 138003205521440) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 101165002129428) (lf 3293449) (lf 3293449))) (node (node (lf 9887797105876965343236) (lf 12886310952) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 1026937269984641108) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 138001058758704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227975) (lf 8191237156723686408214) (lf 3227975) (lf 3227975))) (node (node (lf 14161207443) (lf 136347495776296) (lf 14161207443) (lf 14161207443)) (node (lf 55531042086981) (lf 1130493675550572552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 7305703377987562766374) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 8412679167994082541622) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 1103496267847827476) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 999900281473581064) (lf 2023651) (lf 2023651)) (lf 1106026))) (node (node (node (lf 1597587) (lf 15302099044) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 123158187999322) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1103492970386636836) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 385055) (lf 1572904) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 1026938369496268886) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 134703329247300) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424599) (lf 891802890870751264) (lf 3424599) (lf 3424599))) (node (node (lf 1237015) (lf 117660630483030) (lf 1237015) (lf 1237015)) (node (lf 125907840311429) (lf 1103496267042521096) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 6051198663690790535176) (lf 1892581) (lf 1892581)) (node (lf 116558702633044) (lf 1071978768245702694) (lf 116558702633044) (lf 116558702633044))) (node (node (lf 1297089471455674384) (lf 1080963973644107830) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5436465223) (lf 1103478675795738646) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 666609712812425228) (lf 8121147479) (lf 8121147479)) (lf 1035944471588290644))) (node (node (node (lf 10000375941) (lf 1117004868243882060) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 8265096220299510841420) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 1130507971215212582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408169) (lf 7969903248337021779988) (lf 3408169) (lf 3408169))) (node (node (lf 1695903) (lf 126456722931752) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 1035951066443415642) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1103496270666399806) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424613) (lf 122058139484192) (lf 3424613) (lf 3424613))) (node (node (lf 5972877333) (lf 125355869110362) (lf 5972877333) (lf 5972877333)) (node (lf 14027382981) (lf 1103478675124649996) (lf 14027382981) (lf 14027382981)) (node (lf 15906480301) (lf 7969669054559328321544) (lf 15906480301) (lf 15906480301)) (node (lf 125353386082344) (lf 1071978770393186374) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 55528088969251) (lf 14227816532) (lf 55528088969251) (lf 55528088969251)) (node (lf 1712209) (lf 137999044313114) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 8191029985643268849676) (lf 206716307161176) (lf 206716307161176)) (lf 123152416636939))) (node (node (node (lf 1122313) (lf 10469851226) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795094032) (lf 9150593979034708475980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709622509781) (lf 138001058709546) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506485) (lf 8191093041535610290198) (lf 3506485) (lf 3506485))) (node (node (lf 14026940557) (lf 1080980466318344232) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 8855473106447699329120) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 1103496271203270726) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 7674638258362913259556) (lf 3457393) (lf 3457393))) (node (node (lf 711654513434574986) (lf 105565330817078) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1663051) (lf 134700106776596) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 7305649318299359805448) (lf 16175177905) (lf 16175177905)) (lf 954863185621057590)) (node (node (lf 56628540153895) (lf 868442) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079633) (lf 134701314785312) (lf 16175079633) (lf 16175079633)) (node (lf 210014640521278) (lf 8191246158425383026700) (lf 210014640521278) (lf 210014640521278)) (lf 123155772080168)))) (node (node (node (node (lf 1106053) (lf 963870386285101110) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 963886881375436884) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1531272257522515988) (lf 16846274592) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 112711552868493) (lf 123156845821992) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328146415636) (lf 8412724220483030745172) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101304989) (lf 1103490772168654896) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 8191327228716233981974) (lf 3162443) (lf 3162443))) (node (node (lf 5704425491) (lf 1080963977670688822) (lf 5704425491) (lf 5704425491)) (node (lf 11953940565910645915652) (lf 1130496974085505032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1612353544697692198) (lf 1130525566756962392) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3441023) (lf 891813892429758502) (lf 3441023) (lf 3441023))) (node (node (lf 4228112407) (lf 1026920777310224438) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 1103503964429336596) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (lf 117660630179926))) (node (node (node (lf 872488965) (lf 16644276344) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 136352327729242) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1103500666968145956) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 7674593213570546450452) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 737320) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 8412724221582542372950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340830) (lf 138002266783818) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440987) (lf 792724797103849504) (lf 3440987) (lf 3440987))) (node (node (lf 5838921751) (lf 126456723505254) (lf 5838921751) (lf 5838921751)) (node (lf 56630687883331) (lf 1103503963624030216) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040037) (lf 7010429355525432049672) (lf 2040037) (lf 2040037)) (node (lf 100064618266664) (lf 8191246178216592326704) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 2886000675) (lf 1572954) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 1130507970141470742) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 6493920523659648335884) (lf 974903) (lf 974903)) (lf 1008923973335646294))) (node (node (node (lf 13221666949) (lf 1035944472997576788) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8855392030659290234956) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 1103492970520854566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244331) (lf 738672804677025814) (lf 3244331) (lf 3244331))) (node (node (lf 1140957193) (lf 112156226453544) (lf 1140957193) (lf 1140957193)) (node (lf 106115691372703) (lf 1035953265466703962) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 1130525565012131902) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359079) (lf 999910174259494944) (lf 3359079) (lf 3359079))) (node (node (lf 2214764553) (lf 1117018063457157220) (lf 2214764553) (lf 2214764553)) (node (lf 14564335815) (lf 1103486371706159116) (lf 14564335815) (lf 14564335815)) (node (lf 1080995317645164718) (lf 738665108095631368) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 100067101958198) (lf 1071978771601145944) (lf 100067101958198) (lf 100067101958198))) (node (node (lf 10773348921001831055364) (lf 131955623329876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 101553901350691461298487312) (lf 1130500273828397082) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130777) (lf 882782497342226444) (lf 16712130777) (lf 16712130777)) (lf 1080989263955099748))) (node (node (node (lf 79174032212100) (lf 1035951070067343456) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 9150611993433217990732) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930391) (lf 1103490771766001706) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522871) (lf 7969741119849947774998) (lf 3522871) (lf 3522871))) (node (node (lf 936845489248239752) (lf 1026938369496236072) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 13356277955) (lf 1117018059967381604) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1130525565549002822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391859) (lf 999900283352629284) (lf 3391859) (lf 3391859))) (node (node (lf 86322065875085) (lf 7896125297933001785398) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607107) (lf 1103473178103300116) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 7305658325498614562824) (lf 974931) (lf 974931)) (lf 1026920779659116598)) (node (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 138000520839200) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 6051207677487115059220) (lf 3195139) (lf 3195139)) (lf 131951865233448)))) (node (node (node (node (lf 1597573) (lf 100066027978806) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 116561118314580) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 1103478676735262756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 7231862348601457147924) (lf 3211535) (lf 3211535))) (node (node (lf 112711552966797) (lf 12214255656) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 8486529211176512684116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1103496269726875696) (lf 1826911) (lf 1826911)) (node (lf 3211601) (lf 101165404782618) (lf 3211601) (lf 3211601))) (node (node (lf 117108525670547) (lf 1409114) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377182403) (lf 138001058430984) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577847527) (lf 5460866824533992112136) (lf 16577847527) (lf 16577847527)) (node (lf 136348502523915) (lf 999900283486847014) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 12819095707) (lf 1008906379203444790) (lf 12819095707) (lf 12819095707)) (node (lf 8707854109071898132676) (lf 1130488178931875862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 8191246156226359771144) (lf 1728691) (lf 1728691)) (lf 126456723202150))) (node (node (node (lf 1409392645) (lf 123158188490848) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 1117015865776078944) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748119) (lf 138004682539044) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326241) (lf 8191147083631627206676) (lf 3326241) (lf 3326241))) (node (node (lf 1695889) (lf 16107044904) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 8486529212276024311894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 134705074077790) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 936839987327189024) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 1008922876307046484) (lf 118209782210711) (lf 118209782210711)) (node (lf 12027736550504384708614) (lf 1103463281961631756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 199018786078794) (lf 5682272789415183171592) (lf 199018786078794) (lf 199018786078794)) (node (lf 112155286634503) (lf 936859785516154954) (lf 112155286634503) (lf 112155286634503))) (node (node (lf 15235063971) (lf 1572970) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 1103496267982045206) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791)) (lf 117654858416139))) (node (node (node (lf 73735) (lf 117658213892182) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 8412679180088710447180) (lf 16040452267) (lf 16040452267)) (node (lf 5973401685) (lf 1103500667102363686) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 891795194289324054) (lf 3211569) (lf 3211569))) (node (node (lf 2214731785) (lf 1080976068271767592) (lf 2214731785) (lf 2214731785)) (node (lf 105015575691422) (lf 126450951569498) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709823844560) (lf 1103496271069052996) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359083) (lf 7305658340891777351716) (lf 3359083) (lf 3359083))) (node (node (lf 1261056276323008520) (lf 117659958689846) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1712325) (lf 1103496267310956556) (lf 1712325) (lf 1712325)) (node (lf 1974385) (lf 891787497707929608) (lf 1974385) (lf 1974385)) (lf 125355869397092)) (node (node (lf 125355869642914) (lf 125358687682646) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101206735) (lf 1130512368456482842) (lf 15101206735) (lf 15101206735)) (node (lf 2056429) (lf 972854491231813644) (lf 2056429) (lf 2056429)) (lf 11544002600))) (node (node (node (lf 614411) (lf 1080989265364385892) (lf 614411) (lf 614411)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1130517867088445482) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7969786155846221561878) (lf 3350935) (lf 3350935))) (node (node (lf 3422773267) (lf 125351037190184) (lf 3422773267) (lf 3422773267)) (node (lf 13624729795) (lf 1130484879457419272) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542244) (lf 1130517869235929162) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408249) (lf 7969885242734605287460) (lf 3408249) (lf 3408249))) (node (node (lf 120956816408724) (lf 918834386655871030) (lf 120956816408724) (lf 120956816408724)) (node (lf 927853687049044106) (lf 1130500273425743892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 8191120055436793167880) (lf 679987) (lf 679987)) (lf 1572875)) (node (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (node (lf 5704933395) (lf 138001460477984) (lf 5704933395) (lf 5704933395)) (node (lf 3482023) (lf 7674521155976508391444) (lf 3482023) (lf 3482023)) (lf 112161730035788))))) (node (node (node (node (node (lf 548869) (lf 126455381196902) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 16107044970) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916739) (lf 134704133701664) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 738671705165398036) (lf 3211529) (lf 3211529))) (node (node (lf 1155085) (lf 136349911810154) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 8486466160781729382484) (lf 450611) (lf 450611)) (node (lf 1558297154224275530) (lf 134706147704874) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342661) (lf 999900282413105174) (lf 3342661) (lf 3342661))) (node (node (lf 14161191059) (lf 1080989262411497512) (lf 14161191059) (lf 14161191059)) (node (lf 8338874188302428700867) (lf 134699301470216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 138004682850378) (lf 15906676901) (lf 15906676901)) (node (lf 3539321) (lf 1071975469576552484) (lf 3539321) (lf 3539321))) (node (node (lf 2214846491) (lf 954863183674900534) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 909828288926007304) (lf 2007251) (lf 2007251)) (lf 1106010))) (node (node (node (lf 1335435) (lf 14362574934) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1035945574925123670) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 1103489671851704356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 8191093040436098662420) (lf 3227927) (lf 3227927))) (node (node (lf 253969) (lf 1026920777309929512) (lf 253969) (lf 253969)) (node (lf 105015777091735) (lf 1080980466318524500) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087631) (lf 134706147754032) (lf 6376087631) (lf 6376087631)) (node (lf 3424597) (lf 792723697592205344) (lf 3424597) (lf 3424597))) (node (node (lf 116558232961156) (lf 16107536496) (lf 116558232961156) (lf 116558232961156)) (node (lf 15369543813) (lf 1130512367248523272) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 8190984947447971807240) (lf 131407143297191) (lf 131407143297191)) (node (lf 1278091) (lf 7969930279830390702118) (lf 1278091) (lf 1278091))) (node (node (lf 999903581552459926) (lf 1035927976967716918) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854109071898083468) (lf 1103473178237517846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1071978766232436744) (lf 2023543) (lf 2023543)) (lf 1026932874287022156))) (node (node (node (lf 10000343173) (lf 1026932875696308300) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 126456722964582) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415255) (lf 134702523793446) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 7969876226739257507860) (lf 3260711) (lf 3260711))) (node (node (lf 1433735) (lf 12885639208) (lf 1433735) (lf 1433735)) (node (lf 16644513974) (lf 9150621006130030886998) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315920) (lf 1103490773108179006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 108863999754272) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 1026938374328189014) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15503843527) (lf 1103473177566429196) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 828744803935240200) (lf 16175177901) (lf 16175177901)) (node (lf 117656804573224) (lf 8191327254005001420868) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 15235113123) (lf 13691076684) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 1130525562327777302) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 1071938084570038284) (lf 16577650871) (lf 16577650871)) (lf 1026943869403299936))) (node (node (node (lf 1237127) (lf 1080981568782991446) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 112157300310092) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 138004682555430) (lf 6510288981) (lf 6510288981)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413))) (node (node (lf 5436219409) (lf 1026937269984591912) (lf 5436219409) (lf 5436219409)) (node (lf 12953567408) (lf 8855464099248444571744) (lf 12953567408) (lf 12953567408)) (node (lf 6778806307) (lf 134706147917892) (lf 6778806307) (lf 6778806307)) (node (lf 3375473) (lf 828759099465662500) (lf 3375473) (lf 3375473))) (node (node (lf 1270064574955216906) (lf 918839889314283574) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1712265) (lf 1103464382010146836) (lf 1712265) (lf 1712265)) (node (lf 16175194321) (lf 6493992579054663139336) (lf 16175194321) (lf 16175194321)) (lf 918834384642424839)) (node (node (lf 1368103) (lf 15033172058) (lf 1368103) (lf 1368103)) (node (lf 14027432081) (lf 138004682457114) (lf 14027432081) (lf 14027432081)) (node (lf 137455329968348) (lf 8191102043237306908684) (lf 137455329968348) (lf 137455329968348)) (lf 116558702215208)))) (node (node (node (node (lf 548883) (lf 12215091254) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 1026932878112227404) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 134705073340448) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 936830091722489876) (lf 3326217) (lf 3326217))) (node (node (lf 1207006482650996746) (lf 116559775957032) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 417829) (lf 1035944469373599828) (lf 417829) (lf 417829)) (node (lf 12765570287405265141786) (lf 1103486374122078256) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260743) (lf 1071964473520586774) (lf 3260743) (lf 3260743))) (node (node (lf 14161240211) (lf 1117024657037197352) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021381) (lf 1103473177297993736) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 134706148016208) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359103) (lf 7969786164642314584102) (lf 3359103) (lf 3359103))) (node (node (lf 2080595991) (lf 8486466144289054965814) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082885) (lf 1130517865612050452) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 130854232850440) (lf 2023635) (lf 2023635)) (lf 1138794))) (node (node (node (lf 1597603) (lf 15436316774) (lf 1597603) (lf 1597603)) (node (lf 130303739125901) (lf 125357211287642) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 1130514568150859812) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490073) (lf 7010510426915794632724) (lf 3490073) (lf 3490073))) (node (node (lf 647199) (lf 13690830888) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 1035945568885227606) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162911) (lf 134703463465030) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490135) (lf 936838887815544864) (lf 3490135) (lf 3490135))) (node (node (lf 5838659603) (lf 12886311002) (lf 5838659603) (lf 5838659603)) (node (lf 125908377182341) (lf 1130517864806744072) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 6124985639985762959368) (lf 1974503) (lf 1974503)) (node (lf 10470121562) (lf 8191291210914331230250) (lf 10470121562) (lf 10470121562))) (node (node (lf 1335331) (lf 13691781196) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1130500273559961622) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447)) (lf 116555346771979))) (node (node (node (lf 11074117765) (lf 963886878959517780) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 8412670172889455689804) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457321) (lf 7969930269934786052116) (lf 3457321) (lf 3457321))) (node (node (lf 1695919) (lf 131954281152552) (lf 1695919) (lf 1695919)) (node (lf 4228309039) (lf 123152416637018) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212121) (lf 1130517868430622782) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457381) (lf 972885277557686304) (lf 3457381) (lf 3457381))) (node (node (lf 2214780937) (lf 11543593050) (lf 2214780937) (lf 2214780937)) (node (lf 14564253893) (lf 1130500272888872972) (lf 14564253893) (lf 14564253893)) (node (lf 1080994217999302828) (lf 8191029983444245594120) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 126452897726504) (lf 8191327257303536304202) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 6778298403) (lf 123159530176596) (lf 6778298403) (lf 6778298403)) (node (lf 62128917192781) (lf 1130493676758532122) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 7453178237092054122508) (lf 25233924214) (lf 25233924214)) (lf 1080987064931844192))) (node (node (node (lf 2751537157) (lf 131951865233498) (lf 2751537157) (lf 2751537157)) (node (lf 1369155862660497424) (lf 8486529206778466173004) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14564384981) (lf 1130507971483648042) (lf 14564384981) (lf 14564384981)) (node (lf 3522869) (lf 6494001593950499291158) (lf 3522869) (lf 3522869))) (node (node (lf 11879456905) (lf 1117009263874179112) (lf 11879456905) (lf 11879456905)) (node (lf 5033730115) (lf 1080987063388291168) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130517868967493702) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023))) (node (node (lf 86871888846986) (lf 1008911881861857334) (lf 86871888846986) (lf 86871888846986)) (node (lf 50033081294923) (lf 137998641659924) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174948529) (lf 7969732104954111623176) (lf 16174948529) (lf 16174948529)) (lf 963870384875814966)) (node (node (lf 56628540137507) (lf 16107044954) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206673) (lf 137999849668640) (lf 15101206673) (lf 15101206673)) (node (lf 25636356158) (lf 7969903243938975268876) (lf 25636356158) (lf 25636356158)) (lf 125354795368488)))) (node (node (node (node (lf 1138821) (lf 1008906382558887990) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008922877649223764) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1103473179177041956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 95118293049477) (lf 125355869110312) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1008922871877861460) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 1130512369932877872) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 1071975468637028374) (lf 3195211) (lf 3195211))) (node (node (lf 172037) (lf 1573036) (lf 172037) (lf 172037)) (node (lf 14295802051) (lf 1103478674856214536) (lf 14295802051) (lf 14295802051)) (node (lf 1612353544697462822) (lf 134706148081752) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3473791) (lf 909828290939273254) (lf 3473791) (lf 3473791))) (node (node (lf 6375596055) (lf 1080963973643976758) (lf 6375596055) (lf 6375596055)) (node (lf 130305886871693) (lf 1130525562193559572) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 8191237149027105013768) (lf 2056371) (lf 2056371)) (lf 12886007898))) (node (node (node (lf 1409359877) (lf 116561118724180) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1026943873228505184) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641470535) (lf 1103503965503078436) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293467) (lf 7969741118750436147220) (lf 3293467) (lf 3293467))) (node (node (lf 1187975) (lf 15033172008) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 8486511197877514797142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 134704134553680) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473755) (lf 101166210138144) (lf 3473755) (lf 3473755))) (node (node (lf 84023517546408279781031942) (lf 12886311018) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630687948871) (lf 1130525561388253192) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040049) (lf 7674512142180183867400) (lf 2040049) (lf 2040049)) (node (lf 1105960) (lf 8191291214212866113584) (lf 1105960) (lf 1105960))) (node (node (lf 11208532131) (lf 15033958496) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 1103489670912180246) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 828743704692031500) (lf 7986798679) (lf 7986798679)) (lf 1008923970718318603))) (node (node (node (lf 13221798021) (lf 116558702395476) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 9150539935839179931724) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1130514568285077542) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 747680004065984534) (lf 3260715) (lf 3260715))) (node (node (lf 2214731789) (lf 1008918473160097832) (lf 2214731789) (lf 2214731789)) (node (lf 105565935550638) (lf 125351439925338) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095064) (lf 138004682752062) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408231) (lf 972891874627551264) (lf 3408231) (lf 3408231))) (node (node (lf 5972959253) (lf 126455380787302) (lf 5972959253) (lf 5972959253)) (node (lf 1712327) (lf 1130507969470382092) (lf 1712327) (lf 1712327)) (node (lf 131957436039342) (lf 747672307484590088) (lf 131957436039342) (lf 131957436039342)) (lf 1409163)) (node (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716473473078771728) (lf 138001058578458) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130745) (lf 891789696731185164) (lf 16712130745) (lf 16712130745)) (lf 1117018060974129252))) (node (node (node (lf 106507) (lf 123155772162144) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 1035940071595622476) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 1130512369530224682) (lf 16711885015) (lf 16711885015)) (node (lf 3244351) (lf 8191102048734865047574) (lf 3244351) (lf 3244351))) (node (node (lf 1204243) (lf 1080981565829988392) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1103458883646619656) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 134706147934278) (lf 1876069) (lf 1876069)) (node (lf 3424627) (lf 130854233079844) (lf 3424627) (lf 3424627))) (node (node (lf 121506572230797) (lf 918834385582129206) (lf 121506572230797) (lf 121506572230797)) (node (lf 99739700883462732043010058) (lf 1130494775867523092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7969741112153366380552) (lf 974899) (lf 974899)) (lf 1026920779927552054)) (node (node (lf 88859811120682653817520134) (lf 15033253984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 16443179040) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 6124994653782087483412) (lf 3252619) (lf 3252619)) (lf 100067102130230)))) (node (node (node (node (lf 1204359) (lf 1080963976596946998) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 1117009268706312276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237781) (lf 1130500274499485732) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 6346382602072256233604) (lf 918834384642424872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 8855464092651374805076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 1130517867491098672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244369) (lf 828753601236353050) (lf 3244369) (lf 3244369))) (node (node (lf 117108525670533) (lf 15033794656) (lf 117108525670533) (lf 117108525670533)) (node (lf 14295867589) (lf 1103486371437723656) (lf 14295867589) (lf 14295867589)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047)) (node (lf 11544002695) (lf 130854233096230) (lf 11544002695) (lf 11544002695))) (node (node (lf 14966579355) (lf 8855446061760190873654) (lf 14966579355) (lf 14966579355)) (node (lf 8117504253868195217548) (lf 134700240994326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056518695862450) (lf 7674755336560062316552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12886007914))) (node (node (node (lf 2483134469) (lf 125357211746404) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1035953271506518116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 1103475378334548006) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227941) (lf 936849887495585812) (lf 3227941) (lf 3227941))) (node (node (lf 1302667) (lf 16643981352) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 8855464093750886432854) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 138003608961118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375457) (lf 972868784883023904) (lf 3375457) (lf 3375457))) (node (node (lf 819742003734659206) (lf 1026937274816561236) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12027736550504854511622) (lf 1130484879725854732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 199018786078762) (lf 675614713043927048) (lf 199018786078762) (lf 199018786078762)) (node (lf 112159246352424) (lf 972891881070067792) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 11476983971) (lf 16107700336) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 1130517865746268182) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775)) (lf 1117010364392734806))) (node (node (node (lf 188423) (lf 1008923974744932438) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 8486466156383682871372) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1130522264866586662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244337) (lf 936831191234117654) (lf 3244337) (lf 3244337))) (node (node (lf 3288473609) (lf 1117004865827602472) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 1080990361923141722) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1130517868833275972) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 7969741127546529169444) (lf 3391851) (lf 3391851))) (node (node (lf 1269787) (lf 12214550582) (lf 1269787) (lf 1269787)) (node (lf 1777861) (lf 1130517865075179532) (lf 1777861) (lf 1777861)) (node (lf 24696987728) (lf 936823494652723208) (lf 24696987728) (lf 24696987728)) (lf 12214255623)) (node (node (lf 1026915284114751620) (lf 126458199326806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16174948559) (lf 1130514567479771162) (lf 16174948559) (lf 16174948559)) (node (lf 2056413) (lf 999876089398689804) (lf 2056413) (lf 2056413)) (lf 100066027552808))) (node (node (node (lf 1155211) (lf 1117018062383415396) (lf 1155211) (lf 1155211)) (node (lf 132504104607889) (lf 9150666036628746534988) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 1103500667370799146) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 1026943867054456872) (lf 5570256915) (lf 5570256915)) (node (lf 14161600707) (lf 1103464381204840456) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1103500669518282826) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 8191246171619522560036) (lf 3424633) (lf 3424633))) (node (node (lf 120956816408716) (lf 8855355989767643299894) (lf 120956816408716) (lf 120956816408716)) (node (lf 113263389532298) (lf 134702523645972) (lf 113263389532298) (lf 113263389532298)) (node (lf 1666396739890462770) (lf 828759097586614280) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13691347020)) (node (node (lf 127005875298467) (lf 15301689444) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 134703328296992) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795)) (lf 117659288174678))))))
set_option maxRecDepth 524288 in
private def p31217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415e7ca8cf4a0ab03dc07d901317a5414e5ee8f9517bd09be13780b2a0a302241358613209f1c2c32e504d808e01d2825c085076e0342824c627208f1be430f5011836e4042137c62304de198e2fc8662a08b063c0c98bc6a087001c19d504180f201ec5e9502d808a01a403a4ff7887204da7e2c25f00d20a9410046358dca18d248ec5dd123a3fdc03f8fc51ff2097c816823b207b06fc112502d9ff2330c806c2df054a0b5a7fccfc5187a3fdc8168c671ff2082c81e4ff99ff2403281fc297207540667c7826aa01b3f1461e8c67036201847fb807f205a247480c8ca904aa08a4644807b049640fc80682dd05b60a5c16f81f30c8a1be47f2861f01a20ea4059500d923a3fdc1148c89049601ec03081a51a363fa4059861f0bee19147f98297201940fe7fb8c15205a037481ecb3b008a3e02806d00d05ad40667e28c671fee01fc48e85dd04ce08ec12d82250056404c5f3807920323f3c0718c14a033096c7fb807f044a008481683a91fd203440d28d1a9f9f091c7e3c0611fdd3f167fb902d123a08b4118804f191232a403d82451f8a03140c281a50342346c5e58c151fd2017c0718fc718ce3fbc1068fce9287250c3214fc780d2097c0db8fc704013f167e28c14a02314b40f04fc5a032031c7e2903d16753f1680c80c72022053c7e2503d9fee013c8168074a07709ac7c781f2a0731c2432150199fee2474118804f205a0b6c17490191f022cea7fbcff7017e40e27fbc91d206a30542ee8ff7047e40e40d08bcb029e052481d5039923a40d412a9038a0772e6c59d80531f3540e680682daa04f121481350378e1618ca7fbcb65123a40d460a80d71fee095403b8227044a30f4015802f007e404c5f380890c2217cc318903705b603340d281a10706346c5e58d0701f612140b25037923a403481ac5dd206708f4120808304b640ba816c91d0bba02d405c80bb05b609e4816823d20630904817c1b9044940b648e80b901760b6c13c8ca91fc602f405a809501da03a41bf8d11182a0ba459d8d071fee0a9402e807d18ce091c1068fea9ef70e147ca8395072233e46748d1100c60eb417690291a360f0425b84bb097a10b47bd502b8e121a22814c3ad00c6064c059861b0c3e17cc2fb869b0d1a0f4424f8338a04f0594812c0b3204718cc810c70b0c39407e040816ea03b0b7412a82e89fcb165c2c5806700d20ae47f2501b81720a0280cd0190342405a80cc2dd054e405e0a78bcaa02b03a403a5013833a3f2a808c155029e2e6c5e59005820204fa7e7c0751675191e372864692871c24302491da00a330c16f8ca9123a222c7e781dd187a08246338943054a0b72802c91d12860b6a48ed0051239250e4458fcf04be09546338ca90412077461e491d8b2a162c0d281a1033a346c5e5891d1a0e3e5467c84550872250a807c7110de5403616f8cc29ff7020c7fd500b81ca3442804c39106fd3e1e0428f86a00f17e432450058bbe16542c580bf019a06940d0819d1a362f9c25284a1090a341c7ca837f08aa1ffc4a2817f07221362801c04500e9400638686de9fff0a9c09f4ffd8c9202cc2fc86229ff7096c1104ff99fee30520eec1dd003607927fbc185030e06245f38bcb1feb02047f840ab815a02ac7f9c1b503e53f167e28bca9fe304240b94fef84d63fb6059865b0e12186a7f5c0e704d6196c2f9861b01660eac1d68fe6923b2f9c242891c9fd30ed41d98fe799f23e546834fe5818a031c16e4fe3817202ec16e4fe180d23f7e12f81b704013f7638b86ed8ac217f62fe86ec9fb702ec0778fd985d20b6a7ebc5dd0b26160c024804b0a153f562d48fd39f7617aa7e7cfc91f9d3f4600e802f03b53f3e29a89289f9b177c2ca85830646108a7e5c08102e53f261668f5e8c071c3c30186fb05b13f1e1528cc29f8b0a9c66142d98b52173a16bc2d901960b5a33ac5a5063e125c21146018c0219d20e1c5a508e2176a0e0c1c10386167a7d3c49b1f4d3f0e20a86a90ba217fe2ff87049f773eec3874fc181260e9a7dfc5a90bd93ef637e86698e1a19a27ddc6030df617427dcc5c10b420afc2ed4fb78b5217427dacf8b006119c638886709f67131c352870d0d813ec61fc84148def1bdc2bf46a78e021a9a317c5ff0c5d1ac638886b09f5f1ac438886fa9f5b1a8c355c7110d553eae7d4859e8acb15942f34fa9805600b427a4fa7812605fa7d2c5bb08c204d421d4fa3892e1524194839c8d030c4400986810e1217c27d0c5e90abe1c3c38886e69f3f173426386c38dfe1c043614f9d87ee104a7cdc0651f3303bc03a4f97820a04821bdc2fd06f53e5604283bf05fa0e0a7c9c121005607827c8c26d1f1f190c384865a9f1b030c06480309f1706ec0de859e9f13021459b8f8787820e0a7c2c5bf09613e0e7288e01086a39221eac3ab07a93e0603280749eff124c1d34f7d8a9a179a7bdc3391ef30f447bbc6891eeb1c2434d4f7384ae15621bdc085077e0dea229c58b089e2782226c4530b1e11327b8c5df09b93db65958485166d12d604282f71ed912c625a80cd09613dbe1dd84b69edb0e3c1db837a9ed715342ca85871ed3126c2f34f6786e215027b2c5cf09fa3d8e37e86cb8e1a1b2a7b0c3dd07de03427afc5a90b9e17ac37d8f5d8e221c3a7adc5ad08c617420b6c10f02d93d66203840900613d5e24f83ff090d) (ReplayFast.packedGroup 6 0x1940238f9883cb07945824bcf8d1a0cea0f2c1e5173a053c5e641e583ca095c5f341e590f62dac08088bb0bbe43445e8820b179e014c090817f01d608c4141853303c943562ec82caa1a305bc1558bd6a19f1a84856c67d0c31421e32c86bd0c2d3f5e03f80eb0462421a2fcc5f90d4121ee43d8bd705963f5c8568b049faf21ec16581591fad42b608885df0b06165485690cd08fa1092856c0650bbe060482190149faf17645f1487ba1a22c145eb811102de22ec8568bcf03a221ec5ea820917a20aac5ce814d06d22f8a43dc0650bbe03bc0be80751fae21ea856d0d1160a2f5c08890ad219d434e0df82590449433e8678f9b05cd43460aa8bcca19f04442ef85830b2a015c02784290302433608c8856a1973fd406690c98aae2f2a862c2530401193e377864ea16b0064022903d830605c27efc6e50c4130366068ba102b62c02606c15302a22c225d9cbc3181a053c599478d81720314826445385e20ce20b7c16f137a0b344f6878d08a62ecc5ce8fdf020204fc0d1903d17c93f7e5d98fdea07b12845f389f70bbe0b9c26c8fe384ae0ef47e1c56b0aad2ece7fa845313da05bc4de82cd0bbe2ecc0818fcb05ce032c066819f178e12845e589f70aae15ac26c4bb388a63fd42ef85830b2a3f0c2128fe3058e2eca7f1c9ed08e211ec4f084b121693f0e4e98ff508a604645b44b9387f211a47e145ff8bfe1aa2361c6c30991114e4b1813513c205bc4de82cd08a62f5c1638bcd02a211dc5f1445392c604d44f0812d0b2a2e4c0818fcb033e0b942298477058d2e4e7f18963026a27845c082c716de054423b8b929fc7258c09a89e10bbe160c2ca81110232274c237842482df05bc85f8bd9195604b47f18b8302922ff27f1c9ed0b2a040c7e5819f19aa129425089e108a627dc23a82c682df22ec3c7878d02de43147efc5df02fa20c20b7c5dd16e62f5c8638bd51fbe2f3c104816f17a208ec12f903c9fbf2dcc8638bd51fc63f7c0298bd1041a01d458250c785be0b5a359c70d0d6543160ce82dd04c62472856cb6b179a05240aa8b9d160a012485650c389921b0c2e846ff8e021bfa860c623016542fe5ec8ff517692ece5d986af9fea2f5a352c6af0d8e1c6232ec70d0d49195610e86550ca61be438586450cba41a428682710aba154285ec55d0aa542ee2d984a30bd942e60ce82dca16f00ec0394ff583363fd2859c081020605d40b8509d829e052c5b7509784c641961de8fdb8ace155a387c7110e1e3efa497c92f12393f6605c8fda9edb3db4582492f925e098c0b782671fb124be131816f04ce162c2ca80cd034206942ad82e920ca149c22a892f125a129465f5095877a034282ac245048e31027fbc3c9096d1ffe02f8c8518ee41540cb8ff682df05bc48e8263213e222c84e87ff212a0a945d48bef20fe053c588507f808e41fa84ac16f123a222c84e8263213e42347fd904105ba03340d2855b0aae15742908ba918824254631805f048a09bc400c3b50766425a3ffc263213e177c2c5859502fa42cc03482a505ba081c0d2852708aa20043fb87ff026a42d62528bc6a1672ea45f7814916ed427e0d082a705b9427648e8263033a404c16e802b00320a9483f8b1103b6083c60c4b738206404a0b7c16f123a098c13385df20fe006402280470092427c8098fff02fe42745b98149174941fe0328075017a1cc62ad852f0aad05be0b7891d1ff6423c3988019202641047ff907f113208348508b091602014c858c14915f91cc639890b11fff019c0d08ffea1633fec398901320822474131908f02de091c030907f113242840f2852d215f154c2ad855d075209ba83fcb1517e2053c5d5489984c6091c0308fcf0752156c2ab850d0aba3e448344731805a0094015891d04c6423c0b7824703ce01847fd81db2142224c44c87311fde0ea41b9855b0aae0e0c286855d20fe31ea0b7c91d04c6091c7fd85df030a029c85582dd052e0a9c84680811f9605bc015801f0032040c0c181db202a428480c80aaa15b01941538fe300e942368468b9d030e2e82855c18517e2061c0c48bd31fea2eaa854cc7b1f2a31da1c8c37f07220e14853c035011542960599047a08e3fca851c6f90c894286104820d1619427e2ef8019008a0124809903502fe2fac84ec2090fb9426e37c8608a1332cac7ca8b26a12b034c06f8b1100ca425284bcc571f2a314a824c05f0166412409b509581be036458890031691424e07380b2a123033416e4391810a3e541bf8b5b072233ba847c0e301be2c22846c189031e2f32309c70b0c253fb67f6826ca1173d74364508999de4204686500f8afe403c3645087809e027a842c70b0ca5411e8238644a10701848345081878a416a83fcc57165641a406f8f90a0fb061c83dc0b30116186c3848610a087177c0228047030140261db90088bf71a4c2fcc0b30bf618922f9c6430c9217cc2fc86050d22410a2fbc5f720f3187c05950778166186c30f85f30bee18143469043a08601ca83ac0b30676187c839c6f90d1941c61168220a0df192435e8690a0db01840318c52a0d706bc1125069836a07d2833c2f10681402603f9008a0cb165c2c582b905d20b5a831c2f108720d02830c02b0449417e03081f31fe606bc635905d84b608927f8c07f17ea061c0c48bd51fe22eba82dc4490975416664d8f95192d)) (q (ReplayFast.packedGroup 6 0x4462895d11717a9447688a8bf4a23303340658ba50aae157488b85672212327a323cba50c8e068488c824f048e445c6485119974a191c0d08c4d0492445c6224ba58c8e06845d28f9198ce093c66b4ba5974a19dc30b8185019602fc02e8c6717ce346c7f480790166186c38486052232322411281b9187a082c7c851198c2e2f9c03c818500ba3fa4059861d0e16194c8935057a0ae340a886c0b32197186c384860500e52e9606e8c148c8f191c5d28bcaa0d70d2c1ac844e974b191c30b8b9d0cee2f1c05f80cd019641ac5d58225005e0e0c5dd8485175206e45d2820b221a432403c818500ba177c2ad85570a1a432c8828247175e15ac5d08bbf09b2130c47d51059ffa07d2835c6470cee2f1c8868ba92192185c5ce8079030a0334065805d04962f2c2ad85570a1a41ac0fa86490d7a188c05990cb81be03845d7856b177d41ae1069117175d19de32381a3175219dc106906b175d19de32381a3175243240d28bb5049e0334065805d0cee432c0fa50c9819602fc0d781b5044a2eaa33bc05d0c8e068c0d28bb517522e8406e8677049e033406586430e12196c88c910504e2157486451198346191c835c0cd019643545e54677849e061487a906a8c8f053c88e8647030a0a64127867700ba446487ad0f50c893e4601c807297d73e440fc46778416083414c824f030a0334065805d17ea2fac0da82d10cee1be432281fb10f63052323c14f0c8e2ff288bc0cd019643525fcc247019a032c2ad85570a1a15747c881f48c8f032c0a7912d1822447430b80cd179a44ac3238bf9048e092c5fa8bf1182a3fec13d855697f3033406580bf00ba2fe416f8bf501be30542ad85570a1a1574138865f0df219140fa9069222d44be1128bf0a25702e4065820d17f22fd416f912aa25b06945fe512ba22a0a12894c70d0deb1bd42bf464781f644740a780cd019601742ef85dd05ae0a5c3238c05090a44a4123824b17ea2fc460a90ef0aae2d142b58c0907460e2446a512980ba03ec3238c05076601e4096818500da446432486bd0c4618ac059813701c22ecc21c8c0906aa300a323c185019a032c05f8f950706300c0178439044a04dc5f886290496191c7f95127836a086288fc69b07a143d637c867705a1435e84d865e96df10b425e84b090f714342ad47b79912088c61e46178c2e435c88e90d7033e3fd406680cb017e43a488f87b710f60ecc1d783b51fd2156c2ab852719de33ac1f2837e8f6f177c2c5859500f601dc03e8bf1169631ec8548f95201210e422a84d918fa130c3db487b90f6435c874814f17e121ee86b819d1fea061402e911b10f6053c5fe8b6f049a00d487a511b80da0374847911b17e94496126824519212dbe5a290b316dd446e06680cb01ba038488d5123819a032c1d88cf51a364486293855aa23f067c30b8c631682346a88ec14f17dd446e6048fc31829443e2868202a213130c1eb50d79fea185c5d48bcb1683033406587658a42156a30bc19f033a3fd40c280cd019601745a0861717422ed45e380dd049e44343b2910f0166187c37c864520d6082c5d28223175606d40fd90cb8a1a156c5e5506b819602fc7f981f320d62eaa3b2cff5033a185c5da824f174203745a085970b16079c15e805d05ce2ebc10687652195185e03690d70c2e03748478bf48c2f435c30b820d029e2fd230bcb41033e3fd40c280cd017e0174884824f10f6053c5b78c1121662d1403b91190c921af430b5119819602fc7f981f3222f41ac5f85109833a442288ac5691829444e6028f9518054446372867897d72fc41118beaa21715bc14150d7819a032c0a790d69683442c0ce8ff500ba2e845da80dd049e2d041739105041a1df4865cff5033e2f1c8868185019602cc30d87090cb609c42ae90ca96833fd40cf8bc7221a06745da824f174203740c280cd019602fc02e910f0166186c384861122222d0401a808b070a0dfc5dd8389177e3f0c5e551119fea2e84859815516d1443e03d8077175643bc5a0510d87660ed45dd8f951771442e0ce82992213053c5fe5107876602ca882cc9105322eba881cfe91a35440612a90b8a043004c05990210be9196635e8658a05f15a42a94c1f983e31ac041902ea1ff0a9c86342238372088a376c6ed0e0543f603381a30886050231bc19100f218da342c6f90d0943ee0f090f9837208f287bc1011ffd43d6059861b0e12184404450f38cfa1a4a878c569050943be03f8229044119ee12b90d48c6f0b440b1867b0d7a18da876c04f045a06e40ed50eb8c3a02ca811c0b32046058a7bac0b307ae3dd430d50e98106434a111c083044e088a43dc14b10f5439e16f82bca1cb06dc7e24bb3981a2eca871d09b0c2943860ce90df84aa0b6a86ec3f90825436e03d82189fbf3f7c05950d99f96040c0c1509d8102177c00c8053009e40f283fc251044905be0f2816f213a41fa30bc6230c2e02cc1d783b3076a0e44602509d833a0b9c06680cb213a435e60a90d58ad2155a84ecff5033a0b9c065814f219615a45e5507f83ca2dae7e581031fea42745b4887b82aa2e820b7c1e51fea05bc2cb858b10f60adc15c819d04be0b6a43dc1e500da3fd460690d5176507960b788bb03ca2f545e6887b160a08345eb8bd10556053c5ce487b90f62dac032804700ea02ec83f8be683cb21ec5b581e521a3) (ReplayFast.packedGroup 6 0xdfc1c1838505d640a2043c52b04c2095c12180cf018212140c9807900ba021c8878f9506fe0e0c1c282eb05ee41dc28685510aba450c62d8c9f19de337c10680df076a00ec8865143832601e402e80e1075e44fe059861b0e12448e34d83d2a0ef064c03c912318b6327c677820d01be0ed483b5123832601e402e80e1075e40a46298c97036a0834882510f80ba33f464d8c5701c20ebc0da820d186702cc882861b0a1a1c242a8865b22a114ae83287310a5612142ef858b0b2a0f1c1e18ceb228611548a38439094213644ed452ba0ca14aa2b5c083044a008489f452b8ad617e42ef85dd010e093488780851f2a0f0c1bf83830aae156c1c2802f0046007417582f70aba03441d380d3012a03ac290852b03be30cc8a2510f810e09342b58485032601e402e914719fa03ec07083af2045021e242819300f2448c04380850786008c1c1456b8bf21774033910f077a155c2b5913f22b2034403f823d0ead456616685dd01da0b9c8abc23d122d0fae04283eb06fd44fe2ee80830442089406881b9227d443e033819300f217e402e85df0bba021c126910f010a3e541e1837f070603442ab855b070a00bc00e82eb05ee034c2ae83a7012a03ac290852b03be30cc6778c53192e0ebc8aac20d1fd930ce0c9807900ba0ed48148c3318b6327c1058feca21f12140c9807900ba33f407083af0166186c30f87090df21a6c346910f0aae156c2ae850d22aa147c6755155875e038402e83d7093e0cfa887c079090a33f4070819300ba0ebc059861f0df21a3430e870b0ca6019c1e38ceb221e08628a9c42d0281443e02e81af002206d419d910f18ad021e242819300f2448c89e80872151448e67e83af224545462ae8270a29f008c068514da13e32fa852cd0d00f20eac8a68c85049642928a6cd0d07560db403c815f0bbe17747e78ca521de2d841d1817f07121f928a5c52f0ab5450e665826322850fae1f580d0a287427c65a513f81da090289ec08304ba089401783c30705448e02e8c7b19fa020c869825d01c2448a043c3b5090a01e402e8087079a0ef47ed8c7b17e219dc042837f01ba00d41c2907d0486092430b85569fb70ef412e8fda810f0ed424280790bf2177c2ee9131010a0f0c1bf8383070a00bc17582f7074e021c89e90290cee0974112502980f20384814513d84860924068822501d631aa898c05d180a31ec06e808321a60974891c22518ae06e41278c2f219702cc10580392195446e2ab9121192e15ac67750179a3610e45e54b4196ca40246884677990a2d2c63e8485201231ea30bcc6b0ad631f22fcd11b0bf2185c06680cb202e19dc5ee9121226119de5a081a30cee3dd288cd0e919112d062fc8b41227a032c0669017123a450a5a0c5f91682405c88c91230c2e43a4820818500ba02cc30e870b0c6641040c28166a27b17e45a090172232185c8749041030a0334065805d227a44fc35081a10cfa450c8a4c6250165451e5e384851775448e2fc80cd0196448c0d1914722423dd28a3c1a3202e4516601814f1771450e8a1824d1992448466b5143a1d231bc63b9121225d45068978cd6a247185c89181a7123a44fe5a085f90c2e069c8069017019a032c8908cb0a24717e45a09017223243a489f5119819a032c8a08fe919ea448c88c51418aae44842b58cf5075e33ba89fd139034244ec12686172082061402e80b30c361c2434d913d1a3612147f3513da02e2d042fc80cd0196155c890855d0ad633d4601910919dd44ee6648cd51f2a12146655139a152121464250178cee247480b867719ad405e80b86772261405e2fc90e90cee322430b85f921d2410480b818500ba19dc89780b30c3a1c2c3298633226a058a89bc38506fd44d60068218a26710e45dd51318c2e2f9a897c24d1911405e33b83b51a36068c7bad0171829330e2618f7486eb0934007801102d20dd410e4b41998617e45a08ca8998717e45a08cc2a0ef017483b4cc39986305288ccf951a05444e21c90489987444c2fc80cd0196155c48e82e721d2177448b823b036e17e406580c50402330c1559016a227185c2fc90e92082061406580c500ba17742ae8677123a15c41738647122e08ec11e81b72012080c291826f17f333e41d88d06974b182437c865f04d9200630d80b28cef2d042fc4647a24a092463745f98c2e061406680cb00ba19dc5d285570aba191c2fc8bd117de318c400807901ba2fe41378c4497f317e45f780dd0c2e2f4403c8647030a017433b8c63100202cc30d87090d3603340658ba50aae15742b5910918b517e60658ba50cee02fc02e85f91822037488c9117194a2fe40d781b5222544662fc8ba50cee083488b8ca4a227089464245f98c8e03340658ba50ab6143430b8185017e017488c85f9179a03748299113044a00bc0d78383220a01f45ef5113a0822f4c0da9104a0a70ecc1da90528bf3446432380cd01962e942ad850d0aae061402e80790bf244bc898910507660ed4889513181be03845fa856b181144be06580bf035e06d489745f981ba01e488c8647019a032c5d285570aba061402e911722623fb42fc5131819a032c2ad80bf07660ed48968bf9035e06d411290a8a25b147c64b5119819a032c5d28557041a447488b80dd0ace17e41d78c9e8bf3185c5d2912b00f203340658557223a191c0c2805d0bf2))) (q (q (ReplayFast.packedGroup 6 0x2cc30f86f90d1a187438586530c66186c384869b010e0dd4674821b168142a60438f7b169e341a7bdc3eb049a01e40c8805d0166187c37c868d0c3a1c2c32986330c361c2434d808706ea33a42fc805d16820ce41b8842d043a12ec0da83c918cd33a62fc805d229a2d961dd83c91a212d0602e833916de0f421f5c191010e01e45b2836d010a0f041bf8383070a00bc17b83eb2152434c89e822504a23f9c1d68ce916823dec01d90e3011942a604283c10bf212dc1bf836d21520eb41f18c7c87d70f04042838305ee00bc166805d07d6434c89e82251f22094485b512f80ba0ce21f5c5f9078212dc25e808507060bac1bf838506da017485491510d121a3438486f90d36187c1e880b318fa090c1f5912ea2a317e402e914c98bf17e46299081078a2ea425d843f02a6317a8a7c43f09b9453625d842d067144de2ef83c5097612dc068843f01e61372838c3bb09752d960439029059a17e42cb858b1912341c04190d318ce2d945fc837321020af45e5829912c52d96644808321a6319c1668f91032201e42fc805d0166186c30f87090df2181434687b7195208345b28cf921020f145e584bb01f60a64216904896cb0bc404185f900ba0ce4039842d006a00e425d8b65187a033c83847b78c3e1be43228c890106434c63382cd1f2217e402e87b704a2082c0d8822503e600840158297053204fc5e55029832201e42fc805d079212dc25e913721d20984890855718ee45142ae90290d121a3438486f90d36187c1eb80b30492185a89bc5f9079212ec5a79139226e4514840843f221e32040a98baaa28b45146758c7707563f6c677514587620eb463d8fdb19f944e6124824f188944de2fc8b4f0792064403c805d0166187c37c868d0c8a40a489b8c7721de097443d5137879212ec216819100f242048878c410caa2eaa887c25d0a3e156a877c05d18a631dc64b808304ba089410681af03e940a62fc83c9097610b402e845322612d3e1e4867a8cab03ec14c90488a5709448774087810e346c32a80870a5619dc0c9807920523fa4126805d0166187c37c868d0c361c2434d86111f2a33e45a78085168234441db9137214d335e0428cd6a05303540708b40a01302cc672c61d0e16194c10c4cd7876e03cc8a78382969f017404284a509420ce41e882eb070a0e0232ac0870caa19de48e8cd68cab14ac04280871fd2064c03c805d0caa033c121837f07060e1417582f7169e43a4129913918e631ac814803b01be41ec33b4b4f8a561954067824319ca094488780df01c22d3c8048c9ea21f021c295808507060bdc7f4819300f2017485bc0b30c361c243028f7b80ba319c6548ce9041a42da672c08719111956295808719ca446432a4ce5810a17e406980df01aa038433b8225004203441db8c9f21de2d7a32ac087059a3e442958fe9032601e402e80b30c361c24308808500f217e46448225005e06e41c08c3d070a3dec01c808d16c914ae24280871a0d058602e8ff3041a32d416f8c9a810f01e42fc805d010e05840428f9507860dfc89e838319ea0e1464282eb05ee339401d852b1a1a40245b080d507d6090c12b8261194a318c0da820d0ca10fae04283c30706008c1f585568a5701e402e80e1075a14ac121825704c2098c6528c6319aa08340c8910c8a570eb407085570ab6157428683d31eee2f3a0b0c08700f201746818161077a443c121825704c2098c12e8ca518c6335464280df036a08340c8852b19ea45141b98654a28b0174059861b0e120d3430290b719c914ae1de83b10a564412887d06502c3021c681807900ba343407083ab02c2033c121825704c2098c12e8ca518c63354642820d036a06446194c398aa217de2ae8fec82c3021c68681610bee321461c9077830e30427c7c20d04e23e3c7f94c398ab614340438d030bf2443c66a82dd20ee30e48a1c3ab00ba0bc419d510f8ab614341d580e100f2017412680b30c3a187c38586f90c66194c3468375179e30e628f8cf4979f017419d45f78aae021c2fc85dd0106434c110822518c600840dc80d1187209f4105824101221f820b0c0871a06343406183c719ea0bc42fb8cd502c232145e7914d2089432e7f986430be64296384850d0cb645442a94bcf8bf20b6c16e80871a060bc41d580e100f2017483b833b0a1a154c2ae8bcf048a329416f8cbe979f0eac059861b0c3a1c24385869b0ca62f3a83bcd030756038403c805d0d1a1be430f80b30496318c1588c11029e451a0b0c5f905ba0a5c68680e100f20174869822518c606bc0dc8c39041600e403986050e1217c40098161214917de04383c719ea0bc406183ab01c201e402e81910bee321412680b30c36187430f87090e161be434d86530d1a0cec28685530aba2f3e1e9821b86e2086a2fbc05d21a6089463181b9049e432c61c452b8a1a129e2b38550810f021c1e6852b04ba098412b8243019e0304242819300f241dc7ca837f20120e0c175910f169e0f9402e85510a1a17dc6298c97041a129a2fbc05d076a17dc5e74b4f81be03545a74bcf80ba2f3a887c485032601e402e867718d642a462080d5006a0ed4106910ca0ef097413082570486033c02e8c7b1936315c06f820d0ace129a328c0730c0a1c243288218894f06d42a8850d094e4412043c52b04c6090c06780c1090a021c89d8ccb199e) (ReplayFast.packedGroup 6 0xbc412780b30c3e1be4346906506750236615808d043a3dda893c70b0d2d30ae61583a9075a0eac33d8fe6985702341e685f90bbe30ac25d84b70cf63e448a79126a263020c12880d0a24f17e425d842d0cf601e40c8805d0166187c37c868d19b633e21bfc08506fd336e02e8cda985702341e48f9118ce01e40c8805d0166187438586970ca618cc30d87090c0a0f241e283c10192021c8988ceb224e30ac1bb513180f2064402e80b30c3e1be4346861d0e1618cc04385f902d203dc00780fb0672454c5e55057875e0eac82b408d811a44c28adc05d0166186c384860500e600148824b5b81060884349c27d01a10236349808d19920f1c33b408d87521a4c043807900ba06440468f910166187438586330322021c1bac07902cd02360c883a900f20f0c1e38ceb18a6093c059861b0c3a1c2438586110c66194c34b912706ee001c1ba8c770a5602345ad5127849e01e41c48b5b0a56449c63b4c2b832201e402e800706ea01cc63b820b044630aa349c693226319ec890c3cd0bbe13640438d1b215b3054853c4c313cd336e19c82eb05e2340468346938d26335462681930cee033c1d6808700f201741e18ccb05e22d24832914296931a2c346870b0df21a5c30f837701660e241258b570a5631ba349c3ad00f201740c886931f2202cc30e870b0c662d2421690170192021c2fc8cda9693187c37c868d0c3a1c2c3198191075a021c03c805d0437086c19c46938322033c06480c3075a01e42fc805d0d2610b489080b3049a093c6318c41087208945d4802b02811a4e1e18191075a01e402e915901660934127913118820bc4295833916921a4c1c490ad214d456602e861d0c3e1c2c37c86330d1a0fac19c5121819e0eb430e861f0e161be4319868d07d62f3c832c50d205d337e0648cdb8282134e0c8807901ee05a21f5c191010e01e410dc00f02d1021e2fc808704360fac06980dd01be03540708bfd17ea2d1412a82db00fe302416f83bb19bd0fae1f58cdb09a61d9612f87651239336e8908cdb07d6086c33b867b09a6303462d8c9f048e2faa606d0970ced134e043821b07d617e425b912119b601b466484d3210230325f5c5f900ba098c16e85570ab60a5c2ae850d0a3e44b4629820d17d5336e1f5821b19b62d0433b4cdb843619dc1f5906519b645748ac83b1010e17e425d842d096e086c8ad80c104c6333c665915f87c60dfa8add15d00ba155c2ad855d0a1a159c62d8c9f19a608348ad833ca2bb090c2ab856718b6091c64f515b8d2609c433e866499a70bac1788d0119f9134e66784d319a5456683280870bf20fac25d842d00f201748ac80b30c36187c38486f90c0a1a3419c82eb000e0bc468080731936083462b51598436061c398826317f9336e04385f907d612dc25e84bb085a086c02e91590cee098466d5159a0ca021c2fc83eb096e12f425d842d043619dc8a8c3ad00ba336c121826304ba31bc6268c91036a08348a8833905d60bc46808ccaa2a31a2434887090d7a1a6c32483d703ea15742868550a29b057c0c3908d17fa44be15882dca2430fac04385f9097612dc1e685df211311cc26e4cdb875a155c2ad855d0a1a336a832c3eb04363dde33d86769a0302141c14cdf9fca034266dc33f1eee0f5a1f5c21b010e08761e486768437086c06e80df17ea08741f54c5f80d2094c06843eb8cf630521c8cb5f0a5631f210ec21b01c22d94043421b810e0fac126821b06da0f0410e83910ca32d047f34391810a021c1e0838305ee3e5466d807918a60e4433d8c97041a06d401d805d0ca10e461b68fe6843b0874043821b07820fac1d68391168202141e0838305ee0bac01680230bf212dc1bf867b07c6093403c85f900ba316c64f8cdf036a083401d80730c0a1c242f8864300263fcc07d8297027e2efa1c8c085010e0f042fc84b706fe0f8c688436f810a0e0c17b802306fe17741298cd701a203ac7bf421d8436021404383c1070617e425b837f070a0bac25d842d07d6093403c819100ba02cc30d87090d36187c37c868d225e184425e83d10721086e04385f904360ea425d821d06de33ac840843f1776054c680465584c244821b7c087043608742fc83a9096e0eac1b78373138e317c68c82610ca9317e2fc83a9059a165c2c58c5f0cf62fe48548c6721020a6415e896298bf0b3417389bc8cab155c2ad83e90a3e33ba10ec5f9075212dc1d883ad19fa134c602815b1a01086e10d83eb049a021c2fc8511097610b468c8b4118be087432a8ceb21022eea68cc5f90a2212ec67c90a9087e054c68c43d58aba0f5a10ec0870bf2144425b84bd097610b41f5824d00f2064402e80b30c3a1c2c329861b0e121a6c24e8c5f036a08741b886552152419485b85510aba0f541f69089177d42de02e850d220a0834896506584ae4192854ccf921022f2a32ac19100f21952832c511059a17e42cb858b21aa33e40359081226e0af45e582990ec114461e283c919f1086e043851104363dee6838ce987922d0613087648a232d041f5824d00f2064402e80b30c3e1be4322861d0e16194c043849d1ef6315c64d81b5041a087483484e90a7a144436fc6df0e1a1c4c2f44b4187d6093403c819100ba02cc30d87090d36021c2fc90a904a6086c68383c90aae419425b855d19fa12f41eb421b87d6093403c819100ba)) (q (ReplayFast.packedGroup 6 0xc89e825d10f60872001c07900ba02cc30e870b0c66186c3848605010e000c6204273811a3244635913d04ba40a41f58ca482c309cc89a816121d209cc48e91028fff02cc30e870b0c66194c316cc890c2f021c03c911484e7058406785f9079209cc636912f208909ce1e183c902c243a40678333011a021c2fc805d0b16165413982dd052e0a9415884550c5a185c12287ff13b1185e046807900ba02cc30f86f90d1a189c8b187ff197e185c89947ff994a10e45d7462d8666321463d8bab05e21ffc21c862d21e60ce2139c08d010e01e402e8273224a41da139c3c307920584874808d010e01e402e8c6f190a31ac63d824905e202cc30e91590e1610bc34b8c8106ee0e1c1af8c7282c3058489a808d02c209cc344cca90cbf319c03c805d0166187438586330c361c24302808700070834039800302d109ce7fc8f9082c3033c04685f900ba0f240b080ad032631b46318ca505ba083414b821b2196321210dc0cf018608940d7903a82c30f24067808d00f217e402e821b05ba0a5c0b08c63194a083412380b3208e30920b0c08d04e6085c0b090550c13092c622416184e617e4067821b05ba0a5c16d83c3011a01e402e80b30c3e1be434686450c12185c0b08c568c2f01e402e80b30c3e1be434691430a1a42ba304c0cf00ba326c1788339191a10e484f8bae84e7033c10d83c30186023403c805d0c2e089401581b9184a307c1238c57183200e410780730c0a182438486f90d12197c8a182730a1a42f260fc0cf019202342fc805d188a326c60f82f10072082c03986050e121a2419c842d087205045d74c25819e0f0c02e80b30c3e1be43468645184a42bc7f7850d041a450c62b4c258bf2033c16e82970186311460f820b20bd185e02e8c6b1882091c10680b322b6429430d421b87920234043821b18c632941b7c20d1169086e1e180cf0186023403c805d06de086c11281b907d631346488c25048e083401c910c87d7023403c805d227202cc30d821d22b21c24286869b0aa6157425183d686df0f0c067808d00f2017489280b30c360874384850d0d36154c2ae83d7196a31348aa8c908437023404380790bf201746358c6f049202cc30e91590e1610b421c863319be2eaa046c5f904ce0234034825304360ea41f5836f22363fa404385f91a36453c3c5913686df0fac1d4825306660ec41da836f19ae3f0c5fc436f9a1a33f41b784b687d70ea41d683ab20ae3f9c25b865506de33aa10dc08d04a617e41f5861704360234129806904ce021c2fc8cb92236334a65cd1610ecb0ef41e38cee8c2f086c0468617201a1d9465c891c8ecb185c04685f904a60b74158821b010e247419985df0b1616541e483bd2242136422a87b68c2f01e404690e904a6086c3b2861700d2021c2fc8cd38f1603440798d108c2f099c02e85570ab63f0c30b850d199e334c1269074a2430f241de8d0c8ecb086c04690e9010e01743b29103a2823dda3b2c079077a333c8818c7c8437023412985f904360fae0c8914c84370fac04687650435346625d84b708e6114210dc3eb011a086c8908b411a32346a10dc3eb011a43a403c805d2242457c8a080b30c3e1be4346861d0e1618cc04380790bf2017468d84bb085a086a8afc08d04a64352890d15f093a44823d2c3890f49457e046825321aa0fae04683eb201a457c48e8cb1878e32c28afc3eb22be24728b1c339001e0bc409b8bbaa2bf0fac046900d079232fc2ca83eb011a17e412982dd0562162c19983c908aa0f342ef84d9010e1ede4f384a313b10fae1f587b7226b064433b47b787d619dc04690e907d6450403c805d0166187438586530c66021c3db9115a26a05a21f5c08d21d2021c03c805d07920f1c63683eb199231dc881c24d20ef02cc30e870b0c66059a636c191032633521f5c07900ba41dc05983eb18da09346554c6d811a43a41f58c6ca0ef0fac1e183c9011a094c30d821d0e12143434d85530aba0f5c65f8cab196b128c8ac43eb87860f2404690e900f201741f58cb501662ff41268bf0996b0fac046825300d20874286820705562ff46088ba1087245621f5c3cd011a43a4043807900ba177c26c83eb0166279c2618cd5049a32121f5c08d04a601a430d87090d3608742868553040e15741559109029e2f1a10ec61f0df21a3430e870b0c66450c5e783eb19950236046821d075232d265ccfc31971087610e808d196b095416690d50ced087610e891d011908762fc808d04aa0b6c16f83bd197202341e48b53078e09542fc82db05be08746584b53832641da10ec08d04aa17e416d82df18920f2404682550bf20b6c16f8cbf011a0f0c12a85f905b60b7c03c821d0496419465a82f1228609542fc82db05be021c03c868b0e161a5c1bb838918da14ac5a9421d8bf2095416e829700ba02cc30d861f0e121be434d868d0c8a08745e7801103f5087612a850d0aa644542ae9108811b023410e8ccf220619dc7e1c2571f85440e046821d199e0ef433b421d811a08741d491030cf6457c68c514f875217e425b8bf9229e33ba8afc3a90bf212dc1998bf91a22453e042915ea207440c1d4867a843b087433d914e843b08748a7cf91229d458667c83b91a21453e0c88f7780f20174615c0b30c3a1c2c319808702cd08760678191011a01e402e83c3077a0f1c67e8c5b19de) (ReplayFast.packedGroup 6 0x40c7fa83bd04e21bd45df4271811a44e41de8271019e030c2fc87ff02e600ac1128ff5020615ac03d864704e51ffe00183c9043a0ef413883c70752033c02e8bd517be2f845f28bdd049201f404380b30a1a186c2a987090aba1a6c8848bcc8c47177c311408d811a1d963168ff51ee9197e2fc865f0c59196e32d8bb88ca319445dd470d818617e432fc17302063fd45e5814b173518b60018be6811b1c3412b808d21a90fae2ef85dd010201fc0428b4307461e945ef408d811a3f8c001858b0b2a0f241e3865f07d62f848908ff50c5a2efa32fc003078e030c32f43eb80060f241e383c3011a162c2ca83eb17be340c7fa8bbb0c5b115421c89d887d70fac8748003079208741d480c901863f8c13882570bf218b47fa81730056040c101850d010e09342b5c56b175518b61f590e900060f2410e83a91fc609c412b8bd3049a1d921f5c003079208741e183a901863f8c13882570bf21ffc62b83eb17be340c127807b0c591ffe00183c9043a0ea406182570bf21ffc0b9802b044a21ec1268899849e310243dcfe304e2095c3b247ff80060f2410e83a91fc609c412b8bd1049e1d968328086811b0234386c0030d1342fc5ec80810bf205cc081814b1705188e040901f02e6007c081862301a102367f18271011a19ea138c0dd01c23022046c003079208741e383c30752030c138824d1fc6095c2fc8689011a2f847fa8173177e040c37ac14b171d1a26001865f8bf22f747fa81731772040c32dc14b1711023600185f9011a2f7c7fa81731776040c328c14b1715191e00183c9043a0f0c1d480c30bf202345ef8d0318ae18b67fa8173177603dc30bc299222509c67f1827121d2185a311c0eb0305185e0018bd30c133fd45d580810bf205cc081856b82962de229dc339072340ac30242718cf60e4412b800301860f0c1e483c70a7609c41f5821d049e15aa1c8c0d501c20e422b5c07d0752095c001805d0166187c37c868d011a2f8489090651fea418c5df4271800617e45ee827118ed14ee00185f917a209c462043eb800617e45ef8c7b04e341840b9408d800605bc1b8808c843b06540cc8bc71fea2f92046c07d00ba021c059850d0c36154c384855d2245021e02e807d0bf6450a001c087116a01c41f5891d07d6425c001400d80ba3e3a001c08d001a000c1f5821d075202bc03c8c9f1682316c1068898843b0b341d485f9043a303413843eb811a021c139436f875244f48879144843b327c635825d0ad5000e001821d1239086e02e820d043509c663e825b06dd0876001821d001a17e413182dd07d609141389097052e01e462d82b116822efc3b2912101f6063c8894271843a0fac12285f90006098c16e8297001a01e402e820d1fe6192432186bd0e12188c32d80b304e2064c2ae91210aad0fae10e800d0006098c84b836f8bf20b7414b805d18fa020c869822518b606bc1068247207509ce17389b4800709cc03c805d043a023400190e90c8e30aa001c00304e63e4404686888007000c139c191030e2ff2001c003011a44947bb4003843a00340468273077a3f6c8ae8c6f0322000a139c21d001a316c667824f0322182210ec08d19520874006808d212e327a10ec08d195202346488191001a327c1de827321d2098410e911a84e702346488191010e01e402e913920ed08761398c6a801b023404385f90b2e162c00683a901620eb41d590571fce19445f5905906de3e548408ccb043a315a1b7c3ad010e0dbc629421d857a2eec0b0c29912bd0036006891d001a0584874914100f2017433b81910ffd05861f5800d02c217e467c821d0322063c29d8c6c87d7003430b90e9228219dc0c8807900ba02cc30e870b0ca618cc87483ea8c2f00340b08cf9078a31b410ec00d043a3e44006865e8c1301e402e820d1fdd0fae006862c843b0234654800d82c217e4006826305ba08745a082a519610876046821d07d62fac82a8247221e314a1f5c07907920f1c6298cf5041a064c7e7421d992e0f1c887865517d61824635400d82c20234043807900ba087400690e91682191c1e483c718da31dc059861d0e1618cc3299114801b058410e85f907d600340c8818f18da332429dd05b176900360b0821d07d6023403c805d001a3324626910f041a091c63781b501ff42dc61c400d82c20874046808700f2017412480b30c3a1c2c31989ed02d2003407f80fd0a7627ac27485b10a2617de89486d68a77147c85b8c5287d7023403c805d019e0f241e38c6d18a63324127820d0166187c37c864507d614342fb855287d7314c02e906921dd0876046808700f201746488c9703223e541e3910f193619546358c45227206d44f690b7016614ec4f5861d0b621c2c28986330dae05a438680ff01fa1bd20b0c21d123a087489a821d02c243a48814161811a08740b0807900ba3e441f5913501650fae7c885f90c36187c38486f90c0a1a343228cdb085a12ec654901700ce10b42fc805d18ce405c1068073000a07cc14b8144843b058410e82630e6108760468161168217e410e819118da12ec25b842d097a454210ec08d00f2017410e91250166187438586330ca6185a139c07900ba023489280b30c3e1be4346861d0e1618cc04385f90f0e05a407b800f01f60ce48a98bae843b0234139821d2272091c626421d84e6058403c805d0166)))) (q (q (q (ReplayFast.packedGroup 6 0x194077829904360f1c068807f015a0faa10dcbd1173a0a642c58595169e2f7422a8be5087225720b7c257011a05bc0358333078e156c10d83490975086e7f182570b2e162c15e85df0bba058407780d100fe0e8c10d8ccb2276333c3d28b5684371d843c5878f0efe451c1b8829918ad05be7f185970b160af405390410b2a41b433d8b4f0752115410d8ccb189a332466a8bb5199e0bc421c8485131623c40f6834102de2d2210dcb4f0cf63f8c2ca858b08aa0ea483685df09b212ac8a384a701f6315c6758d030436185a255c95f0f6e318c14c8bc6894f0ea424291471822448407d80e5204505862cb858b057a000c5888b0116423db40b040ad87460dc43b5408d811a2f9c05684a684e3346c2ef8270894f059c68385df070612dc25d844308a70d9c26e43838bbe346c242836704e313648568d10815b023482080ad02ce09c484083bb014e344483683a918ce30540da80e5201109c613883330772341c2ef84d91a3612148568cb884e30d9c1e5416780062cea046cfe3014e059c5f08bcd01ca023433d41678cf63f8c053904107520f241e3808d0436059c60880e52241086e67e80e51809059e83685df09b212140b389e70e16128c34581ab08a6300a0b7cccf01ca2ff20b3c633090a059a07fc0031612039459740ad9912019c33d8c7b1fc631f41d58c4100c2000c58a80a720820f241e380ad0166036c5a580af808a4052056cc7b18ee0bc45e98c85090a0eac0018b1520821874385869706ee0e1c1c48c731696012c80a40a7814e09341258c4c814f2264637408d878e41b41e483a91fc64104059861b0c3a187c31087090e161be4372869b0c66191433c80a7011902ae12b90f0814f0f2405e80670006029c14b80ab015a2c12055c0bd00ce000c0558b21015b01d400c813e815702f40338003027e006426980751ed9029e16883c720da0f241d48fe3189a333c66a825704ce06d40fd850d0aa61574884911c811b188437286bb0c3a1c2c31983a918de31ec5e98c7d190a2fc424284c3095610b466f4003811a000c2fc825f05ba0a9416d82e9014e023400185f904be188c0b783c91239029e046853b000717e40558085000605cc0168383078205ba001c0ab010a03fc05780a7015a023400185f917a22f541388bd304b60b741128297005e086c1c1427181fe000c5ea8bd10156023448e80af014e02b404685f904c60f0c16e8557052e157400640ab811a17e4055808102e600ac82e80ab011a24740468b730bf2407c07f80af014e02b416685df04c60b7414b90ab03063fc40b783c9181a12dc25d855717d612f4216855d22a2003462d416f9fea02bc0b7814f032e30420b7cba1031a2f1a055c0ff015e029c056808d000617e402e8bd117aa0834055808304b6089416e81af207d02ae106800317be02bc05380ad011a17e43168bd304c60b7414b800d0156157432485570aa61af41de83c70a1a1a445f0914317b902be046827102de02bc48e416f894e09c407f808d00062f445ea824702de2472138c4a7011a09c429dc5f904be0b74152800317ad09c604685970b1609c429d8ff50ffe1826870910105be0ae229dc0dd00062f32138c271094f17e45b5427181fe0234166800317aa2f7c5e88271075630345f04271841a000c5ef807d1f9d03fe04680030bf2165c2c5825505b60b7416f86af05710236001868901fe023405780850cbd02be1e18b40811b03fc7ca808d000617e402e8271014e02bc10e83c10976340445a842d05d60bdc7fa8bdb17aa2f745e8803b041a14ec0394271811a03fc89c816f010a17e41388173005a1c341c14271a27218b40b7cf95000617e402e83c3227a340401682f71f962f6c5ea8bdd17a241045e9803b01be083403986050e12186c32180b320d20eb428684a717c103fe3b2827116821824138808d01fe3fd445a808d04e2182407f80811fea17e40b9810310f609c42fc8651097612dc046860901fe02047fa81730206177c0b785510cb610fc2b5c3ed09b905be13885f90ca212ec216808d0c1203fc0408ff50ffe05cc08186f504ba03dc89c805d0a1a27ac106856b20d201ec0da8649216e1af4315816f177609ce14c813682df0234001816f06e609ca4f5c08d2259194604682710c1203fc0408ff50bf205cc00f802d0ca2314c28f8b688ca30234138860901fe02047fa85f90ffe05cc00f81030dea097401691390ad6196c5b489eb0ca12da62c5859520d527ae0da807b216e0ecc5e3814b172d1bd62ad851f0cb503fe89c80030bf22f7c5ee8bd101fe12ec224843f173a054c5f140ff80062f748878bd3036a01f45ea820d01be017410e8be520a603fa304c271168209c437a8ff5116a02343ff80810bf205cc081873104ba182432848b5832a062c5d047ff81ba037c5fa460985e20ec403e9139010217e40b981031fea0174059861d0c3e1c2c37c85f50c8a18243ff887b9752052c5bb47ff810217e40b9810301ee3fd402e81b5002600dc5be8b69041a0a647f946f584e2000c5ef8b41011a000c5ea85f90dea12ec25b87ff08e62f8a3ffc00302b62f3237ac00317a20834398825d17a606d41d8807d0492037c02e821d186509c604685f901860f1c3ff8ff502e6040c32d808d019e030c2fc87ff02e600ac06482710c8f14841014271818617e404687ff02e6) (ReplayFast.packedGroup 6 0x11c04085df216918760c1901e895702342fc84aa8c2f07447b245f981de019429dc0810bbe01d48018019008e40f2288c05f00c22ea2255cff50102000c5888b2b16122c04127818b0532079659d807d00c2000c12b8fe3165e03fc1d580b30c3e1be432281e503f606bc0da82251629079612b9064811b02340f28be7095643a45ec8bcd03162f4c1268bd501c62f541328bdd00c6098487490410a4242ba255c1e5011a08645f34273836e098410dc0690c8d08661298521205d07960f282e7011a08647bd862a843302340f282e70432086c2888272894f06dc0f0427380d212aa10dc08d03ca0b9c10c821b0a2209cc03480750bbe02e405e84a6843702340f282e7043201a410d84ab0a23177c2ee80452086012c1d2882910620dc441144ab81e201d210dc08d04c20794173821921d201a42ef85dd1682030c05e85f9008a14841018361036e0e743144219895633a40b341e583ca086c33b41e5843602340b3821903ca402c60a41e58ade079210cc08d21d2410410d81670322450488c81e504320d6c5fc80b300c633e210cc25300d218743858653043206bc297820287d70d24228421b811a094c10d83c921a90e0e1c18c0901b62d121c1c0e501ae2d7a138c003162a03fc5978b27049a0eac03182f120e9086e046821b1a0e000c59580ef1a06301403485df1fc6136467e84c300ea410c415421b811a086c0b380ef04a643a42ee83b904e20e0c11f910a870703bc816427184e2346a10dc08d1fc6086c1c14265878e195210dc56903cb0ee4077825321d201a42ee8283200608fa046c21b17be02345ec913917aa2f340f28be717b22f441f583ab04c90fae071818b00c201f4059861f0df21a341f5851084cb09945f0451181c6062c030826e87d70f242ae85570aa2032c286851f09760fac5ee41e5811a086c1738003160a0d9c0f2426580060d9c58241e597ca2f340018b0500ca2f7c0f285df0bba2f8426c84c3145a0dc450680af0745086e132808d199619dc65580031642086c1b383c905ce18b42ef85970b1612dc25d84dd08ea110c15e82c887d710b4833421b8436000c1b38b2084372ff466a848505ce177c66784d904350dce1e2852884cb0fac6838265011a0fac29d81a305ce44e46548c15136a064403c80e3137a0dcc5e5805f0166188437286790322319c14c82d084e726d42428d1a84cb0fac683808d05ce0fac1328ca90a761444139800309a62c22139d13918ce0184071819100f2185c25b84bb085a188c31c863b0df21b94313862101660ec485480fb04e5188e25e81ac8c2f018404180cf16ca08841168feb041230f2288d1390bbe05fc28880cf096e12f460a819100f2038c39486228a7702341f5853b09a6059a29dc2e70bbe05fc29d8d1a8a23020c2ee90310441099604683eb2272064403c82651952185c0b380650c6601fc07480d107760f148368c891a22144430e870b0ca608640da8c668c67023417385df02fe177411e87fa87d70fac12e8083044a06e410b808d2272064403c863318ae326c6178c0500c20824071836f1fdd18ce04683eb04ba18cc06687308c671774041825d044208940dc82410042006c10b9139032201e4001836f0c660f2406880e90c862c62319c2e72272064403c8633202a190e0018b11211e42847e346338006177c58c8bf5194a03a424280d1077a136410d8c9e87d70fac066862d81961cc21f5c08d07d6000c59585df05ce18ac1e484b7097611cc229462b936a177c68184a5094226cc4db847309ad0fae04682e707d60ef430b84b7137a26d41b883e3135d18a611d80a28c4706b4420883b0c760dcc7ef461b8c4202ca30bc08d05ce12ac26985f98bba455a29dc485107512ae0018f6d13690fae1f5808d0bbe0b9c4da84850956318a288c3ab2125134e022806520290fae04691390bbe0b9c1f584ab8792129e25b908909750fae030819100f20fac0da8ce5094e327c6048d0d01c6441a253c3ab0166039c0728bf487d7177c26c8bf1190a31f4242821b898628b2046c08d04362f9c133912a877301247cd4271890a09c21c1c5df09b2000c7b68b37165e429c584421b811a033433d867704360234066867b0683000c1b38b3a84370234066867b1a0e0234066867b0b16165c1a082bd04350d0604680cd0cf6068c1c18166843b03cc1dc80d0814f03cc1dd80d0811b029c046808304a208940b380ad81de0582053c08d010609441128003015a02f405381611609029e04680ad078e02f40418251044a000c0538161164105be21c8a58815b020c128822500422d6c2ab40a780f2029c7f1808d0a56088c10b906d228a02b433d80bd010609440b08224815b000c0568b2a82c3008409bc01b00e902b60018b11165e2c3457c824f007e0e2406d907a811b0234053913517cd029e0538bd9169e0872053cb4f18d90236820808d015a2f9c0b781610cee341c19985970b160af405383410ebe257c2428bcb01f6319c68d8511036a12ec21681370c521b9432b821882c302b433b80ad1a0e02b45f385970b16023415e816107d60eec10d43eb8b16165468c421b84360d044af421b82ce086c1a0cc6705322f2a10dc5df0bba258c1b8895b06c20e720b0c38302c105be64480ad8b2e162c04682bd0006177c2ee82571fc605bc0f28bd917be2c145e88b9d17c2)) (q (ReplayFast.packedGroup 6 0x10bc20a4b798a2a2dde32486c896d30fdc5b44b6b8cf21c625b4c459217610543538714825712442114125825600640924b65863e10aa5b0c58b0bcd2d7e27d867f0dc12d6e07680a296af12842644b538dfa3eda5a7c65d0d9613ec2bc8412891f12942474b4b8b46179a5a4c09d03052d162e3845496870c8c5a0c405084d2cee191842a966f10142124b338652142a597c4a109152cae12d82da964f17d434e4b218dfa174258ec4ef09da00c2349c07d00f6150213bc2770d252c6613d82e6962b09ec2b84b1184ba2c360dc821e960301f403d8b0096131bfc3704b058d6a1bfc2e84b0189c6150a246c3f909192bf612d90b895f300640ed45f78bee145252cc05303c12836309868a93d7038406a80df1bd1258e19d895d872201ca45ac5a303c1226624a818290f701140504845833604240b5483b8a9a0e92400c19b027d1bce06d80410de51ffe01c80728f6f13d42cf47a5892e1e3e2d285e68f1701fc0c0477f8932179a3b5c4d302f50c0624d80a285ff0c0417f859e8ecb43cc19c476180f6093481142fb846a0bea3afc6890d6a121a398c94303e51bd637a81f68e5f0f140574729875e19f2390c06703420342388c1a3027d1c3612b856905051c2e2a285e68e13151c11f40a784aa0694053470188de101433a46f9898a0f4237bc2ed06711bd6837833e8de70e3404546ef892e1092372c51f015d1b8e33e91490c0a43cc039800706711b762d085e685eb0bd405746db852e412236cc2370bcd078e7c581e28dab426c03946cf80923e021cdc2ed06750bee1cd80a285f30bec17c859e8d9b064c33e46c7808e3e02362c679098d1aee12382090d751af6093849902fd1aee06c803f0d5d1ae62e382b4857700b40a042b38566164415d46af80ee4142356c0612209021e1d88086801b091c00645f380c617ca354c0e107a11a860298f92843b01ac10e436f842e0dba34cc3ad179d1a5e0018f6c8d2b014c0ed407380ba01ca0b1c07902c507ce03081f282d301e40b4433d80c60cf219dc0630675022603b808886f301f41bc433980c60ce219fc063067d07de03081f683f701840fd41f580c207d20fcc06103f10dde03e8376811701dc045408f80ee023a346c06720991a2638086f68d0f1c0436c46838e021ab2339c7010ce519fe38086cc8c7f1be431f467d8e1220022f8c7090be119ee38486948cdf19fc33746798d8e1b1232fc6c70d71196e36386a88caf1bbc37146558dde1b6a329c6ef0d9d15fe388857e8ca31c4436e46498e221b52323c67d0d41191633e86868c831af4320463b8dca18ea009c70b002517d638586828aff1bcc2bf40138bea004a2f8c5f10025190e03490c4838716fc0e1463980a63e5a052c07f0149028e03f80a2840301a4100437d810a0df21c0c085070108160348204840701a4101420780d2081a112c0830449087e041821e8443020c11044258b4a109209fc067027d05160338144828f019c0a340a180fe028204fc07f013d050e03381428283019c0a0450b8b46142a215c5a50855109e2d284268847169421144298b4a10a22edc5a10bb505b6040816c82d702040b54171810205c203ac36d00e918ce041907e8c63000c84c462d80062cda315c003166518a60018b2e8c4f000c595462580062c9a311c003163118860018b148c3f000c588461d80062c32304c003161114ee0018b008a57000c57e438380062c121a5c0672009088e2a6823a83cb0924071826a82cb01140339014826f413c32940b38a9a0e72057c06b069501d604685970b1601d47fa860880eb023403a891d011a095488b82dc80eb02340b28fe5044603bc03a8083026e41fa03ac22302ca02bc03a85df02fe20c2057c08d1fca02ba03ac08d00ea2d3c48e40758bbe05fc2ee8075179a2f945f38b431fc60e8c5f084d909860e244224075811a09542c5859702ca0ae40d082db00ea177c0bf80b3090a1cba059c0c303ca346a03ac08d16a6088c077858b0b2e059415c81a11fca095403e80d1075201d45f78c1117e22d14030824b090a3fe47f183c70706302460180b307120bc431283770cfa1a6203ac08d0446162c2cb8165057206847f280750bbe05fc414407584aa03bc06883a900fa12141b88c63190a2d84030824b01ae41f40198074844705942fc41e58aae09ec390417387ca0e720b2c29702e6023412a82df05b6069405c80c5017e43fc846807d03ca088c295907f003601d40018b0516123db45868af901f600fc06b808902ca1844255c7090c610796046825505be0b6c05c90ff211a02fc0f28281018a400c2ee83b9047d07960018b11162a092c0f24173811a095416f82db034a033487f908d0a222ea45d090c9178e0ecc0b9808d21fe095416f82db034a2e748a385df0a5605fc41d417380fa2eac5e5824b1fc6156c5df850d01ca3ff40fd408d811a05cc25585f882e705cc29d90e905ce02342558ff500062c0458490b10bba42cc8ab453b811a3fd42cb858b057a05cc17382c0895712ac30f80650bbe01d480a80b90c3912ae081878d1f9505ce255808d02e6000c590861f00d23e620b9c4ab00d202340b980ef0a7509c6016833082e712ac046800316562cec0018b09031601f412990e900d202041328fe304e214342ad8203019a00ac0b945f980062c72255c08d0956000c2fc8b208c3f) (ReplayFast.packedGroup 6 0x1eb43a147738c0a40ac19c4751941a022a037c06f20411d1e0f0854b0bcd1cfe29a873f0ee61d1c00a802103c23d3c1058f6c8e7f1d1c3dd83cd00d601943a5836b0a6e14d429883090ea21d343a783cf09c21cfc27d831f0da21d0c32d87b9823210623b9c747018e02dc0348065002a00846d18d771a3635e43b985370a6a0a146c181e11ade082439d477380ce01946a6801f002a3ee43b98cdb1daa049c3a181191a711dce7dc806900ca35dc0338d4d002a008429a81e11ade08246c182df1b220a640e887748e8f1dcc3a584611aca16fc3a347ab80d2019c3d3c15302b6395a3b9c7a70ee6175c68c47739f721dcc70685311bd23e3c69b47a78f7600540108f7b0b8214dc3d3853503c23e443dc47a7879a01ac032836b0a6a1f1c3ea83cf0f4e0c7c23387aa9f23074405b80c7050a019c0328f911ace054c7334f9180ce01941068d4102a235527bdcf910a623dea7c8c5350a6e02dc0638285002a00840f08f909ccb10d47324f9383a21e6a7c8c2c119ad3c3676e820f1e193e3e2df8ed49ef71e740f687629eef1dd40f687d29eeb08241058d829edb019c0328dfd9cd635bc0a78eb09acb1d2c6fe84611daa1d1a3dcc0150042078400f8f4f1bee35940938ed50f7211843a581d10f8d3d3e034806700ca35dc776ce75029e3afa3b9c01f002a1dcc76a81271bef01a403380651dda350c0ac8df69ddb01a40328153029a34ba6b2c06900ce01946b24ee7850e07442708b890b72403a3b9c5350f72005401081e100d2019c23087730e961f1c09a81d11cc91ee600a802103c201a403380650e8e1ee40e88d659aca054c7324ed580d6019c20284509c1b14c46fe8e0d08ce1eb63d681ed0ed938363b981ed0f9137f63a584670e8535e606480c50b7e12e23ddc7bb19d7032406284b68f7733ac6bc80671d2a1eec6a58dfb829e3b626bccceb0f7635e46a5806702b6398a6f4c4611b3b1dcc3e481ed0e9535e667587bb02a6352e035806700ca368c6a784351b391eee6758d4b1af2019c035844d1bd20afc3b7c7470ede07b429887ba9bd3019c675806b089a1e526bcc06700d201947958d7902a639da6b1c53503c1352e6758d189a6f1eec3b781ed0e8d346e06480c51a35346606480c500ce346469b81531a363a1a69bc0c9018a3d0c68dcbe70971346606480c500ca2f9c25c8d8c9a23362c0a88d469a0f340c6838d3300ce0194686c1491a8d341e0338d0300ca356a681cd03029e05546fd4d039c1a052c72d4cfd9a96052469b4cf9829e3b3267ac0651b1933be03380651a9e33bc6b14ceb8192031423b84b919d533be0a48d3a99d717641b18f4099d317b4362c6c50e31333e6678fa499cb053c0aa8dfc8ebb07443ae4cdf82321e0266dc747026a1cd266bc06900ca35cc785820f1db53356106820b1dcd334e00a802103c1333e35586be99970fdc5c18fad1f492e0e08c8b828d5b091c35645f38be607d2664c5990b3a072265cc19b088a050265ac127024232c624c842281630cec05881f499570f4436ac6d50d3d32a605e80bb0ab5329617b837c993f07041004169890a05a25d7c245175d326e182859e992f006c09041fb849607ea648c47309aa2eec7b04c8d82fe2264644c1031f953216182837c9903195c35b48538232214a396c1190e5931f670f8e25086a37d263dc067028200940684c7780d2080c01380d098e71bf436584fa98df10142e3859e98db11f433a4c6b8af60a52633c4e309f51b7e24a84d88aef15dc32984fd0ae615ec2e78fbd052915de3358703052a15dc2e7465f8942197c2bc85750dbe14f2631c91d04c6154a32fc4a10cbe313262dc1d1052a19ac33686530cb613f42bc841498af05fc0be804d0145314e2e3844a96bf138c5af853c989b12842434c4589d214f2620c54d013a08f2138c01904e130f617182670ac130e633f86ea986711dc5f34c2f88ea2f9a615c3e309b930967ae85ea8827196c2094c1f80fe009400b8081024e060260cc49b0745305623c84229823194c335470780fe020c13d8706981b179411e4c0380fe020460143eb8b860faa604c49108da2cda602c4e309f9300e24a817e8e4f1af43934bfd86e2121a5fcc4671f612fd61fb845d08292fc61b885428d7b01fc012801701021af40bd45198a32167a5f7c8b5047d1c1e2a3823c8c03005c01381e0853b16bc14e85d10c021c1a5f5c5e502fd2f9e2df85da8bf717ec19c4be584b206fc1014be384a62f7a0e3c1c5038e167a5f0c07b048a43025efc1b704052f7625c80b907e52f6e07983f297b301f41d9867c97af093c0cc907897ab037c0708eec97a301345e84bd397a63d3c2618ed297a712fc2628ed497a303ac11480a2979f16c42f5470f8e1e1bea5e6cf630b9d2eee0338bba97970e241c38dba96132c2429f4bc78bfa1c0a4d1c4e109d2268a5dfcdc302a636a25ddc06b089925761d6895d067d2ee62428376976b014c0934baf8112421c86d4163831e03ec0b14baba1c602225d4c08304b603425d0c25f04012e7602b850903c12e6e27885c50b3d04de122826b026e436a052c50b0a92152c0524b97833604240a3465f8cbe1c6435b86570a7a15cc2f44b4989362d225c7c25505b9029e05382e897172e0c25186a31eba17a2053c0a709b92da65b482cd05c92e2627084fc97070fdc22c841496fb))) (q (q (ReplayFast.packedGroup 6 0x459e4468c04a2cb13a48b1c5b903da1452640cc810a79458620b908318cd457e1608c3285ff0bfc057515da10614028adc44f08a20f1425b515982fa05fc8abc04d024d45560868142999f333c2634f57819a0fca341c6831ead0f061e0837e876f0edc1bf515386da0c241ce5151803600ac093514f894641b27d2c3ff093e3e92897c5a9225d45361e0837c82bf057c0be4bf982322fe28a3c3cf0abd3ebe1b88fae96132c242e751459f2a112a7f2c5b51fc90a6e14385af053544ee2da8fa0a273099c1705137817a12ca3c5c0810f1544d606780bd050542ee85d83a4a047101424c9022a2671014811465f86e2197a897c5cf0df63d7466d512d87ea108a895c4a519b5449637682d8a24710142388422a243128c22f8f98a23b0bdc1c05093880a424a341c6830d69446e2e887050cf212842635119859a410a556c4a11559445e0e88894a12711c484951158b8a13cc2cf511383a2226a887c4a509422aea884c5990b1e4422885c49109b144260ff8528a20f129455a51059ec61732370c6e10d0e1452881c05700a610a258ac54716292f365e68c66960b117c582441388261b42880c3f7156522360e8888c9f83126c7e04d37850e34da87fc30d169d0fa624983e88833106436850f1894617a2324c6490df543be27085ab1ec9438614385b90afd436e2e282b8993716ac2e743038606326a86ac45b08ca2ad2869c04f0141432e133823a9f6f3d8c7db44198cb6106282cc3b720b143261db837c8fc707443f150c595d211645604f9d861a3e721f4c3e909b142fe1fc8d1a9f1b0c0c0878f8d1a010e3e24b838f076e108c2038d00a17b170c29450bb9a020edc1d34aad89462ab233fc6e10cfe319a85bc497063e048421450b5805600b411280cf1a01420606580cd210142c60ce82daa15f2ed47e58180a15b0a1c14a440b881600c2855c5a9172704645c950a9882a429e0888b48a14b0b2c610509f805a00740935099860a340284bc5c30895346e27485ab1a35424e2df844aa11b105c841c65b0da14206112802f1a0141fe29688828c07180c836507d8b321634225507b8afa105283bc3c30aad41d6800906f8dd2157a836c5b10bd141ae271902ca0d307445c45067971215841048514a0cb16fc23b844aa0c703cc1424faf87f231342d48faea0c3129455b505f80ae078282ec4e30c2d416e00e81e09f5f3ebc2e743db87b641661e18570a0af07442bb5053971227d2828c021018e0892827c27904814136190850a865b0cb4823c1d90a1541162d48f64a0870b1c172504186ae14a429c501fa03e12fc2628c0ea07f09742ab501f9816130c6894f9781f6179a655c0e11955323624a8c8c8ec306443b046af81b21aba7c4c3c31a012fbe2f08bee9edb16c42894baf81b22eba5ebc06117ad2e2e2d98b8a97bb0eec5ee495d81c22572043c0e1010d003606f800c82d3064c0b44c6f8b4a31ba01ec03d0111123e1ff848e9af3093486d4c15892230521bbc3ab06ed32e601e8f9692c7126c4b14801821232e236dc10910010bee07682fa8007000c7c4417182e200b480f80cd1a02067404640fb8042031c112801f018a3f2c820806700ca14ec1c180fb00d6189401180c91a02189c1d88d7900d2187c1238f6d0c5a12ec216818f011a423c36d82dc9f1f11c47c7416d833e05b281ec3cf098d40ee03c807d165e1f022ffcbf50bfe3d6a818c47909b940be0db820097eb04645fa502d83a213f2814c5e50846163c2ed4b05960a3d5a811c46f0845405e03e807b0a821b8437f82d8a02b094c103421184222e24365864ca01b00ac00c81e0a01706dc10250098cfa002c19c50058ac6400e5e385d29ffb037c0084ff98b3a0ae22f9c2ed0679004600885f29fe70f247f8c1a5096d07ee0da81fa8253014c0944feb8922109253bcb8909fa138c53b4fe981de0a127f3c1b1049e07ca43dc0e910f53eee27980309f3316a47dd437785de0e1c1bb4f0d9e1a08347cc4a3d82123ffa402c7dd03a22012140c2810a8e0a1250fc4951bd1154e2a98a1708b628f22a9c45908be287a2a8c551019e154a7f2c5eb0e2a19cc343829b0af614525bcc4e116f22e227efc25304052c9e1c6804101b60eb41768b270dee1a2c83985f50d3e0c4423383d0964f0e3402080db08ba11841888b2707a12a6e22e846108c62a6a7edd073067131ce2d584e118e6173a68dcd1b0b9d0c0605b80150602027a7e7c49b030518fe30a863f03a93f1e24b84289f87161c2c084549f773eec2f446ad83621ab27ded00703e92f8686d865917c13eb62f3856d05053e661058eea9f2f035c045470b89261c2a7c8c59908513dee24b840508513db624e80c9018a01ac03380650046007c2ca858b0a7634047e5845508721a5c3d94f4f836207ca74dc5ad0ba13a065e382d89c1b092c841470f8e1e0b626f4c5470bcd1ab610486ac9af301946bc86229b3f031c05b82849b23007c00a85a5024d35e6064806900ca008c680807580ea189a6b2cd9f0716348a69bc5cd1a3715fc37d4d198b863b52683c1891d3533d6740814f1d89336e2d485e892c7153404e83a68d871b0c2e944c98cf21322008c011000a258a3eac4e109f51eb613d82e88e7f1cfc23b87ac8f77019c0328d068f5b1eb439f85d90192031425c801f002a049c0338d0319e91eb623e873e8e87) (ReplayFast.packedGroup 6 0x1ca037c1eb058a115c0378f9883d71c743c280c9018a12e43a581eb0f86019c67787b11c26053c70047b18296055473141eb83d61d2a3c2c2c50e96007c00a81270f0a11f43e147858e7e1e4238ec7bf00de1cfa162c78500de032406284b91a961d2c03384611bf63a5202dc05b058a172c38e42c58e960b1423582c5019203143d984b70f611ece230874a858b016c162871c8f63169c3df85c70b862eec3ec846f0f611c763a587a30e7e16fc2518794858b016c00f80150b963e6424e871d0f2a171c5dd846f058a1d4e09387ba8e3b016c7cc874b093e1e5a0f8c1f10a291106743833599f2363202dc441066a3e6402d444180b611ac3a54335888201ba0f5c4a30e7d01c61e6836a80df01bc3a5405b88821d2c02d873f00df128c25087b280b7110406480c500d2019c3df807100b639c425c87c880b701c43a9844100ce019400a802100b6351c6a7820b0ef639a40f681e10a5a1f6202dc7bf0e3a1d2c06480c500d6019402d8135025e04cc3bd85c50fb212e43e181e903d636340378f3a80e31d4c22087bf0e3a1d2c06480c500d6019402d801500423674038852f0a661f643eb81e103a20cd40f481eb09721f0c09781331dfe01bc6b843358192031403580691dba10e425c8ee080e3110403882c70e96032406380c500d2171425c87c30ab23cb2038c4410ea636743df871d0e96032406380c500d6019402d8e490ef617143ec84b90f8615640f481eb025e04cc7a68da700df0cd419b807100dd392614b82c69b3b0b1c6a7c74b0192031c062806900ce01942e284b90f8639dc6a7820d1d3239fc2b485588f87128c3df444188820324062846f0f85110606480c508821f0e25b8bba8883170c2e385bf0b4e11046ce87d90f631dec143874b0f6201ac034801f002a049c3e1811909422fe41fc8e391c92468c3514d9d8b4e115c3a585d10b7e171c88c87868fa311bc76a47c980d601a478a84391e391e6603480670b36163415c474b8f321d2a3dac47717751e663cc87b50a6e1f423e3c7c922d11ed63cc85330f6a1f1a3e4c1cb042e08ea3dac7b50f921f3e27085ab0c2d1ed629787998f32032406385568f331e643e787b50fa2367429a87c69b3b14c43e485b10f962f3c16690671b3a478e0e88b78a0cf01a403382bf05651f2e27087130e2a1c5c36586870bfa419a3dac7cf0f6a1f242d585cf0df63d7438185fd0caa1bf4800906d179e06643e551e18a963e4428547cb80b61f2c6bdc5ab188a13a429f855f224a0ecc28a81b523c11ed63e7806b00d2016c29687c71af642f43da87cb05b21bec7ae87030bfa1bf480086cb0b52138c2f58cdb180a449429f855f033212a40e691e181ce2f826bdc5a900d214b43e3806509be3d94892820f041235ea8efc5c50a51460e29391b096f316c45bc483b813a20ea599c493230505ce24b8172865b153419643a18a922cca01ec0d700790e7e1d085e5073d477613c827501a1476e3658500a3b311e426b4ed7870e3b5a8ebc241047e09d4112504f8122413a8eac0cb019a155a1d2c07f010a0e928e9c0e9014547460aa81491a89473e2048fcaa21f060c0bf810317692b4e1468fca9567443c5598ad2879712c41e551cd819a0dfc0464d0d88d62932681cd031ab63434699492f925e188a8e5c329074d43661dd84b884a3094411050b5a1b205fa857c19b0281406e065901aa103420485a90ae95f300ac57c408181f605fc0c180812026040c5b98055011a0bdc0184e11870213b417b850a9a73471c7088d39029e37fa8e4c27b0481471e8e28d4d02aa39828e2c149029635828e1c2c70f59470612d8224a02700bc0158fcb202603348dfcd01011946f615c82b5034205028ddc5950bcd46e66c58f31041a3c6a8c0c0b9230103e612680f899d733ac5dd517d84be080a880c2630ab52a4e8be9101152546de82c837e9aff17148d9859e99ab35fc6b48cd51db546d6086859e85b702ec05c82daa3670a2c8d951af8546167a6bfd1af1afd46ce1468030a36309841014ab389462aca8d7c20f041235ca8d6c4991eb200c408e84249833027460c51ab894612844784d7f9e1633546bf51a980aa049a5a2c13d1689041608281070b3d20ee24d883aa34f0b2c15a51a5820605fa8d1c50f0afd468624a85e6a33f0054011806500d60cc41b5519d8c2e23b2564caab08ba2b228c6c49523191c4622887110895466e1f1918a8a87085c1b68542a3330b2c15c5197892a135a8cac4e30a79464e1f186dea32304d4742518f88e615aa8c6c54f0bcd422624a9088a0df1b2c837518b892a13728c4c5b3087617a28c3d1270d39461624a918388fe30aa8c0c0bd097545fe8078b88a2fb0fe41ff8a8aa2f71264212463788be2a1207cc0f90c6d3eee2e1859f09e313c47dd41738a8a0c7c0b945538aa6288a49ec469127944b6184912c8d4b0c6c214443b8d4a10ea88cc4a10df63d7488c8fbe9f6f3edc27e494f8492039c7f74893929e16a4271861711251ad62378b368d4f1ad43538bf88d130a1c2da8688a2f315141d350cfa19e0f428bbc0e7026d19ee33d86109ec743fc37e467f8cfe45a25f0c24517c134de2d78d36984b17347b18c048dcf30943735175829210ea8b9c1d1112545c62388b369f4f3e9c141516f8bd2422c602516d8932448a8b5c4a109462ac28b4c4e30a7d)) (q (ReplayFast.packedGroup 6 0x1e49348dc11b5a03940d18dc500c2330c2ae83ad20f241cc06680cb067e14342ac8dc6a4ff0da468e527d9b5a053c924cd1d249205446d65269a4d20d9c68e527986ae36f2934c36324ed499e6d68c9f829e36a2292c0e31b59058693385251a3a49140b04525a4ce032c59f8b3d24ee371c6db82ab040e49a42928c9ea4cf371c93c80b900363e046d692671b51058606582010172058293dc151249149e6065821aa4ef370c93ac15b1b59492e1af924b067549ce1ac8dbca4e30d546e0526f8a42371a936c0e10f6549ae1e380ae828f06840a35269840200ac0a1437987560bbc1bc51b5821646d24a1c94300e5499e0a78d1ca4cb053c931c13f1b51498621684392499497e0c68daca4bb11246e24cc3875e330a92dc3571b81496603280ef01a1495e03d824d20f107e64a181f8a4ab36dc1558db0a4a7068c0a052518072491a927c2df1b6d49360a38da8a4970bb46dd524986d2370a923c0e100e549161558db6a4330d9c6e04ee9967e2cf42f34ee581ba36b2722c6db0cc336ac0c38dac8a3b07940c586608a33147428c4df3898a12fc75945278a4e398a6adcecb1ab6054c72d4d8582a605640ad8df2928324f44a04c8187fe320267accf51b092f2e5e58e449c973b94725838b1b813b961c683871b7d3b8e7748ee304923b92774c245049a3ba236ac0e10daa254a13ed21904f648f41b4827ca4832c8c9068b2884fb09f413d92410b4a3b849225183878e460a253c5a3094d460e8c18527005e02ba922c5a10596445c42d8cbaa483486413d923ca433168413d82cb243209f42d2827b17ee455c0aa9116a43349040708547243200e42d0827b0596486c0448615213601cc1058c470a5e48fa920c5a104f60b2c2b78cb6a43716841658b50a41b01442d185a52419486613d90a50b4209ec90d827d04f64862906c2f7241942962d090a492a70e1c4a952198b4a05545da911684fb168413d82cb04fa48640808bb12477053c5fb521984fa09ec2d0923aa22f16841658b7e84fb006413e827b24812ba62d185a1222e486422d8ae903a2240a88bc5a30b42169422c845f222d490e2d082c3163549067c0923ca47f2f945f1823ea47b16841658b1aa4770b2c5fb815516fd48e608c885487270e4c76a5237818202d403f8083050a08f291ac3f708b61052918c549246148ce23c856aa463125c19483a4a45f0c8c8994b3b892211e459d470980fe020c3844c8186e23204243522d8a9a3da2915c0350d5d48a6202846d08a12d9623e8b64a44f151c36e4f91892e0ca47c883a0a20b441463343a3874e0e8c184836d16bd411e636831f080e42ea5a5c54b16950cbe2a5832f208d489611f922381d6028290ec5a324392fbe1868c668eaf009c041801700fe2fbc3ab522181c2037c64e521f986215bc60e41f78362082c0fb5117954207444774951a22e254290ec23103b9223e2d185a5111e074449f485b88ae178c2d0814d02ae056442d846908d62fdc5cf8b0705960b1c15382e707722fa422992198b46169454a81d111c9216e0ac81570222216c2f192190305486e1658bf690b7046442d521989a62c1a244c49d225d057e0af8488a42f0a4c877500fa01e13ea7dec6910362091c7de5215848e329a909c1b12423091c0fa520f88ae407c60384c1098a342a906c395066132461a88cac895b12b4648485b8b42169442d520b8232216a904c5c505792c262748b08a40f0244120520584ce1f1a3bfc5a50efd2d3e5a78b20855b167c29481c104be0ab41005203892e0ca421151ff80ba47fa900c0df01c6039c6af51ff80be018c6a451fd831e061c69f51fb898606b264fc43d193d47e60db8a589f3f128466d45ed8b5a127c7cf443b8b6610ec2f6416b892a05aa6a7c4991a9d474e02291d2a3ef074444551f580aa108a5fec3ff17f947ce2d785cea3e30f248e851ef893210a28f6c5b11f413a8e0c3818d03163a8a8f5c0d500e547a60c580e52291479e12e8224a3cb125c21551d983a2244a8e8c2630aad19860d6863b0cc13446688815b029e3a126c1cd8302b6053c73e4d839b063512162d1d102b60b126c1c1511b0547466b781511a81468e0158120a28b3e2c52c513989221e3a88cc64707a1443624891d8a1af435c13550af849e19f283ac2f107620cea833c1a302891c7638e91d11a6104de0d981368c8b191430c4ffd902e1fb40f6887484b306fc12c82009f0f1ec4103810d019604fa796c109215d3b8602381269dbb0efc17e80ae9dab0bdc8a64e998a8e08ea73bc1010285398e13082069c2706840a24e018cba2fd25d2c0df174a01ca4a9c3ab07a525064a0846712a524f6235893c9bf741bc6024df99712352c36582cd0dd230f261cc55f187213ea6cecf5f1b3a44926d3cbcd232a0e1c2af4d9d859a44e26bdc497074d353e7ac8422895312a430d494f875e06644a74cf98caa1c5a167c199059e33e2206c40d08a1352e5e7908b1711351e2d484e905b23d7c89786fd0e06066480086550bfa144c0318d7a99f3039c1d78fee8f8f138c32986570f8e13f2677cfc905ce099c89247d9a0ea14f23ebcf8722891f261238ffc8f871b2c32e85010526105a3dfc17502d51ece02e910c8f630704102466581ce09b41e986470cc91e161da86f68e970ec417883388e3b05540a78df8858b053c73541eb81be) (q (ReplayFast.packedGroup 6 0x49940ad8c9f1b6e370c6d882a7088a36e46de818b049e4022008c005002203cc6e0868f075a0ebc92e8dbc8003004434781ad1a3a2cfc59e80011b6242142e180871b8610f40e0864300024952043c1ad1f11000634d86051b5a06b468e8001041636bc6db808702b6370a043c005002236b40798dc10d1e034c05e810902c22cfc59e8445087a111c22190251b7a3e2c6e283ad173a130c1e88dbb070a32149254001800a00446d680f31b821a3c21681ad1a3a056c6e18445088636f46e283ad031a00041278db7206e36e2008d269035a03d40024001800a034c0d68d1d00ba49a46e086e30002491a004c45f08ca2852002c009000a04346d440058d1e00240028dbd035a34740088da9032e371421f8bbe802300446dc80051b7a06b468e84450435004600480051b7a06540cc8daa801305a46e08011000a36f40358087032236c412381ad1a3a0834292810902c204fc6d982811b7600ec13087b30c0a01f400490391b7e07cc1df82971752092a140c00506a236f209fc011010e06446d88247035a3474292805d00f641e40d68d1d010e06446d8820d02d2370484d82611b7600146de834f027d098601d924682d3001493c4011835a34740088bbf000a36f40b48dc5075e49c20b4c0051b7a10fc93880051b7a0eac6df86591db900460028dbd021205840a0844924b63712002c2810666021c0c88db1048e06b468e820d0a4a05840b483ad1b8e00446d9808304ba03440338da9021a1c6c02e90790f661b8c8518005026a07ca008c1911b6206b468e8087041a091c1d68525002214346e3833302d209848808db884c306446d881b500f60eb40d68d1d010e091c106852500ba04240b0826120f21b8c851842d0c8207ca130c3ad035a347404381911b62091c106810902c206546d4826103e6192c81c860524e6001c0a0842d0ec909860ca8e44832306441308dc683230644140d2691b81064693781911b7a021c0b08203212a31da136c24504d906466e3852302c20f1c63b4087832236d4043806b02c2371c12b872701a1092e6dc829924c506466da9027010d061601d86d4810f49a41408dbd21fa05846e081911b7e06146d980832262317c6d880870e1a1462043c0671b5206b468e810d010e093c33041859b7a43f40d68d1d1b8206446df91430d22401c8d78d9f1b62092c0fd8185010e391614b8e451b51367e14081611dca371a0c8cdc10e1a06448d74641852e0a64926451982c2367c8984191850205840428c5f1b6236f487e8dc704ae03440338da9030a40fc6d94185875a06b468e818500ba36dc16f8db903220a6492b90a303f50a066de8281235e0ea487e81ad1a3a14646d88dad01ba371c1e483c30c8237146df907300fa2f5c330d24f1b7119060d68d1d24d20f0c3308dc08a3319042f2926f247d0a060678b3f167a3eb41d480cf035a347402e8ee9050208ac1198db31b5e01ec0d98db705be36b46dc80dd0316093428c90c0a35f02ac6e3470d8ad2371a320c70d1b8d075610581b10072491c0ea86410c1943f62868dc70ad215420fbc1f7128700e44a150eb8382080a025c04b1f0136ae92e8da8835b36b40d6927b1b5106b690c8dad021205840d681871f9636aa347c10924ed06b692281ad06c236ea0d6c3ad1b5a061408482ed0d1e43f46e284c303591a3e1768dad075a06146e184c5035b36b40848161028210b419c868f0c7606b21cdc3ad073505a66de8db1048e018c0c283a9021205846e383c3079236fc6e2807d05e2497c860867d20f2401c302907306724984217829702d2370a84acdc7079237140d78063030a0ea40df8db324be2f82842d0151b5a327e6db82ab193d086e0848bbf1ffe36da09fc2470212058484d90a304362efc14b813ea04b050409f843d088e46ba7c4d2751a393b96130852118ed2f660c68bd8896b03cc84a416982d249fa084c1091b5212d49244661a28636fa32cc51f1b8d12d6084926682d305a4039421b841a49cc0b4c00503e504360c48dac8213086c07b802d021236ac03c8ee50cc2371c12b82611b6a36c42928061021a12d46de926b1b8a3e246df81690766409228cc6591af112d600c8ee50176371c1308db104ae36d410d8f811a3a01842928661021236ac03c85190c0e43ac1d883ad1b7e370493984b5250514667728dc704c609746dc8db304c236c40da90851af104366e3810d02162cfc59e8518a48b0d6c6de466182121982772cdc71dca04340858b3f167a14642ad5027878e371a772d2451b623b941d48061021236ac03c821b01ee371c1e483c31b8a36fc0c990269dcb4a047728d1ca503061490c526b889249aa92dc3af076a496c6de5245a48a00ac100421b9b8e4a04121802b04354a066d8824b1b66090c0158224a06f058451e82a71ffe36ac0a280f7085a11146de92811b7e1d2c345903702d14a067ff802d1f12371a93bc1610281330e0c68cc2832336e40ca8da9032236ac08481611f9549ce10681eaa49706141e68dbf1c960eac1e8509584ae42520c2c0e51b5905860b08dbd030a0d6c68e4185a4ee49cc0b0d2691b8205846d88061030a033406583ad24fa36a40d0819b034636e46d58dc51b5a093c03c80e520f241cc661855d250210bc6e18dc7249614342ac5283807636ea940c1611b6249f46d481a11b72093c0c2819b1b56) (ReplayFast.packedGroup 6 0x7c29c87690eea3f2c8ac477b80d2019438c80671b060b1469c82091bed1dd606480c508f234643b6c4bb232d1da62a680b7002a028482882388e8f03ec00a8021116a1d1a3a9c72301f61d543b4876d0bce152c3a9476d892a335a3b4c0c7016e01a4032801500420a0c0ed8cd48eab01a403385890b020ae23a9c7990192031c03580690aae477c29c47238ea61dec3918ceb0eea03ec03380650eaa0b1c3dd824b1b22115c23c922d0ba61db47b1876899d7125407d85a30bce152c3aa4cd780ca019c00f80150242340a669c06900ca3854696820d1c2d326e7158d310416385a3a9ce490f5211e400f80150ea51ea6033806504951c2e07d80b7002a226450f870b01451e8e3a187a90f461db23d5c0691bee38da3d1c06900ce04d473a806900ce019409a87ab1a851e866ac8e5902a63b0a3cfc20b1cdd1e7681c860524e51e562a5877e8ec716ac37646e1813a1b8239dc533233d16f621091a8856716f42ed40ab88ee11fc03740058156001406380b700d2019400a802105661e8c29a873b050a078466a42b38f2a1e74002806900ce1cec64d87030df619547ae879f0ec60acc1668bce8f3f45943cf47978b5e1bb23cac0ab018e02dc00a80210a5a1cec14281e1000a1cae034806519a902ae055852f0f3902ae00280ab0e563bdc2998f930e751cae00a8021207d02ae033800500d21cac16682b301561d8a395cf5f210902ae00280b70e7607b429980ab19a6335a002c72b0f2e425400287948f2f33ac037472b8e561e843cb82ca8f37083c6bb47978aba0324063806b00ce14c423f879d0ab243ac2d887951e963a5c21c879a8e571e8422b90eb0f2a1e5c395479b8a6a1e6c3e5873aa1d72eec24e912f0f4614c429a873b0f3a36ac3cd47978f4243ac3cb84630f451e5e24a84570a6213543ce83cd23da12943cb50eb885a430606480c509751e863d0853705954256216806ea10b14dc3d1506f892248ca29ec499085513b629e855e820b1694082841d1b850c762768fd1063a142a434c869094a217a6e7c07700fa373a81fc53303c12f662618bd8a06f11e4248842aa06b3d642144f35886a10c479a4c398b5a30e2808c0491f0202ec8088bdea04f116c23288f29ca70eb41d58f489aa30f2425d470d8cba1c32584c5ab1611341e02781e0831f341c0c3818f1cad341e6838e529a7b47f46a881891a793afe0a98ebe9d3701cc74d8037000140961e1837ca0373a9c506ca0d0de51b3603c86cc97b30eac0728bd9223d14f61c3853ca0130684172901a9ff301ec122907888330c3420c872885530ba415482e69fe702742a690ba994b0f0c6524fdd881204827dad2030b320e827d6c367074d3e761e785629f1311947d84f7f88de0492798cef31e62082478d4c0982223022694c1511a513df603f82389b830efc12f8dc09ed310140954ee9850a08e215bc59b056d34362348d0c849b093c1268f089a4b16c46924ee58b6643c275ac47923350de61c383789b5312446d447bf89261efa753c3ad0ded1a9624b86a4925f40d44974b65892e2d92752c27b1d313a6e01a91ea8f0b10bc3c24b4388de2d0a722c5472391371e6c88f96829b05348e24dc5851644521edc54507b530360ee81e1037230326e1c0531f6904fe118813e86ef0ecc1c384c306ee461c3544dc18b1e3fe223dc49108f613526dfc11f023a13c26dec321073936ee1b3836112c536e612f8206969f0c342328b4e9b6f099c1e6856299d3128c6744db58a8e1dfa6d9c4f70a7136c60dc91e69b5f151c13d8bbf239103d604880f483ff1764764416d82da11420e4c1ff039136b61b48d029b5716c43e5c7cb20d936a623d8424814f125405382e48ddb1bb42e74d9f89c2317c2af41338692170c202844a825f04cc09790209b2b13848b14d9388c646426b5c30d1f3a420c27d4a59837a140c52c4d5b8b861142692c4e90a2934761f68480993f13848368cf91ed9325e8378c668dcf1b9c2af4c85892e108a63bc45102021c4215bc2b70572097c8754c6b9d6e39c40a78d7298bf1bac3439162988b19bc14a43d3875a0f4a322c041062219140454c3988be309260cc45f1d352efe0ee81e10a8e43e22f7cfdd0bdd2ee623c812697530f248804b9d829e05446924b8b834a2e2c7f983c90976463c8e84b8b892a3fca5b0c6d509ea3ea464b4b3f9b2a0e246c94b3d806a00fc0208d6a95770dec864836a955f0ecc5dc4773a48e0eb43b94a9b82fe01340be4a83861a4582205c1070815285602680a08f7f16042c58f7c8e331c643df8d5904163ad23dfc20f0412355a38ccea71aaa083475244c98b6643c48c48b8b0e32052426447658d9619a463584fc8e530c3427d471b86563f1a386c57508291b862a682408dab00b400e81208d1f046442c466195361904234846b1505190654d8641157519661f18f7e8c832a6c2338a8a8a4b2abc2518acc8a3345ac568443f833e3f2a1dfc58f0b3a0ada14ccc4509d21b82140c4e11871092e6888d5a84370c7c8f241f38a96142a0d6c30906da20ea0c8c58116c105be0d284b881db03b404f41698a9a30620b0c59b0b1a0ad209fc0eb009e028c7b48fd6821b0e5488e410982061efa043c48502dd004607287288003000493e8da8800b11dc1654001800a034c0d68d1d00ba04240b0868f085a36b4000902b0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39437c4d1981ca392220ec41d1a3102062ef80809b9f01e46e746a5880e1a92737c5dd0c670904319823e808b177c0228047030504be02f812e8dc7018c3714e55892e411a008c18d002107de10581f68a3b038c28e46f9875a1be2724c18d23f538ae10687c8820b39dc08245438552150c41d49cb88d2118c4e54e2188c6209a70bc01d0136015485d4e0380aa0cc26fbc2d902d61c0a2e1c5c306921014237871080b3026402c4dd388ae13743304dc78692170c2028c7716811dbe3b780309b8712548d288988ea711e43a94dbf88f2364c0a18e7708123faa6dece1305c904ce23781329b6f118c2348a889acb12446b24daf872241d21dec3bd0aad36462378b40974b091c5d240239d9a3b246e98ec51d8e008c72d4aad824200c418b87368fa72ab43e94d89889e0d3c22a4637a1aa18da6a7c5ab1a9d149629284a120c135fe4cd8465130935e624c8d658b860d24237840518ee1ad26b1c1a5034211326aec46313b5353e2d685af131d2d6e5ad823a9a6315343d2472b8b4a1caa690c10124a52b4e56982bc974f2f945d3404f809e014c0c14a9988d211ac54c4d1f89ba0fbc36345d18ba21bf432e866920f60a5268cc107235133ae1e788da99bf032c66bc0b905052cae86f8b2b04752e9e5d3820299a7094c079828287e702ec06783f28f6b409c3da4c2f97b60ba25ddc7cb0119296e232845b14b52e9e129823a942f272c22f89ce80130024511845b142d2d6e869823c96a7171c2028424967f362c72081551d952cde51284631f312c86231846915092c7618b85ec9537138c64041df805e00740ef492f97ca2f7c11d47d3a20e2b2a3e8c0b9226d10962d2859f0bbe10923e5c075125d1eee2d284870e4518de31b8a948f6b238422f88e48f57134c11f47a99d06053c6c447a38476341c11e4791827604823c7d1f508491e1e2d4911a8f030c5c018477b899e13723bccb9311f91dbe08e87368edb0b540684769822247ba3aec4910eb911b62368f688ebb11b426b4755a0ce3a121f4c49505d20b943d68b8f034a067436f83e902fe2a6c5ad4753858e029a3a7c09d093605fa053cc03014e465a098c1310e1d1946364865122d11cae202872a858b0b143a78eb102a639523a7c2c51aa91d367678ed71da5005600a8d65070e0e346904747858e0ba23a1cdb712c51cfe11d823f050b03ac142473b9f16417a082c6db02f9001600281048e6f001481a4735800a370a396c0051b7d029e00280a68817001420544f1800a13c2395c0051f751c96002904a896b001425a4723800a35fa38fc00516391c2e0028d4e8d1300148ee45ed800a46b22bac005236509de002827681a3001406844cf800a3d82018c0050061121e0028f5888f713842db917e88eb0a9c70944138af21ca218dc54d0db90c461868b4f0ae615d420984fa860343fc59040ab88d202aa154c54d013a08fa0b5c5fd240a1582064c37116bd02ae87f8b5280df0a9412c406b86363212033c03f00cb06cc04490871af1008e21c901a804304040a0401fa36a050200acb3f1a3d00160378005004601ac03380ab185e11d42df82bf1776114424e83f5002a14c439a874f0a6a1d3483684e10d121c5200ac16b019202ac00a80050046007c7c7812700de30bc15f84750042019c03285310a6a1d0c3e9811903a234b46fa81531c4905ae06480ab004601bc23a8bbb093a001461782bf0a1a07b429b85350b621de43e58f76819302ac00a8023003e3e3c093806f08ea019c03287ab1bee471a062c4351ab902ae055806f002a007c06281212182465a062c06f02d61244055842b00460324062835d097611ea0b5c0ab0552001401182bf003e0054093816b1bee0c0422e85310f450c063b7802282d7005400f8127015605aa154c7a9015702ac011406f80461cfc24e87b500dd008601180150042358a14ec2ed062105ae03380651a71008e0118736826312748cb405b870e121a011c02300b601bc3e887810f2242ac3c3412388be17b207dcf051b46082c79540c784122c3a05bc13103320a72043c1ed1fc901a62a48dbc8047001407d806900ca0aa4011827b0a8e021c3a38dc7174e179a043c0050a6602dc00a8495092602846d74023855214cc00f80c705520fb424984910e7611cc2678495060203140b5801500460cc401081df003e048c064837d00d6019c396875d1bea387c70e8e231c42380c0008e27071a021a063c2a901f6005401080c7058e076c39585330ada1d7461085e6818f031c3858015003e048401081db01f614cc2b6875d0e3e1cb45b885e68e3f03ec3c7470b802a007c06381210042076c1f680c9018a14cc3ae8cd30e5a11e459b84bb2215031e1f680050192031c0348067003e005483781270e1617842c485810eaa0af416f914b0ae10aa639187250ea60aa40888021002a076c06380b705061dec23c8cde8553008400a81db018e02dc1418005003e1c7c154876d024e1da23b6c0c9018a01ac033847924521db23b4c06900ca1c6405b80151132334c3dd80a30eba15247cb4725892a1c923a9c723000a1d4c07d806900ce01943a387690bce16242c08d91057a0b7c5d3c7190f7701a403380650e3a1e645d3820d15fd1e660a7814915f51da6062801f002a1da411a8725113205fc09391cf08f204ac3bac35d09b91da62a58747018a) (ReplayFast.packedGroup 6 0x1fc23eec071064614cc3fb87dd1006179429680b70b9630e43fe880a9873108c1fa8d37124613a4404480b920630e2401c52d0b460c8c28585990b2616343d8853300e2172c3ee8c5f0ffb099c2d785cd0e0617f4401880b0ac60f3c3fe4c5f98720b1c7984c3986d20b1c66a407180e20c8c2998c150b3207cc40542ff834a12ea038c49100e248bc71040718b960b1c2ae84910b460c8c59d8479245e30547e6858f0b321674204852d03e604846a7801b008e173410287030bfa30e413391350ac60bfc0384c39a3721f8239fc831161220ba0fecbe503fa1cfa612c5c70b3e1144153808c97fb290c50a80bb0449261e29f89871546458c4754bcda32e2f2e1b186de95eb38bc69a820b1c352b6e05c8f5694eb2b0456d8af517fa29d205ac08300fe02d40608ee8974b009c01484f49743134c1dc823c969f3c346ba82091b0119463288c048f6f3e2c3db4b3784b239d2529c9f50c9227da13bc54704ed232e54b83cf14a523261b887d89183232c46088c90622230a428c8b1116e2d3c457484f966e213c1ff8850971f11ac6ae4649a3e619248b24b01916e451c457440388061a0242fc46b10bd29b65808a6c967f43145504b3787f20fdc42e4ac78d4619c414f485f88c6217a4d5cac7132616dc4d54ac78b7216ec563494588d6118c4a24903a02a081c12f82e68f6b1ed448188f908b223ba580c45914c12b2624d8ff294ff42c40bf445588aa29fa55ccce519f9102e018840b0202113a38ec71d1c1635640a58e5881db42ec02680ed013e0e7405e909895570d842114a958b5a16ac55e4a7989c21452535c55f079a1c220f8c1f10739285e50b845b08ca276a52ac54507ca293618f8d7a94970c348468728948f36dc56444fd89c2144c5bb84fc860f16741834559817602f42ac4a43a44a08ea520c4bb09b528fe2808b89061a29e251cca6b08ca295251bc4b1146d1b9e2d886e6907b12c441e4a3795663d0a41ec5191e8511561868aaa8707113c1ac84548313069441e84b6830f061c0c483831fea14ea517cf950e2200b43eb4a2b9bfa082c7764a299c962f2c7214a279a5a08246974a0f9b962e746ee4971a142187a4b7c2550505226e44d889522422242321c64317420b9a3cdc79b1eea35bc1068eee8f373c3c3cd8ede92d712141bb49678776135a4accac1094a2b6a28cd16b0a310c1e2cd8306919f228409a88e08a332ae42528518907b033c848483985d20b945c7825519ad20de62f91468fc7124423f84050d6a16fc891835118ed1f0e27084188e7319242e747098d9640046339153232913c65cd84f10e4518be1c3838d1bdd150e2bc84168827104c3e144fb88b60c02276c08300fe08fa236c4e3179a392460242778e1209dc90380d08803293422f8a4a83e33b741b541a989c613ec896857e816f06a405b8469143a07c405b846b035228ec6b2849108da291c917830918e629020f8c0b708c628a40d4c1a9016e11a44b480b708d6118c0d481f112d625bc248922e83e302dc2358463035225ac4b7897108da1c041848967019225b20d5c309022214f20d4c1ab016e11a441b81f1016e118c0d581a9092248bc41c41f1816e11ac41e81ab816e11a44d880b708c616bc24c81a90b9e1c0c32a922f035623120d4c2870b5e07c40d489b883e302dc23589b6835748bc2969165144d06a62e786fd09c62f348948309035102de4de8959016e16bc2e687030caa22b48b2852d137502de0d584ed035602dc2d785cd0e0619540f888cb22ca28fa0d5c5af0b9a1bf43658c050fc602dc2d785cd0e0619540d588cb22ca28fc27681f18b960b246b28dbf144906ae05b85af0b9a1bf43658c67061230140e584e3200206ac2a181d10b5e173437e86cb18ce0c2427181f11a6e06a61fa8c14816f02dc39c415d949e0f3c54a40b7816e05742d785cd0dfa1b2c0d59001035213b4612840089db28bc50c41a9816e13b42d785cd0dfa1b2c83581a882bb16bc2e686fd0d9613b446781ab0b961c0c2fe85391af205743179147141d18be2d785cd0dfa40046128a2b144a0d8c3174a0fa0d6283a515c31f12c5233e8358a3682bb28ac0ae8a4289db16bc2e686fd0d9606ac38185fd2002233c46584e318ce309427688c0919b40547318570907f047c08e871e816f14cc05b476b841a2e92317c5cb0592364c59f8b971cee1daa05bc0b70c5e20fa39cc5af0b9a1bf436585ff107d18be2d780b70b9a1bf436585ff8fc6301205bc5af0b9a1bf436581ab016e26e42d785cd0dfa1b2c0d5900109c6301463381cb0612150c200cc670612138c2d790230c2e07c64618301118106ae8b38932816f16bc05b89b90a8e173437e865d0d96301463383090356074414988c3246a23120d5d1390b2a30520d4c5ff144902de29780b7119a289c51f8a3902bb074461c40b78b5e1734382867909d20a1c0d581a92186133405b815d094628920aec5af0b9a1c1431781f1242e03840ae41ab9192185c51b41a98b5e06ac0d481f1144a128c59b41f18dfa1b2c6028c670086400458087030caa07c427486fb03a243840e78739118a100c200833720411d0e3a186e0929f253c2af4a2f8b5e173437e865d02323ec45174c25984a138c8828e4983960c242a145ff8bfe286259fcd931cee2cfa19bc4e9066e144a0f8c4e903e10c4623283108df3)) (q (ReplayFast.packedGroup 6 0x23743a0873d0bd644944a7912e8e1f0b6438185fd0dfa40042d486ed03e6369c3f946ed8b521fd482e888486331b2c18c4413905a1bb44114311864e104c387871f062222ba38fc5a9138611a408c85d103a222ba387c413064e391443d827b0a8e1bb489c8311236e22ec31383710fd51bb605588248827002441643e195fa2faa188c54704f63a94722913921d221ec4b8862284ef2bbc53d8311154d096e752827b08260b9c166825b05aa1c3c13b849d07c21b7a2c6c27b0f8d13ae8a389f289bf21cc8a3887c8827172c8e14327864e0efe44582d90dfa1b2c0e88c05124907ce36581d10eca140408881f2864f00244904319861a104a171c49d17950ade186850083fb43bc602895683e70c2481b4161858e0b8a051c20704be0b8a038c26305cd0026296873f0ece002419186bd0fe1002639f87670a96028c26f80710b46172c2998161001207cc05a81fd0b361634277866105960adc15a813b23821c7c04b823e80131d9c29984df00e20c9c18c80b50aea058422b80a30b9613ac00440a38e7e125426f80710b961bb41918479167648bc60a811f023a0b2c2cc81f30eea0efc6e082db014629fa3bad25309ad1bb6299873f092a137c03885cb02c2115c3b38c1f1396152c2d1877503e613bc16586ec8eeb0c64193857509d7171c2a5835103fa0b2c15a8d631655058629984df00e2168c2e587670a961dd40f9859b0b1a13bc0fe82cb056e1bb40b091bd027213aa3bac76709be172c29980710a9613dc1af836106ba0b2c7798d8b1e7e075478d81fd83fa2e9a3b8c96709b91d9e26f89168ea701345fe473f89be208215bc2cb056d1bb65d385c7056e05840d084eba382437c11d44df8e7e13ac19184df0a961fc4013807f23ad137e27583230e7e408c29980710dda0b4c16a8753171e137a3a9c499180611e43bd46ed89d60c8c39f90230a660b9c89a8cdf0dda2e3c275853305ce44d439f832319be137c376d02309762f3230dc599107e47ba275cfc90e7e186c2a5875305ce09ec13386ed05ce186c2a5873f0ea609ec2e987030bfa099c2b085d30df63d7427547538b460b448d0461b80e2186c16a82d30e7e14cc3b38753142e137a3a9c07105aa0b4c166873f1806133c3a986de8ecf1d9c3b1cc03099e422230dc2e70c3614cc13385cb0ec6449452347638b52173438185fd0dfa19743b1856117ea252a30dc2e704ce1cfc03885330c36137c376c5a90dda2a6230dccdf0b8e42241f78cd30c363fd45694767927a137a3b1c56113a90ade2cc8593056d1d4e24e870e8e7f1fe439f827b19de20ca39fc7f90a9608ec29682170e7d1a4e24c811f0305192604682df0bf1186e24a8c5689bf400c32441c98516072225cc4b921b20f242b842d19c22023214dc35f0ee901c603885cb05360b4405b85330ea625944ad896108cb3a048a342d1853614cc26f854b08ca1d8c168852d05b216a46bf87030c0617f4376855f04ce12fc11d899d042e2c22168c29b08ca14cc26f87630a96174c37e87030df640042fe8f5d0f2a449466d8fd504ce09240cc86930abe08ec16880e7075e085c88885410c361d9c1b887708f2b25f48a3899c8ec726244d6897f133e3ebc4cb44df8a6602dc14d8cef12290a6e14d84650a66137a275c9ef1f3e27e226fc8bd0b5e173c38185fd1601119603884950b461d8c2a585e70b2607cc1af84ea853701c423284df053612649178b8e8537137c03884650a6616bc2e686fb0ce21f742a58e1105361e523f8c49903e620fc8f047dd8b5e173438185fd0c93249c48c9147123d137e03880b71006119626f80710ec6152c2d18e110b5e11942e786fb0ce20a6c8d0852d0b5e173c38185fd0dfa4004376855f04ce232c11d8649042e29447b38a8e89bf11a426f446589be1d8c2a580710a66168c23281f30b26468454c44658a66137c22b8071050e16bc2758a390a5a11945538a91154a0dc43f8446588ca2bbc56890bf15d913ae1ae918a89bf1d8c43781f309d6137c41c85af0b9a1c0c32a86fd2002152c3ee8987042e432c37647dd8b5e173437e82870ec621bc0f984df225213ac2d1854b1c2201c437d8671053620e48d083f9159a1f74533864914c91f762d787dc959b2b3c3248acc90df20e42d7853306c214b42a8835f0dda36941078f0690731d8c29985af0b9a1bf4143886f061207cc26f84eb225216bc2e687030caa2b7c1fc883895bf2b848b28ade90df16bc2e686fd0cba1c0c32a883921ba2b848b2852d15bd20e62d785cd0e06195455391650a5a2a9214dc593011a07cc1668361053617e485090c70c451d8e3b1880b8a66249a401c5cb0ea51ff616388388fbb17345e3914680e314cc3b1881f00e21d8c3ee88588fe307b414c47dd8ec62214143886f07f2346c83f4763816e172c1638d9c80e301c43b187dd08d6205a3eec7dd06461d8c22b8fcd0a5a01c405b85a30b961fc42a581f30b32163427784270f620b1c42f8c7706b6335413c8a1523ad1fc6404864912451f763b1807108d61fb23b1c3230a5a14cc03885a30b961f740f985990b2616343d887f118be099c3fe881f0ec6206a3fec5d30e0617f43fe8803106619247ce88489007212c7ce88848ffb21d432488768fe314cc29680710fda1f742a587f104ce174c38185fd0fea158c3b18cea8fe308ec10b87f31612) (ReplayFast.packedGroup 6 0x32d20c0c54309360274194854b0b46179c2ca858b0b26165c73790130fba00ac8d481808a870214190883a89ff13fc32d85428dff1b4c1438c448d7f1fbc47f88f50dfe1afc7ae8ee48dff23fc47a89071dca242447a88ff0e2a1bfc60c4907920e23fc47a84a3138e2364230903c938f23fc47a809d0a9a395477288e70e260fdc22c865d21511f762d1850b0bba167a027d00d009e1c7c3ee81e08e3f1c7c0ee49ad90a60e3c905479f8f3e1e6a362c4a30d8a3b9233dc2ef07162abc33d808a933b006c8d141db809e076a4cbc11f090d255688989548ebf0ffc252875e930f072c004497d94da295a4b8cd9b0862352230ccf25086239ca30ac24704123d3a1e9c6190c8e1854342907305da0e6c1e983130a1a15746d94967830605fc0818ee0911b2234499495b888a050a4abc05700a218ca4a7d1bb0851252e0d08020928b361c6c684851aa5200e401906c8993116425183f70991249e2a4904c844f089c0ee46a9871a3de41cd43ab87560e1c3544925941a0e6a48cc143028a006405c8f80922b3ce479a8e7f085e39ea3cfc79f122a24641048b4f086a350a48ccd6d086a350248acf0d041e0834732414d9a72361448a814d02ae34fa48acd851a5234aa476cf051e72082479548e588ba1184472479f91da10d4733879f1a89243e21c8da284b3096480a823886070c0c1be48ed969e3baa46ece0f1abe052c72f4059823e0162465c28d1f5522161b48aaa843b0874294437387920dca43ecf15076a3c7243bcf8120223f6415a486f90ba0cbc60a486d88fa3ee2432c54b0c6516be25085ae90bb152c27781d70a150cbe2cc832f090d21462508fb31f611fc624e8fa086530ca43f8484b879e212a256c5ef121d034625680d09097128c263c4c716d641b23eed01322b11f260db87c88fb317143ee46c18d8240f20d6cc97035a1f6241fc49d089920e68418bf48c531824314861d0cd218b2411c01f1f520502352c6d50d49207618183808ae711bc2b98809823e0c948f7432b80d617b4195811f0855200e84587d48feb071c52147eb9be63c0a02cc32b00b1100652d84008fbb436c08091bc812f025c34947c9a3622f8c2b847c7819603342ad44bb8dae1c4c25d479581063df22b9cb1d0e15119633a8fdd04350e3e0b580b684ef0f9c7e041fd86b214a20d5d01d05c905ae0d581fd063e05ac0fe81ab04ee258c41d83e9071d09de0b585cb0ae609dc23245738ae607f438081aa8ae715cc16685a9128a3f4a29fc31f073d07f60b581ab03fa2d2404e849b02fe040c2a6909f235242ea0b4d1d5096a41dc0b443e986be0d8c4b141fd924a14fc1f4893d0a5e16a42e686fd0d9647dc0fe476781e23f023a9c10122b119a626189508ae7172c82143e982d606ac24d83e9013a05fc8c9819f19190fa61f484658b961ff21f4c16b0b9609de16383e8835700240e5816b08ca115c13b90450ae6173c37e87650356476a13bc4650cd21d4c13b8d0c88cb00240e586690ece174c37e86cb180a271c4fb8465140d1dd6017905a8ecf13dc004816b092a013c0f081cb0686174c37e8765022222640be823720261dfc3a9c5cb02d6002427b8343092a0b1c887823105d11cf62358469139d1c7e36c910e8ddb43dc51e817c8cd3172c8e184f706870774004416b82d602da183c343060d0c661f18493206105ae41882d90cd21c0c18c854d02d61bb42c6c54d0b1914fe16c86fd0d96301427187030bfa4004493912520d614fc0e791770abd19a616c86fd0d9613dc4028c05101116be251885c899b11ac2664319863220442d784f303963d94271884a863316a427981cb05b23d9437e857909c61b2c33486b3103a140485683190612044442b8d91206e21b4432887702460e1c626470f8ea618ca355c4a5190113ce004882089bf0c3420b44bba0da10bc7b643b788f212440d284dd05360f7489984ba866f16dc19b4311841a0c420e4c4f3039101ae203806a85ff177c25884dd07c60edc04683dd05fd0c9e0728cc286230eb43e442998b6633a212dc5b1053104fe90e813e83e705fc5b981828013002416c86fd0d960c4412d81f309be13ac19384650e3d0c9e27582d90dfa1b2c45e83270e7a1d9a275c2d90dfa1b2c45b906b13ed137e50089c505b21c0c2fe84ea864f0b6438286790df61aac37e86cb0b5222f40e886170a021d942bc8309022214f481189ef08ae278c28c917516ad09de16c87030bfa1bf436585a906321c3c19382d90dfa1b2c18c870f0e0617f48a38276864f138c8a3919c83e7096c16c86fd0012137c19381f319de22f226fc25b05b21bf436584df0eea0c6438f47758eea33bc476477583a230144e944df84b60024193ccef1401096e18883270a8e09ec12d8db5236e3f24046425b89be0c44193825b05b21bf436585a90e7a1d9c428473d85b21bf42d4831910a241744e9470f952e41ac47244df864e0c4412d82d90df63d7400489f31f3e27a2209cb311942083c61a431188260c4416c86fd0d96137c376873d05b21c0c2fe870f05b21bf4365906b10ee11ac1e7878710d9137e209831105b21c0c2fe800909be211a387d1470fd9104e004882d0fc20744877852f105d0c4616c86fd0d9600241888413105a1c3c38fc71f0ecf074439fcc05138d1cf638f81d1180a212a38fc2d90df63d7438185fd0b52))) (q (q (ReplayFast.packedGroup 6 0x38b2007c06d02aa056c6358e2d1e3604040478f1d0022003c222895b02823cb43ec80cd1d3e0bd476e8f131e2e0d5424283771e31003e008806d02b63c6c0478f1d02aa38b4635810101ba3c540338e9f003e003c092840f08423c4c01d82ed02421b540268de30cf619141c68f17070a432478c400f834203340658e9f1e3a063408080dd0b7a3c4c01d807702860ad42d385c1001e427c8ab84811bc62fac32c867b06fa3c5a007ce9f10fa3c7420f817f081e068478880cb1e2a063406e805d00da003c21b80bf01d20bb401d81a11e2201e40c680dd00ba01b40dc8095067603f4303807319aa08a480440fd83723b6c0d782ed00f217d4009831501fa13e42fb40958d1641cc2fa9079053a09241c28bd11e15003e2078f1505da00ec788818d01ba017403686f7001e1a2c87980e90bea183c0dc831500e6074476d40779e223a7c43e805d188e3124216843d088e003c0e38224803f019c036815b1e36023c0aa8e2d18d604040a0801f1bc611bc8ab401f9d3e21f478a8f1d031a037401a8101028210b403c805d000e16f478986f70cf61a2c839801f1e2d019e036815b1e36023c43e8f1d031a05547168c6b01ba066c0848de31e5a10b478a8101006a019c78b85bd1e261d2c1c5875080cf01dc796842d0336040402e80070b7a3c4c37b868b20e6007e30990790de6090c3928f18802301b40ad8f1b011e3c740aa8e2d18d6040406e859d0b22166c00f8de3006a0714157828b1e2216f478980671e2a21f40088ff51d3d004678e818d01ba3c4478e805d0022025405fc24d0219019e0808c47189211140a08f2d017e3a7c33d8f1705fa3b7439a81fd1db6479c0338f08838b007c6f1806d02b63c6c04781551c5a31ac08080dd1cee256c2168f1510fa004600880350dee1a2c3098088803f01b40ad8f1b011e3c740c681551c5a31ac08080dd00ba007c0d0819b1d3e075c73b895b10fa3c5421680791e22032c026807f001e071401882eb067241cc83c82491e1608a410f400f9e2a3c243b09257001e3f6a0ebc19b1d3e01e40d08f110196013403f8f1d031a0a2c2ba813d05d603a4126810d13b2121478b82fd1e2a21f42fd410d894a01e41ba8635095103a6788821f045208b478582e119aa1474463849f1189007e026807f0b3616440478c6b188e31240eb801f055e0a2c086842d088a3c441758f1510fa0ce483992571e1202568f38f1e8117438c379400b871a433c37940079d6e001c6b9823f02b63c6a003c00706b63c52003c0e91bc608fc78d800b03b23c640458f130432076478c83ad1d6e03a46f1823f1e3602e437c869f0d3a41cc3098cb91c5a02540038339085a10d4111409581d202546f1408b9d6e03a46f181d91e32034c1c680410df21a74309808a847f0da4047800a84330e141c48ed51e2d0256069808a811f3adc10c8d728017002c0ec8f191e3a130c75b400b9e3a08fc78a800b1bc63c7c0ec8f19075e0c4c34f869d20e6449c309808f1e2e0bc41c4874b155e10e474f8ff51ce1023e0ec8f1901a6023c1c2838d01290c4e0ec8f1901a602f41e8838507120dfc78b4095994a3c4a008c5bd1e25002e11f8f151e3a002c78f8f1705e23adc0758f0b01d235cc03181d91e323c7404a80111e2502561d7803b07560e1c655869f0d3a2f641078685224e0914189865106f1004678b82f11d6e06340758f0b00c6076478c83af01a600447848ff920e60ce4217809480233c5c07580e91ae6076478c80bb00220c841168b0c864335cc66a92511db500460ec8f19075e034c05e80bb0c0a183c815864722860f5c286855d0aa9002e0ec8f19075e034c00586050c1e40ac323801107a20bac1c290251e3d002e0ec8f19075e034c05e800b07a20e141bf409586be3c6a008c1d91e323c7c1d780d307ae15740748d730d3214342ac400b9d6e03a403181d91e320ebc069869f0d3641cc04a80110d9a002c6358e9f067210b4796409581d63c2c05e82451e3e3c2404a837d005e479a04ac0eb1e1609147848f1f01d235cc0ec8f19012a0e545888f1319aa098211fcf1d047e0c847ca8f168643076478c83af01720ca434f869d21361a14893861306423c2c07580ef1bc63adc6b98389197238b40ad8c6b1e361114010432183b23c64122832d1bc61bcc190432d81d235cc0ec8f1906a23c4c01d838704c20bbc1bc8313041e1942194c1d91e32034c1e88387064108fe0ec8f191e3a0ebc11f8de301d20ca46b9805d1d6e076478c83af01a61a6c366815b18d63a7c4008f1a8653076478c80d307ae157478f851f0ab108fe11f8eb686430d44789423f80ee076478c8f1d075e0c8411f80108643076478c80d30d360f441c68f13069e3c6c1a9815b1ae508fe02e835b1ae5088e0108e7083b303c46b98eb702b6076210ccc6b02aa110c6908e2c83b30d8c78d41d79d6e35cc6358155069638b20d6c4e3013a0e8c1e681ac82d3060412b816883031b846d88c40821b15d435c40a5811a1f2c87285f880eb177c2a58075014a075c284822d23ce0d041d340a58b2e164c2c5859506421f7203ac593065a040c2a58181047e0294111810d06c2023403a82cd043219da0c3c1870c11060608181811fae2084173852d0a66318a0c0c5090bbe152c11e83a71fc60d02081c1810a1220ec0eb81d916921d3c0818f8d07d2) (ReplayFast.packedGroup 6 0x2f3c1668c3c83df176c2c782e105f606342d382b317ce3ee418981ef07fe31b422c87e487ff1fa45b487e683df3ee415985db031a0bec29a83130b1e0b842d3858b17ce028c003806103de32c41ff88f516d2239a1ffc5a107fe100e916888a87ff0a1c0e9c4e11bf2074c8d58c9f100647b483682ed079e1c4c469874122522da420142e185f6176c2c582b317ce3ee42d0853506260b8447988ff0fda225491688d700b623ea170c58f014e04ac3f782870fce1fa41fb82e108f61f943df880485f714d417d82b311710bee17d85db0b4e0acc5f38fb907fe263c4d0899b094607448b789a687ff0bec0c682b307fe0744856866b0ca6301457583ff03a206343b28713215a19ac3298c051dca0acc5f38ac287ff0bec2ed82b317ce2b8c55e84a307fe12ee7c28f4287ff2af41c4c46115c50bee2ed858f05f604ac248829a85f714d4053818d0bb60acc5f383890da2196c1ff82fb10c6201c1fb87bf09be21221ffc0a7056621521c4c0a70566215405385db05660bec05388070f7e21245f7888085f70acc43c4281861a457426f418d831a0a042ed858b0566168491c82fb245a248a17dc18d05020acc17d811914a10bee0c68281056648e405382fb17ce14dc08c8aa5139e0f3c25184611e7e2f747a1418d8a6e04442ed858f05020acc6d48be70a4a1bbc8bd82fb031a21d4424886b11060f3c1ff838885f70a042ed81110b1e0acc5f38119150e45ec431428185f604640c68be70a6a0a0454282cf11c1118e0f68b78850314d429b82fb031a176c08885a70b1e2f9c8bd8da90dde109c184886705022ad422c8a5c85f70acc7dc80a305f604640c685db0222163c1598be71f72001c0f687e71b523ff425891ab08c23d0a17dc119031a176c088858f05662f9c7dc80a722f6273c25180a3000e07b4467846108c50ad61598fb905f50a0615a87450e920a02254c8f71dce2afa231c7551e85063608c818d08c63ee4409418d8952118c29b85db0b160acc5f38fb90b42029c08c89811312273c29a8461130606346fc922d03f912a623182b31f7204644c244638222176c2c782b31f7245ec40d85db0b1e04447dc86ef1b52109c8bd85370b4e2f9c40b8309103e11644ba84a3100614d44bc4459879e16bc7d0443d88b2103c7dc85a10a6e118c22384a916de3454916843c8953332c489446399962692223c4591706332c32e86c112f110f609288531ca10a662308298886f17e43d241a9971e272c0d4843708ae12447e68b4a886f118c48d41a9835210dc2318a24886f272c0d4906f19de118c55f41a98352118c4f041a989c6272c22b8437093206a221bc85f09c6272c22b8491035316a42e78f650dfa1bec365828f035110867478d99029e3b4220fcc9b144e083c1068e1487a3101463b40e981d2395a1d5ceb11aaa056470343879baa376c1c38dd887470a542be8a4a872b07446fc438988c2333a06cc9eb01ce0364691400f801e10aa1bcc1190fcd0cae44f88a51152268c35588aa80b70ffc25291ed20da1c4c36586b300b61f5212cd00b04b10936191886e84531264195410b821609320edcd4f135505c60b885df2026076c11890b5033a42740f0822923990dde0368a2a86eb11bc6e342f5a32e462c7dc90670b4212541b3814d1766047408f843f02fe0edc17a435380721e7430a434f9b72355c6bb815702a234bc87b8d428677261c8224329880a15ca190c329064227ca194c3290a6a27ea194c33b06510c8619d84eb13f614c4190434183a21404608829486770afc29b89fb0a5e14cc4fa88b70f9e27ca15fc33b13f60afc29a89f2857f0cec4fd89b7057e21b445b85311866273c0e890531072276a19dc9b710560cec24c88b706821ad4917811120ae27ca1a0c9db1eb61bec7ae912b13cd0cee4fc89cf0e7a04642e9891f10561bf4381865d0e1a17f43dc85d10612072c3a1800886530ca445b432d9c7e176472743298b960ca429689f4865327ec4db816b13e62584286853514a627ea190c96113ea22dc167c1ed23c50a063ea86cb0dd21b247ae8bcf050241b41678560862b125c114431383da0bee00380a3a02a028a17ad18b23420bec17340d581aa2eac74d42f18d063e92175d18b232e0f343f842e1861a13843ea8d6b0d9612ea15acd9516ee1f52157ce1305cd0a8e87382c6853b3d341d98f48849b0a8c0a142439bbe375c21c8dc8847f221c4388371109908a603a8b4a844718641058970843f171c8d34219a0da33e469241fda3b222220ecc9551841075e57d885b166106b624d854d0359071673b91551f8d06364b98989130a212c4c04123a3a6259a08bc5ad02462c141e6836d1f45044e0f68006821b389c71c820b1a7504262d587390a2903f608c88190a7a260a074cebf1aad02fe1d686a8812b025449d8939126622340ee82cb0eb224c43ad846b0aee04642e98fb71de6045c08986fd09ce13941b191db1de20f3c3404095927622340ee8095017e0b2c7798469125502fe04a81dd127624cc44682cb1de6118c2bb8c091259025649d847908ae174c37e892b08e63804496408f9cd235a40a78ea880ef386471d820f1a65019e174896f05c90046559838f0fa5001e0038eb6801f049409081070845001e003800f1ae6004473881490d8e38b200fc38d0c8900460078d73000e0da478d81570d1a)) (q (ReplayFast.packedGroup 6 0x22f20abc62b080500562988014820f041c6bb81511a85041e3d38376810f14dc4334015810e00544318fb9010e005429a8815059e218201fc125008e1192012c143055e00649114015810e3ee42df8157020e1f8c380802507a20d1400a899d0daa16fc03f804d2446096c2054015820e1c042df8fb9010e055c01283d106a21b541a2837d133a08141ab835b0a6a1a8401f816d002a062c0ad8eaf1d560e341c3418b9e0218bc77c416d810e14d40838fb90e02204442382cf109100fe01f8015041605b40ad8eb91ba20e2c75d416d9e4218bc793403f83a2211a012c701080a14d42df80771f7216848b88b410bbe0d441b083250f6205b422890930e22068c1c98025201a085416f922315ea00046e7812b007e201434483a90312062c06b41899c12082c69540d781ae02240c6861100c242ba095cd2d1c4a056c703410782ae14d404381250256134c1b0836706b60bac095835b06ce0d842698fb9010e04940ab8535020e16547b882fb0312419217dc2fb07720b9a17dc4d3024a041c17380ad1cdd04ae0958157010e3ee409285a10b7e14ac7c3818d04b30bec417418d9a5e38dc0ad8e088257021c092814d010e04940ab85350b7e3ee4269836106ce0d6c00084510b2a0634083c2590256041c17dc1ed101d0856015900d040a107a083c06d10aa21e440d81d10eca0a1c3268107042a2124133854d039e0c6a0b6c6db02d90bae000818d83ba20147128e231c3a2c9c70f416d82da11320abc535010e3ee40888157168248e415a82cf10a5055e7dc85bf06c2021c29a818d0526055c6b781551d61055e08881570755063608881cb201a0bac202818d16810bae91c82b508c6214a15ac1191025096e7f882e682bb35dc0ab8d56820f074418682950cd619b432984fe810f14dc2988087020e05747dc8535014e086412d89a1056a2b8c170d197231612741e6913a856b14d47dc80a702ba086412d8a9d14de04641e7846710a22b5212dcfb9014e074412d898512f6046418682b3850215f41a0425b83a23ee4053825b056642b4335865320d62a8a159ca51022205f44e78aa3079e07446fd425b82320a1c0e88341215a0c34335865314ed08664d48af1154a074408c86ff147d05767dc80a702ba07be24d816989a6259a0aec5bf1f72168429a89fd03a2248c916809d04b2165430e8a2f03ba02745dd4107810e041c29a8531157a2b140e8815d14be06b4561415d9f72263c2da8ac31bf60bac1e78ab6820f021c298894881fb07444a34087810e3ee407e8535124103f61678910814b09041f08238810f0acc2868fb9010e134c12c85370b7e14d4053836106ce0d6c6dd918b014a041c07e84e1205a0b3c36886cb0642196c374914712e62fe44bb40fd86c2134c07e898302ba07b471a8f2702ae3af207ec16903da25e44cc80fd08ce0f3c1964169823204ae71a80011c66406c71841079dc2041c63b40a582d22a7c4d28ae703da119c7908f271bca406c79240878a6e01dc7dc85a10bae14d415980a7010e04ac0e88169245a3dac04e861d145e02920b4c16903a2118c4c4416983a213840b4897f02322e2460883a282d3074408c87650dae3652095c50d1f722a7c4d2811903da05a415a812a82d301dc7dc8db9069e07bc0ad8e0921ee03a2095ca7303da2bcc12d837115b1021e7dc80770566029c29a85d70a6e05a41678087059a0ad42dc8219149e0bac54689cf02ba128409584c68433021c16682b5050e04642dc82eb03da16e417084e904b608642fb8483159620dc53142e195ca29c456b8467079e214215acfb90b4248b47b58a2f011905a67dc82b513063ee43bb85a105c225e4916816902cd0b862d88fb902320bac4cc8467079e21444ca42b589c240b436586e903a216c46d582eb16f2157c2b08321097e130c1068d60856714d429b8fb90b620acc15a898d1b560bac19084a113150ad629a82cf13b90ace2d88991157e12a40f684e103a20fd415987650dae1452159c111023245ec54441fd89a61b3c12041ef80ee0b7c3cd900d176a3ffc0a640a78b7e029a0e7c241009230320c6c3510e2105f67dc8495231605f41b386db029904ae0f685b9079e20dc8a3857b0dd61bc433986870cf20a7c28b812d02a20ccc41f84ca814f45b4202917b06a20f42051cfb9120501de29b81cf01460bec0c685db0b1e2f9c7dc88bd00ee0ad40f689911c8204ac09280a7133e128c25d412b825620f203bc537014622f40e782fb031a176c2c782b317ce3ee40f780a70256049403b8113132211744c44077840a402c1039015003602ec7c0807683df22f4189899108c2267a0e9d00d1769073e29b81cf01460bec1598fb9062622f20e7c1cf01463ee429a89a4839f028c0e78fb90a6e25920e7c18d06120bec3ea86d30cde42b40e880a30a6e22f2051c2fb039e0c240e985350146157417d82b317ce3ee418987ef112e029c35f40a385f6073c2ae82b317ce3ee429a836108b207bc45381fd20da1c5c2fe80a30aa21584003820d1b1d07f6252899483df0bec0e7830903a71f5436486cb1eba1ba417041cf8a6a0bec0f78be71f7211640e7818d0bb6163c7dc83fe839f07bc17d818d0bb6169c2c58be71f7216841ca87331bf207f40e7828f0fbe029c91681d306411166451839513190ffe40c80a7196226645b4898285c3) (q (ReplayFast.packedGroup 6 0x41e21684a310d103ce07d810d08c205647fe815c81d314c480a40d786c201dc01280e901ae175c2988fb9002a05f42d087b1083a053206bc0e906c200d406b801481d300542168fb9055d035e1a8879e818b00940008035002a2014051832109821faa051c8ed1cd610e477e4025802a10b425880018146009429a8fb9002a10b4000891909a601b42488495024a14c401f8035018a13448c0804b1f020074397914d0422074409288531452211a062c00106ce136a012c001002a10b436780b9017a0fbc52040018146124424a8125002a10b47dc800120ce0532000c0c50146124424a85df0a6200d400a842d00ee3ee426d83ed07ba000416f84751b720d5c3cf400186ae0b9c7b98fb900ee40541e68125006a175c29a835d0002214c15a92391b3e1a3a000c03f006a005421680771f72168457a810d033203a45cb810b004a0c0c000812b1b9e2cf40c480d7076a0a72074cc7d044610e42178dfe818b00540518fb9085a124424a8125039d028e00a842d1f7203cc29a8453014640340628bb50299031626b8015085a14d405181dd05fe1b7411983b705cd028e229825b09ae137400a842d0ee215ac7dc80f30a6200d414c80a30f3e1c9c1388689033e05fc162810701d2082c6b080c51a7d041e01a8fb904b2041a138c015085a09c214cc5311f72240c229825b09ae137400a842d05fe15ac7dc80f3006a16843cf85e7046a09c666f907084b70d5c26e421198fa0ad491c885303da0842128c531120508567288e9502923b620f7c493185500fe599803e81e7419c26b40918c5614ec21a8624807f024401f853503b9024601f81ef012215340798015085a3ee40e7c535028740340a1814c81e7134c1dc8535039d00fe0798091007e00d400a842d1f72096c48c853506b6085400a842d096200d41288f8303a21f4a12dc0f3012200fc00a842d096214d401a8015085a3ee410a825103a21f4c69d810d041e14c480a8e3c84a30054712823988ba11844e74215885a214c15a90cd03a216ec14384e3180a1b24427857e83df15340798091007e00d400a842d1f720c6c258807503de0854295861d03a2214a10ac54d09a60d847d641ef885a1dd4806814302fa134c1b090ba82fb18b431584310a7503ce0488b49006a00fc29a8fb9002a024424d842d020a03cc08c89cf08c205f2079c1dd085a03cc7128df5086212c4713416d8a621cba048c03f024a427c0b680150122118448f416d8b4248b404e80811591024601f8125093604dc29a803502da024418d80f2826f05a40924091812204945da8af90206403201fc497006a00547dc85350a62086c33a81110b2a0c6c0ee803f01c603cc0488911215a19ac33386530ce204dc1c48c0508c22baa09bc2870b7607b409a829e81e7074449040e389a61e348e7817e812300542168fb91cee37f201fc535092e19d42ca831b1f72086c298803f06421fdc00a842d1f7239dc4ce820508c2077401a8015026a0ddc6a6406586e21d7a01ac7e1002a00d422e806511ca12548cb918b0ad614c424e83cd117a47b44744065802a00d423080650641022672e815b1a91019600a842d05e900d629a81ef115e14dc0f78015085a3ee401a9155172e39dc0a18145020a419c48c82af22f600b406580cd092a09c41be8bdb0aae1d346d281551c0a39447238e4d12d6393a01ac25100ee3ee4730806505be39f40718089006a39ac07984d305f608bc09b8e78806b3ee403b825105be39f401a8fe10d9e39d46a682fb048e08dc10a40359cfa02ec0488dcb01e639ac8178e75048e1abc02080351d160d846a640f39b9639f40e586bb166e08e2044c251117a02241e681dd1cd60194166801501e60a644a840f384a22f0c0f785a12319019645e825103de0b9c0329135011203cc5ed825b092a134c363818284b701940f7854f05f502260ee8e6b23163a4c1e7895080cb0b9c1288e61178609e417082eb1cd6019412d8d4d05f6037411a822b1b9639e404481b30c7d096e02586c70a7a37fc08c88e680cb0b9c13c825b04a2005403284d300961b1c6e5853d1d162264186838b11c60bc44e7406584a22f0c17382eb1cd609e41708e611d12353406e82fb046a08ac6e580651cf10bee0a68251178607bc3bf86dd213e380c0bc8e8b1b960e2c55d8e9085d709e480686cf046605343bf8bb485c300cc7c08d4d007200d473582311b95096e7dc889c84a3005409a81ef1f7214c41954215a456372a0f7c5a102da100a0c6cffb03170944173417d8222471c2698fce82db1774315804506c21d9c7c04015802a22cc053c015014e1f820abc7290af2137a053c01502ae062c29b8fb9014e16fc2d0816d092a300c8cb918b02fa1dc4257836706962ecc8d085350e3e153c34482e7014a455c1ab840c82db05b446b8901023223ec1fc8a830a6a23fa0b6cfb9014e273c0b688a08317055c8c2832082af00547dc85a1014e062c0f788b108ce055a0c5c537117a3ee405385350a62063423388e911ce234427083cf0315063629b8535117a3ee40538531031a0f3c468889f11b2096c46d418d8a6a14c40c68119042a241446d841909c6242a10acfb9042a227c46c825b89c223545fc83f921c21a8a10ac1190f86214447e418d8a6e14d47dc80a70a62239c47484e1117a23440c5c8eb1192238a0b6c53705c2) (ReplayFast.packedGroup 6 0x10142d280a5004a009c03f8ba51cde167a012c0a5006a408c18b84051012009408e80b500aa171c2d2803100822f940e082cb0bba1eac2fc4041880a00d4811846f012202d402a80510b8e4664380803520463b542028809062e009408e8031014a02d4237808100aa01442e385a5027a01040e385c7234e437c74c8538808302bc04682db0d1900d6012846f080a0104211878f0069010601287010b8e10142d285e50bbe01da012c46f0e02020402885c7080a169435a80411b222d4c8bd85e50bbe0c9401284ed0e56022205ac46f0e02020402885c7080a169405280b518de02ec35a804122f6179404440bb8b4a02d42e38051080a02940408c6f174a2d8419481c71d4a015429c40b588de1c0402885c7080a17742c985df09da1094211878f223a00d4046811d209e0b5416980d122b61a3405740a588de1c0402885c7080a16941f58349026604ec05a8593084a0f04612808d014a3f6434640b588de10141f5813b0e0201442e385a51736371405a80bb065213c43c785e500ed02ee237840507d604f409d8133002e030406181210ec612da05ac6b51b22179419284ed006102be05282f70fad01de03b870e814b17e47ff808c8147125c70b408180a2020463784ef0a961c045a183232046140c38740818bbe48ba02ac0550646028c8b88471080a1e3c02a8051006a02942c981c3015e027404040af880a169488e835118490296051805508e20d7426e8051080a16942e3805508e2028c3c79171006a0be40029227228a02d42f681c705520d44637907d023a13c415f849d014a27144ff865f13d102964df88ad1b5626ea01ac0350241028e02a80510b8e10142d285e50bbe125c24c8c6f05f214c4044c4f50f6e01de00d87f480ab11c40288405224645b46428b410bca177c637899d14b21c3a028c05500a20a34145846f1b22408c052812080ab0144146828b00aa125c2a683a5015e3dec018812105fa20ea02ac051051a0a2c20280af1ef60484044874e80a30144145828d0f020c8c145828d00a21af409080a30d69014614580af00aa015c0288957014a1794238818300ed02be202854d01361c6c0298632814b10143c785e50932255c5a086390e1d028e2f281e109d902461a88c5281130a3421f8b451f9501de279883480830c5c6c8403f89e6210a012c35f0b8e04ec01240358276171c7bf802586a2103200fcb7f1702179a000c531000100560db8d0680030054000800504723ee4216801f123200fc01a804121a214d425880250429010600a8001085a12c400a8035007e000400f8fb9000a08e40208f810036081436788ed0a6a0096251802480833ee405c80bb05ba0b9a00fc535002a00040028fb9006a00fc0128041003e138481686c91eba453a00fc0411f7201dc00a8035007e00040028537004a007c2eb85a1047218ac0448983149e2a7c09a81ed079e3a4c7c38f2681133ee400a8035007e00040028025094610f2020cfb9002a00d401f8001000a14dc012821900822a74251844680833ee400a8035007e0004002823913a207441fb811918b60a04143897a804b273c1fb802515c629a40e88119050100962db802513322fd4143813503da2b1a012c83920d1007e00f8005201a2ed400a842d1f7200fc000853715b605140a6401f802a10b47dc803f000214dc56d814507e6081c1ab8005006a1e7c5ed83bb04720b141bb80fb0446243c6a640058a620014012801f196214f408f86bd0e163ee44818cc90b2a1dfc0c6822b045e0294173401f9f7209442988361000a00947dc8015085a12640828001006a0d44048879f0efe14142b682c50aa207444f9846106ee3692002c0250932001400f85090845007e00280250b2a141c3bf4005839600947dc8015085a1264082840f000200fc2d081dd0eea18040028cb10a7a0e042ca899723f21dfc36c81af037208cc04486cf06ce0d6c29882e7017a1f441669101003e14946a587d2803f245400f8e531ea5007e05780e90146010400f8baf1e5d02be7a88df1003e3d1a044c03f0702000400a842d0a620224199816d06ae02bc1d480c50a4a1f4c2db84fc818b103c01a80c501ae007c6d08f29041a3cda06bcde71a4e08346f540c59b2e3c8c1068f32803f036c005801f05de2f4a044c531004a32c429e8997035e12642ca8db51f720054216810500020dac1e682e7059a15442588089018a24547aa80d701d33a3421a8f4481af01045d78ec102b635f2062c001002a10b428c86e70a49022621684b1048603145078b9d085e0222062cf550147373421a8dec800b01dc300877503ba00947dc8015085a126408285a100ae07840de85d706c20d4404880050db2060a012c0250146134c02483b90a6a30341b0800e81473ee400a842d004a14d43508142804b035c0128015085a3ee4051842b084e17942cc91550a1605340008035002a10b4269836706b603140e887d301e60852062c1071e063bfc7828de1164e3bea051c0d7004a00d400a842d1f7239dc36a899d01d2134c36390d1008e02ec05e80f1001e14c429a8201015e17941208805018a028c756842f1d6503a629a8015085a3ee473b8035004a0b1407481d100021f4c07d80f388c221ca074c99d1f72190a06bc001004a00d400a8fb906c2035c07485310a6a03cc16281d1105903ce2168e7701e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c221801700ba04ec09e850d085a178c2c185a50bc2161c0868601027e1dd405a8207221e0ea44228ea3039e048c0aa8b74839f33346628cc720362d52091c0dd00ba093c06b9073067e05545c3410d982e30dc6148c23184e30c41da824f021a17ca054c017007a07b41008581017e080c09e8297015a143421685850b0e073c84b8373040e048c054815b17d102a6054815b17d902a60d8820b03ee02a406e86f51801048e6058c5d19a230d406e824f0245081e2d186010d1207720e7c3490159005e0568349040e07b41008581040604f405685850b0e42f484b825706e6073c0778f81002e49620e7c2010b0a02b485e825703da080c09d813d0bc61694598885b15f604948d48c1f039e0daa103c201017e080c056850d085a11142218369166a2c3c5838b25163e0ed4030824f06c60cfc596810da1e6043205fc203007a0b7c05f8b1b01de1a3410340bf83da00f416f8203027602fc2f185a5015e04948ab81f2817f00f416f8203088632f42228caf17ee0374100800703da0a5c056850d0b0617841af836303ee32b465b8c21098604fc05f8b50840708040f6803d015a16042c482b905be4822100c0ad0a42148c10182011826053c5e44201815a161c1008d5a8423168c2d28155029e2d9c0e98ba2838307045d8420383da0ac401e82ab05c908061b48b3883b3168c2d081dd03b107b62d1820103ba07b466f803d0b4216941638c2112aa05ac49f846919760da410142018bc616842d28201058e04dc103c369015d080610080cd0b420b1c101cb1b17ee178c2f08155029e007c1a58bb0840300f413c82750eae16841638b1b05ca2fdc390814f176106262f185a30b4216942f08125031107b629780ac807b00f4089c5a1016e270201ec5810b12168401e825504a6469a01ec113015a418c1428fe90a1a10b42d085a506920b2c91e921b17ee32dc65783ad2036053c19f8cad17621a2c09d8613235200f488b41cf8b0a160425a821c815b168c2d080ad0a71071e2d2893c838348ec58d41658b46089a091c1b104161cc43ff40ad815a03bc13e85e30b4616042d085a50b0e15bc1b0856903ba0da41ad84510d1a02bc0b282cb22f20d0c09181bd92aa482c714419f92aa2dc20c4c9ad003d02b6056811384fa168c0ee888d214902b62d085a304fa0774056855d04ce16042c48189033e25545858c171842017416f8be9057a308c0ad824f186a110c61b8113243d067e13e85a303ba067c2b48c3a833f09f40568189111e0a5c056819f038206f400341c184fa168c2348297015a16042c482df057a06f45f68c5d0ade110c2398c590cd231820dec469041644bc7ea8199049e43d47f3419f8ad22ce20c4c5a10b4607741638b1b1842001c4aa820b02d6225a056c0ad03122f8c12985a5040e080c00d802b024e067c58d82ab15fe1e64583419f88e6115c0cf856903820d640de41c1855633020decfc3093a0c84361814f02aa2d9a0cfc27d0b4616844aa8c2116e205540a5818d85562e7a056c0ad1fbd062612981818b4a081c101801b005606041558127029906062d28127015d05f66b88eb3029e39b2068c197087203420b6c40112f905760498c891f9d01c612b8070828b16bc43440a196b6479c00d80a1007d050e12e90590ab50426270829705b20424301912521de3d7c38186150caa17f48518f6d0abe0eb407380fa826704cc2988a1a826728644b482cf118504be2a491ca80ab0154097412b80aa1b8a08ec05524d9044e02a8326821b01548f4410b80aa1eca083c0550d5903ee02a8bd681e7015489f401380aa004a078c0550be103a602a914881b7015433e40d780aa41e2068c0552091032602a8fec818b015413740c380aa3fba057c0af197503061e4816e8177360c3d040b9861a074415940758a9601d416840b5976a169439a40af90b62dfa052d1590249028e17e83050a51024615585268113264c08988f881032e4457d815316cd01f604e889880f309ec0c08b1480ab015403c85cf0b52015203cc07d0dfa1acc04080790f990206359903a80fb405c02a407980f201f43e0848d091e122c3d787bd093a1d7202ac0550ef901ee08c89ce80ab01543c9807788fe000202ac32100aa1f1403c807d00f62cbc35b86570a821f6a02ac78900aa000423e878280ab01f403c86a709190146169876c80832ae446e4035a1f61b82018c54d014500160188701004a00146bc85c30a620c8c184900d09e621fc3808887047e2d7a002c035000a00948e1800500620c8c29c403fa1f2090201ac02500620c8c00283090e0202dc5248a13148a032451a400588de0094002915e8063408c01a846f085a029c01880250e8d00c66c8803100a60094202846f085a0ee401f80a7058e32d4080824a807f408c01ac02522be02dc4214031804a00c48af8701204600fc018c03120461c0401283751b2211bc21680a704f609e450a853910ba2192018d1330bca408c3808d91004a11bc216824110f6285405c834b049600c405382c7049500c68af82c8804b10142e3805101020094380846f00620c5c01a8593084a0e0404685c70082362422883c5034a1a841a6918b096d010602b85c7027602bc1538876806b00942d28051010200c42e384050e7500c68998d912046177c0298c6f16c211bc202879107d5009604080510b8e) (ReplayFast.packedGroup 6 0x223c67b845b12b9012e2d18523002a0774037803f0a42343c01e850d19ee339c61d839b072203ba00ac0dd002a148467b40158a4201bc286803f0b46012c6878ce700760e6c34590f30c26183c37980ef16c6005461d404b802e17840258241241a020c6188cfb007236bc07740839876341401c80ef0722450a037c01701c1012e02b84a6807f0d8c01f85a30b42012c61a8357015a14e2025c04b016200fc037835706ba00f404180bf0c0a40ac81c80f1002e02a464a8c4319260bb4105809e8153083c90980e9189e41d42f9878518aa10b4630808501523192041c03f0162012c037835706ba00f40608083037e3f1405f8605205632bc65685f30f0a10b465e80a9198103060608605017f02fc0ad801717e603be10781ea8183097c1ae902b01e203bc6388c750be61e1483a842d190631e40d28085099e030464340f19852309c83a85f30f0a30b42168c37010a02a461d40efa056017400b81b301de325464982ed0be603c4216843501ee2eb4158814681df083c06f824521ae01ca037c50d0085012e2d085a30096143429c404b86ae2c941ae8b23007e2c2c5988017162e02c42d185850b0216840258b0f2082098c03782091f7901be2f990750f0a2ba45948b3507de0694392404b807e2c2c05880170b4616842f080ef07c62c6c03782a50476012c16140ef816216842d18539007e2c2c59885870032075c1f590f7163503a600b8c9524263142058c3630086143401f80170b4216941ab80b1183a2c2c6148c23186a037c02e835d049200f461380b5186e02fc302902b20ea17cc616842d1876148460b820d0f6a0f8c1e040bf802e30742d09273182e054c61082c705562e8a05ac199076a02d43c240b18086005c05f8b170162082406e8b0e816302fc1ae8b2300860d5c5928017162e02b428683cd117a037458792130c9643cc3c280b10be503762908b38817f0d5c00b8039017e3254663820f01be01cc306866303ca300205fc35d0072010c1ab80ad0a1a005c05f8c93041e037c03986052072484c627852119cd02fe05f80dc81c3148465340dd802e056c5f940bf85da00e428683cd041e037c45e80730c0a40ac3c2833d016310cc7d040ad8a1a005c5988ca119e20d7401c820f01be338403982ed0c0a40ac81c8d170a42317404fc1b10161010e2d185a10a7100f601e8b2300862c2a01fc03f013d02a62f18263034a1dec060409f813e02a2052c7a303b9027e2d185a506c6403404f8bb5025a052c040409f8b4616940e985a10b46029429c850d015a2e145b3803b058e005c5bd82970556027c5ba40ad8b42168c052900d06c6005c16580ad1ffe0b9a056c159178102a61b18b310b46169442d81d315f502960528cad007f015c00b85a30b4a17840ee8775116a0cc41cc803e814b005c2d185850b0216842d2877519162c6c01d853906ae0d8c2868caf197602940038529041a49cc7158605076240ac65985f3085a1ed41f19024814b09cc660409f841a091c0fc927280db23bc18688de80970d0c4aa403d807600e461340178eae005a00fc637167d00662d185a10b4a1ed457481d10c6e2b0200bc5e30b4a00640b480190096005c00f806d16162fa4054803c80db006400b809f00da02fc052406d803216842d1809f12aa005c0368017014b02942d085a503a223bc47c88df02320fdc541890c814b168c2d085a515822a845fa86a30d62256453a409f802e012c2d0801f0596002404f80bf00da029405640bf8b42169422b81ef0cc102b62d485a30b4a1de447340a58b52223c5c99172813f1684025801f0596002400b82d90dfa19742d285a303a22c84036888f02323ec44a6406d87d22d246058b31017e053c5e0401f802e007a025c5e30b4a4874887401f814a02b200cc01901ba1694092801704ce168c2c085890b42027c00f829705960b7c15e8f2d01c2482c0258b1f160603e45898165161601b4402404b8bc6178402540e1802e178c2d085a515f60da41b38dd3172103762d281250b42027c00f82ab01ba482c5b68afb16ce0da40a88b9081bb079c2d2812504ce178c2f082d90e06193c109837900962bea00fc5a5024a178c2d085e1003e2c6c905804b81de0ee4269804b06ce0e9c279409f8b420b1c0c440198032169409285e30b42178404f8b6d003e053c16382ab16cd027e2d185a10b4a26b40a58155031a2fda036c27d224a1a3a00cc06d0b4a049400b85a1013e00642408661181605545c8409f8b0216242d08d0305460b2a00cc5e30b4a049406e84dd06b2136414d80170b4616842f081a324a602b40158019116a0b2c04f8257079231ec34480eb0cb20024905819e813f169409285a30b0a16042d085e10a5214e413e827f013e196400481bc81bb178c2d185850b0216842b7836309ae05340d184b5208102fe2f185a51e5a1d4a052cb1b17ee178c2d285e1038205540cd801f02020292056cbf70bc6178458d81c102aa008400f40a997d2168416385e30b4a05541088b71033604e4052403d842205540108b70802f02b4286842d0b4a07b414b8201040604ec05f801701521114221835f06c6038406e803d03ee31446278c59124a05545a3915716e9038602e8bed18022fec6078c0717fe093c0cc83b501c217cc05ad0f301d100f605485a3007a07b41008581017e02b4101844506c6)) (q (ReplayFast.packedGroup 6 0x31740528cd0813f10b400b85810b0e112c1af809f195e32b464582ed00761dcc107820d184209cc003409f802e168416382a70556027c66c8c9319c6331462783ad04920664106812a813f005c01d809f19e632546638c51075e02960cc8249041a042a04fc03b00ba005c1d68ea705da41cc3b9809f00de328c1068c60813f005c625820d191d01be00b819901f6035c1248c4280bf005c910842d0b4234246858cb7088a33b41da835f058e337415382ab0dee333462c907301f5015e2c085870705010e00b80432442017400a803f001615742d0805f194232ec6848d13178211d416382ab075e334462e81990492015a02fc5e30b42169426c84808087005400b803f001615742d085a5162e2cb459a8aff166200cc1d78359164a018c2408f2d163612f4581847507ae064c58f869b0492036a01fc12d0b02161c1c1800b002a005c2f08571007e09cc021805f0b42279202fc5a1025a005c2c085891faa0b3415e8161016d010e00b80150bc215c42d1803f0eea022c139800b0aba16842d2805f1a162cd46518cf318c2091c1d6820d06221994297912f0a1e010c6b588ee80bf017c0cb843900dd022e1e386e480df00542ae801719da32545928c5100660ebc1238057841a032201fc00b002a005c2f085710b46168401f8057010614845f29183047601bc4aa8f99087232541078b2480df30dc21c8c2880af005c2f0855d0bc616842d2852f0086015c4778a050b6e13846b588df121a1c2436b8a790a260cdc21c8d0b1946091c33240578a5e010c2d285a90b9a1c0c32a805711d213847cc84390a25015e29785a90b9a1bf42f080430bc613ec02b84f30e121fca02bc0170b42015c44d86e12242235a02bc5e309b1010e2d185a10b4a24244738a950b9a380437e403f802a14bc2d0800b002e168c2d2803f11ea23e447085a906021fa446986e1112100fe00b801500be002c2f0857101062f948c1823b006e0d7c01f8b0b186230dc60e8c1b1852309c9108197075e3fe48398ea6807f168c07e4037802e104a005c5e30b0216842d2858708ae1354005812d089e1982019c017006d002e00b8033001600de91080e7162d00ce00a8bbd0066216c5c64033820216948d480170bc6168c2d085a50bc22ed48ab8cb7186245e412082cb00122552005c5a500662cd457f83af097e216c57d81012352455c591800b15ed00ce00a803700661a7c84d85e308ae135400b85810b4216942c38661089e112c01f8c8b015e32440808bb5007603bc610403f802e168416582c7054e0b9a01bc0170bc6115c26a85e10ae216042d085a50b0e328c5e28661197a112c163885b01220a5c09d8b9518c22ed41a98c36806712fc1d783d5002b005401f80170086143402b808b00de2c5c6348c432442383481c8605002e168c2d287ff00e630740198037201a049c5bd406f8116015c021850d002a00fc00b85a30bc201bc0ee87a3035e027c91080a518b2091c80c9210814b005c91085e10b4607743d181af0036403428685a5014a01cc01b812716ea2e64188851f170d0296302860d2072198c908826b048a30fa04fc0570bc2005c2d1806f03ba1e8c0d7823d0116010c2868015007e2cb458780a52421022e02b8043002a00fc00b85a30bc2020c0ee823d0116027c5968b0f16362c4c28685a1058e0a5c0fd80a58c9643cc59c851f0151027e2d185a5041a074c5ba815517d9022e02b8017002a020c021803f193a2c5c6348c431916027c649835f0116328204fc50d002e168404f8c9507361a4480382c7052e07ea04fc0170a3e329a045c0170b4616940ac81d316f5015e01f80170b42027c0dc90ed116a00cc02b80530116327458b8b4d19262dec91086f3071a0f4c64a815906b23282045c08b013e06e445a805300ae00cc8768043002a00fc00b85a101b202941068c59168e313c5ba86f3071a0f4c62881590a3e0d6468b40a5802e00fc04f90ed01b206e445a80570066010c2d080ac8117027c876803f037222d402b80530066010c00a80170b42022c06c80a5015b2cb457b8b230de60e3459c83d30a3e2c92052c0a501aa2d72052c50d014a313c67383110a3e3362052c50d04c21814303902b0c260e6c3798b630a3e2d62045c017193a2c5c5a68c930116098204fc01700de307400a8c4303622c5c01c803f244232742d08083117a010c28685a50ffe07dc0ea8605205640e40fa92150f2e0a1c28f88ef192a25741cd86990b760fdc179900e80df005404180430a1a00fc00b85e1013e02945968b0f24262ce4325806f0a3e43cc12080a9964a41d41cd9240814b010c00a8083013e143401f80170bc248840528c5918ca01bc28f824118a21ffc302902b22860e6c62a920d189d029602180150106027c01c850d0f3a484a04fc50d002a00fc5858c17013e30c2041c083014a2c2c1068c16814b083c0634083802e2c5c60e820b188501be021850d0b4616840378015007e005c45e8083162e3074621922103ee1e5c4aa40838a1a020c5858c17013f30ec188851f1851020e07385a30b4225547af912f04920ebc0cc8107161e00e408e406f802a00fc00b8b2d18b232746189221041a250c90940158b46168400a85388097005c2d185e1036e029200ac0dd0a460054037803f009614842d085a303ba14341af8d0f1876345c107803912aa) (ReplayFast.packedGroup 6 0xc1c27840498016101c00e802d005200f401d831f092e2954526812f073e17747ca83050a72171429482ad09e20a841728094807f00fc18f84d3073e340424b8407110900fe26980bd1f021a4c3fc403d90da245a01dc03b0a6e14c42a8403b8e0200ec18c803d0aa214b418f8497007e0e7c0389076807f134c00a91d5004200fc021c2d90df63d747cf8320807f12c40ee8ab312aa05f201ec1730ad214bc1ed910105cd00ee0058497007600f416585f90ac900f62a8852d012900ee24b84d314aa04bc04a40378b3a15d40268fc680672acc65f402f80b21cb43dd4021804205042048428803f002c2f3401b8016440c0f14019801612542a6807d245a02743a78e172026078431940179f3e005600b801508ee006200ac0170a6a005400b847f003300044da40158032257c00b801b000211f422b801913d20a1c00a8a810232316c4784015802a128c19040158962005c00081350bb2005200dc0190962005c4148a21145a25b42518461026a332c099849908fa041474a401993d2006c4ec8019094628b200dc017003614dc558853111e236ac4ef401b802e006429b8a33118e36ac2988a308033005c43689cd09920c8200bc9b513e200640b582d90dfa1b2c00b8109003622f40e88c0515c1006e4f88019112620a400d83e500f1006e00c801709c20cec4f84017802e27c400c82d90dfa1b2c00d800903963014570852f15b9006e00d89f100320b6437e90010d9616a4414846d13d9006e4f88893003327a44f88cef0a6627ba00bccef13e100566de8e868017002c2d185e1002a01240ee88b503722e8200ac00b06d2006442d80150016005c2d185a10bc230d44aa84d30481006600585e30b4a04dc2f080170032090400a85a30b42067a00ac489002a169400585e302d10066269800a802b002c1b3800b06d2010c00a85a50032006c00f8d09203e01ea00fc5a50822483c4e7401b80862e4400585810b4216942c3866106b6112a00cc0190036216c5c2401b86c2002a00cc00b06c2338200ac00b0bc613641b284d68017006c017801f002a005c2c085a10bc2161c005857106c6114400c8cc08017002c00d80150a5e2ea200dc015005e178c8c785810036162401982bd0016068c00a80170bc200dc7b78570806f3fdc0054033802e00ca017c5890076005401783ed0016006c2c090d903460af401b403b8016005401783ed077605ba017c00b002a005c2f085710a5e1f1c6a8401b805e005400d801f0b02161c01b803b0a5e0814015871080770d8c00d4037802a0fb400583bb002e05bc019c2e7022500be00a801b07da002c2978363005e43640658180805f005c2f080150a5e2f94025823b00360d8c1f6801f0b02161c22882ab1976071c0ec401b803e002c24e80150aba005c2d185a50bc215c42978273236223345f2823b003600bc0d78033161630c460e8c2917aa306c610805d075a091415582a51746308c0ca8ff901e641cc1c28331007a309c75382ed00a900ce2d185a100ad007e005849d002a005c2d185a10bc2007c29783570ae200cc1398be500be2c2a019c01f06b22cc41ab8b2d002e178c2c485a10b4a2c1c26e84c500660b9c921821f0aa500ce1ab8017002a17842b8852f1752002a00fc357002a157400b85e10ae24884297835906a2007c6708ca11a1200ec0198c35006e03bc0c2860d19fe198c136814318fd00ce00b8ca1002a14bc2ae85e10f921dac62e401f8066216c00b801506b2007c2d185a5007e07748068081025201bc0298bbe80df02741bd403f8066005400b85e10ae214bc005849d0b46168401f814300bf08ec02bd12f12a900fe00f8153174500ce1a88359003e00fc42d80172442168c2d280330d3e426c02b80730102074c041403f802e00542f082650ae100ce00b80152442157402b8033007e00542ae8017193a254c64c4033802a157400b803280af00ec0a98bb6807f1dac62a895318b100ce649876b189d007e0058015002e17840d18449003e15c415d808a803f002c22481a3002a005c2f083ed0971006615382c68017002c1b1800b002a0fb401980170b0216842d2858700ae112c00f803f00be14bc1ae87b5003201bc653805d01be08340488c51189e312c12480b48123005c5f2804b1dc6309c61180b5185101be00b8ca3186e08346308be50095017e00a8567001500fe00580150ace345a00fc5870b02015c225800b002a0f941f6803f0ace14bc68b85a50b46168400f816d00320c344e7805f08be190202fc5a10b4a277c8778a8a807f161c2c0805708960054005803f0066017c1f680170b4216941ae87b50032324c1068c2721ca313a02fc35d19c1015e1ab800a80871694092403f8016005465e803f17ee0fb41b18cbb09820d5c65d8cbd0b02161c657844b085e288a01fc01705d100ce00580150b02161c01f80431662113c0194043801600542d085a51a3a00fc00583551f8500fe005803f06c62cc201fc017002a16842d285e110b62bec0809157176a09041f68940806716842d283ed0cc1002e02b8b1b00ae010c01f8aff00162cc42228b2500c62cb459a83af006610b42d0805f16463a9c83982c7054e0aac0378b1e80bf002c02b835f1661015e021800b002a005c2f085712442015c02f80170b42027c1ac83511942344c65d8ce1075e0b1c048803b054e))) (q (q (ReplayFast.packedGroup 6 0x16a427b89b1118202ac30b84e31421008600c800900420b6437e81cb0d962e2416c86fd0d96072c602852f154500860e582d90dfa04643b24019877e006416c86fd0042429c3b2402185b21bf480083bf00321b2c2d4846d0041006616c86fd00321d940e887e08033000c1df854d003200cc24982d90e0617f437e868f14d64332019c3bf0a9a00cc3478df7219900ce16c86fd0eca07443f682d90dfa1d940e887e705b21bf432e8f890029006600182d90dfa1c0c1df80190b1a43343b2802183a222ea00cc2d90dfa1b2c2ff8840802300442ee80190482134c00885dd003208ec87486230c3e018412390a1030e0b9c847891d06de030a00cc011003209ec13a809d09a600d4304802121663fd429581490a75008600a869720ee059a00cc5df0bba18cc809817e802300441dc85df05ce134c0f940118bf2004404680190bbe08c40b8817e803300641bf83c302cd00662ef8003013a420462040118bbe17740f982df21ca1bb40c3809d045a188c30f851120aa188448e908f171618b4008855d236e03141d98626802306d428891d107522f82005c00b092a2d2c29980110a5a318c03a40118016300c12684951696443c11880368017125400584d31b86226468f80471771002e00c849500660b9c01b803d034a002c00480111919002e019803d05ce125417486ed007601dc05d8479001600dc01091f1093a0064166829b095a0b1c1528719084200c46b3814f1ccd00ee01982e7007a01dc174801918060edc0058009007e0eec01d400b892a002a01fc03d007e00541d4908900ee125401982e705d20edc6e99201053600dc01091f1093a006437682cd14062a4c210845500922aa452b8a9b15150126186830b061e237c53e8a6104d216cc21d8055039a45ba01dc3ef007500fe01980f505ce300c028803300ee1d1a01ec03300ee0b9c1748c030dbe0fbc1ee803b80a20b1a01bc2e700ee24740388b8b232e1b7c88684731a3a0ef2019c01900662f3401ac3c10c9100ce24a801f046a05fc6e1843f179900c60e5800914060744036402f88ee0002016c4a10029004e009868a8017002c027402b80162072014c00b1195009e00588228043002c6f4401d8016287a00dc00b2459004600586d8801f04644124003801e11f400080030582003c23e800300220c7c38081c516ca047c81482771f02092a008c00f08fa000463685950f4a15343fd400f8e020054007831900360084008401b801e20d2008c00f000600ac41a400f9d6a000c18f8701038a125c007842b058e36b2007c00f00161c04258801b004e000c18f81c5092e14b42a4861b0742076c2e48277058e06dc36781bb0bf2167c20d81f1079a0d5c0088ab3140a28dc7438f3b086a0222008c5cf0e0a19e41908d110999003e3808003002212c4163801d0a9a077477a800f12a90076001831f0e0207141638e87023e09dc7c0833480370c7c00d8497003a0e941148363149900762a685490039006e001809d0052152400d4029805a1c040ba8003063e07143d284b1034e00a416480b7006500b604e80030e0212c416b877f005a2acc1c787d30a661ff2016c4d30c5900ae1c7882c80530b1c0d5401d8006006e494800f871e2482001c00f122e003c00183e3079a0c7c24b870110da006c00e8423043600a4071801503ba12c40158955156635c4782815b1d6500ae190846b0f0d00a60ee880d100a12c40a281a91e0900761b180028037000c00d83631f69006e005800307ce0f6491880510a92003c24b8fd1237e179a007c00b0006003c00d836508fa0b2c2fc922d1041006e18f821b003600c4232401b80d62b22007c497063e006c00784228037000c1b284570036153443683e507c60f34380801d013a025c0148ab30a3240141338034805312c43168d30803b000c24b831f0a9a0e941f383d900a21a948df8d308037000c24b854d063e0e9442e832f06c619d2001c31f092e1c0400d854d149a134c00181f108fa007418a853880430c8408b8826803b0c7c24b801b0a9a0e94526896309a61c0400181f108f211f404d80b30a66007439b8aad03c2040401082cb096205142204021962a44f4752401d80361534526831f0136258c01590b7001f165469840038a5a006c2a68a4d01360c7c24b80b3074a258c38086a5006e003c23e84d31f2a340406780cd07520f0c01080030852442439b400380160db414b841b133a048411280f7003a0b2c3d185e705be000c07f86312282034429d401d801617e486d851b0e45006e24b8701063200fc00d85450a660774014401b8016007401f803b063e125c380801b246214b42a4812f00d207c401b8d01019e0334010802d17be253c57c841b0322002c15e891d0e6900b62a49231063e125c4938f910c3603b200dc01d007e00f418f801b010a34040678539092e07743fc822100b207243b7401b803a00fc01e803b06320c7c24b8701073a14fc2ee802d003600bc1a383ca805f01fc04a81dd0ff2024c04c8051090e062c0e4401b8016171418f807f092e3f1c6e2801b005e1fe2016c03d0a71007600e803f0632125c38085450a66077c014c00b096218a42f3401d803a152418e401d8016101c01f803d00760c7c24b801d073a0c1429c85c5014610dc15081670b3d00760248407007a0c7c2ee83970a72002c00e802d0052) (ReplayFast.packedGroup 5 0xcc00481190039002600c8035001a00740058009017200840d68016801700ec0058321001a040c01b852d007a16c40168fa0806f0c841e78020804b0fdc2d9857e800b001401a8471006e009416081c2804b00940228471006e245a022c025006901060208f3c8087002c019401f85d2007c075823500cd01067a084851d4100fe23e8000801b003401f4037885a029a018c4610d89003601d8035002e00341f28079006500363d6800d162a0f7c1f882c70e0e014458c400d8a5e09ec29985470aba010c58c826305d224bc654855b03fa0ea41e382c7052e0a9c81991ff014200dc008801f02f205dc020871d01ce00c412280c51a7a00340c7403180121944018867e80870f7c8808b1880130024501403f8012282a01ec009140900ee00489c0806b00244944033801220d2015c00913c9008600489c8803b00244eb4019801222fa00bca09001300540218009002e14cc4198cef1042005e00480170016152c2999237049a12540b48009002e172c00582cb092a17e45a54017802e0b6437d8f5d003224dc892826705ce0b3409882e31f7d006600b800905b21bec7ae85a9224a351c2f58267059a0b9c2968934802f202c004c017001220b200bc0091372002400b800b1241005e16c86fb1eba005c190400985b21bf43658019001200d4279400985b21bf400e83bf093200fc0048765022200f411b8182801300640e58009003a00ec1df849900421e2c20d81cb0f2a099c03f859d007e151c2ca858f003200ac20281a905b21c0c2fe86fd0d9600cc4de8c670c5e158c4df4021807600740e583bf007e151c1c782d90dfa400400a803309ee172c01089bd09c62fc410b80970a720724243403f807616543bf801c807b00ec00e840509320b6437e86b30d9600541fa8c050a020c243b28111206e00844d98a3b093e057a01dc38f003a0efc012803b007a16a40198015137a0a3c4d984e300c900f616c86fd0d961404184801d180a00ec3b28769108100ee16c86fd0d96007400c800903961404184803b23de04443b2403b85b21bf43658019001200d60e58c05106100ce0198034806f00446da4035803226ba00ec019003a00d405589ae806b007416c86fd0cba1b2c019815705260ada019c0190012006416c86fd0d96072c39f40218032002200ec01d0032270a00ec2d90e0617f400e89d5077e00844d8800b228e273a010c01905b21bf436584f30396301442b401d85b21bf4365801d0396008400c8033056e0b6437e86cb180a2842019c02105b21bf4365801d0396301450e401d877e006427980210a8e172c019801d059617e426980451f360902019c0190042)) (q (ReplayFast.packedGroup 4 0x44d7401b800226fa00cc0011371004600089ba801f00044564009800226ca003c9b10003002400085d9001e00240088007001a000422b801907ee01dc20a86a31eba0c848a7882e8033002403b85370032273c008800709460ba41728267059a17bc42c4011801200bc0038087001200bc003800d13be004429a839510c100460048007005e1fa2007c019001e001e004801100521af4298802f00ee006c17282e904aa005c00c8cdf226a0a0c617925901a603ac0bd8015213e00ac4a584b306fa1a548be89450082001c220808f041600e403986050c1612ac31d8d191cb6058c74e40118052005c008801d003e05fa00ec0090a6a00042ea80110a6200bc1728021003a06840134021801200bc03b8015096200041b1835f06b20b944a58179004600240178077096200041af83690a6a0064010844119ea130c0728d19075e273c883863d061a4462014c00905ca0ba412a800121720da42fc85310a6a067400485c11f96043c014401b85ca0ba412a8017003600b40ce815d050500b617282e904aa006c00b8fa680430da41b180208037004400d402b80324542010c00903fe17643d4401d801236b40004019807e002200bc537001100362988008801714d4004c03b0012010c01a40098012000c002800d064200ac01b80308013) (q (ReplayFast.packedGroup 2 0x45408d800f09c20a4401285b100060fec2bf4005801e07443b284e120d21b2436886d30cb619bc14a857d082e0c2c18787130dae16c42f48513000a000c1fb8b7c800b0a241fe857e80071c4c36b85e90a2614541da806303d2004c19c40018016005c001800d000a006400880010036005402d80088003) (ReplayFast.packedGroup 0 0x1001a0042000c00b00320004003800f03a22e2436586c9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31217 : (runProg 6 (evenMask 217) (s31217,get4 s31217 0) p31217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s31217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5574 u29 29) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2097 57),(R Z6322 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5047 u14 14) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5753 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2291 u76 76),Z6480,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3632,(R Z7249 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5174 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),Z5964,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6660,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3861,Z7557,Z3861,Z3861⟩⟩,⟨⟨(R Z703 u94 94),Z5464,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6132 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4382 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5617 u32 32) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2177,(R Z6362 u28 28),Z2177,Z2177⟩,⟨Z3386,Z7089,Z3386,Z3386⟩⟩,⟨⟨Z295,(R Z5092 u84 84),Z295,Z295⟩,⟨Z1369,Z5777,Z1369,Z1369⟩,⟨(R u63 Z2404 63),Z6518,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3696,(R Z7357 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5229 u22 22) u29 29) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1750 100),Z5996,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2646 116),Z6725,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R (R Z4056 u14 14) u22 22),Z7608,(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩,⟨⟨(R u71 Z748 71),Z5494,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1973,(R Z6176 u80 80),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6875,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4458 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R (R Z5639 u32 32) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,Z6404,Z2221,Z2221⟩,⟨Z3495,(R Z7133 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5116 u32 32) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5805,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2461,(R (R Z6566 u28 28) u55 55),Z2461,Z2461⟩,⟨Z3759,(R Z7431 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R Z541 u76 76),(R Z5275 u22 22),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1791,Z6036,Z1791,Z1791⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6750,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R Z4147 u84 84),(R Z7760 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5519 u29 29) u32 32) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z6896,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5023 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5723,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2249 12),Z6438,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3548,(R Z7198 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z341 7),(R Z5148 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5832 u109 109) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),Z6614,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3805,Z7498,Z3805,Z3805⟩⟩,⟨⟨Z612,(R (R Z5424 u29 29) u93 93),Z612,Z612⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6092,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6789 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5555 u29 29) u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2064,Z6276,Z2064,Z2064⟩,⟨(R u126 Z3204 126),Z6956,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R (R (R Z5582 u29 29) u93 93) u117 117),Z971,Z971⟩,⟨(R u121 Z2119 121),(R Z6332 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7069 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5058 u22 22) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5758,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6492 u55 55),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3642,Z7261,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z424 65),(R Z5181 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z5972 u80 80),Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6674,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3866,(R Z7568 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z710 7),Z5470,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1928,Z6144,Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z6843 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5621 u32 32) u117 117),Z1105,Z1105⟩,⟨Z2187,Z6374,Z2187,Z2187⟩,⟨Z3427,(R Z7094 u55 55),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z306 7),(R Z5097 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1374,(R Z5784 u117 117),Z1374,Z1374⟩,⟨(R u63 Z2418 63),(R Z6532 u55 55),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3713,(R (R Z7401 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5233 u22 22) u29 29) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨Z2665,Z6731,Z2665,Z2665⟩,⟨(R (R Z4069 u14 14) u32 32),Z7624,(R (R Z4069 u14 14) u32 32),(R (R Z4069 u14 14) u32 32)⟩⟩,⟨⟨(R u12 Z765 12),Z5500,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1977,Z6184,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6884,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4554⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5007 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5648 u32 32) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,(R Z6412 u28 28),Z2233,Z2233⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5120 u32 32) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5814,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6576,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3775,(R (R Z7448 u28 28) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u12 Z547 12),(R Z5280 u22 22),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1799 100),Z6052,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2815 126),Z6757,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4155 u84 84),(R Z7822 u55 55),(R Z4155 u84 84),(R Z4155 u84 84)⟩⟩,⟨⟨Z859,(R (R Z5540 u29 29) u93 93),Z859,Z859⟩,⟨(R u71 Z2023 71),(R Z6230 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u127 127),(R Z6902 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5029 u14 14) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1189,Z5733,Z1189,Z1189⟩,⟨(R u12 Z2258 12),Z6450,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3564,(R Z7205 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z361 71),(R Z5152 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5841,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6628 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3827,Z7513,Z3827,Z3827⟩⟩,⟨⟨(R Z625 u29 29),(R Z5433 u32 32),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6104,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2911 116),(R Z6796 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4326⟩,⟨⟨Z921,(R (R (R Z5560 u29 29) u93 93) u109 109),Z921,Z921⟩,⟨Z2070,(R Z6294 u80 80),Z2070,Z2070⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6987,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩,(R (R Z4912 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4955 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5604 u32 32) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2151,(R Z6340 u80 80),Z2151,Z2151⟩,⟨Z3372,(R Z7078 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z287,(R (R Z5064 u22 22) u84 84),Z287,Z287⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5765 u109 109),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u126 Z2386 126),Z6500,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,Z7279,Z3649,Z3649⟩⟩,⟨⟨Z440,(R (R (R Z5208 u22 22) u29 29) u93 93),Z440,Z440⟩,⟨(R Z1734 u36 36),Z5980,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2633,(R Z6688 u55 55),Z2633,Z2633⟩,⟨Z3881,(R Z7588 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z719 7),Z5478,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1954,Z6154,Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6852,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z5627 u32 32) u109 109),Z1114,Z1114⟩,⟨Z2196,Z6382,Z2196,Z2196⟩,⟨Z3441,Z7099,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R Z5793 u109 109),Z1384,Z1384⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6544 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3733,(R Z7407 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5240 u22 22) u32 32),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1763,Z6014,Z1763,Z1763⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6737,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨(R (R Z4123 u22 22) u84 84),(R Z7693 u28 28),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6888,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5013 u14 14) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5712,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,⟨Z3517,Z7167,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z333 71),(R Z5138 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5820 u109 109),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2482,Z6586,Z2482,Z2482⟩,⟨Z3782,(R (R Z7467 u55 55) u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u12 Z553 12),(R Z5292 u22 22),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6062 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6764 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4178 u84 84),Z7843,(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5546 u29 29) u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z2052 u36 36),Z6244,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6933 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4666⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5034 u14 14) u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1207 u32 32),(R Z5739 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2271,Z6462,Z2271,Z2271⟩,⟨Z3572,(R Z7217 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5157 u84 84) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1672 1),Z5854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6638,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3831,(R Z7526 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5437 u32 32),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R Z2928 u128 128),Z6803,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4337 u109 109)⟩,⟨⟨Z935,(R (R (R Z5564 u29 29) u93 93) u109 109),Z935,Z935⟩,⟨(R u100 Z2075 100),(R Z6304 u80 80),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3317,Z7031,Z3317,Z3317⟩,(R (R Z4916 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4960 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5611 u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6352,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z291,(R (R (R Z5069 u22 22) u84 84) u117 117),Z291,Z291⟩,⟨Z1358,Z5771,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z6510,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3670,(R Z7291 u55 55),Z3670,Z3670⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u100 Z1741 100),Z5988,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2640 116),(R Z6700 u55 55),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3885,(R Z7592 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u7 Z725 7),Z5488,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1963,(R Z6166 u55 55),Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6862 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4442 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4982 u14 14) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),(R Z5633 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z6392,Z2207,Z2207⟩,⟨Z3471,Z7104,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,Z5799,Z1391,Z1391⟩,⟨(R Z2452 u127 127),(R Z6552 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3739,(R Z7415 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z531,(R (R Z5244 u22 22) u32 32),Z531,Z531⟩,⟨(R Z1787 u36 36),(R Z6026 u55 55),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6744,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R (R Z4137 u32 32) u84 84),Z7727,(R (R Z4137 u32 32) u84 84),(R (R Z4137 u32 32) u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5515 u29 29) u32 32) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),Z6208,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4598⟩⟩,⟨⟨⟨Z87,(R Z5018 u14 14),Z87,Z87⟩,⟨(R u71 Z1167 71),(R Z5717 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z6430,Z2243,Z2243⟩,⟨Z3524,(R Z7191 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z337 7),(R Z5142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5825 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6602,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3787,(R Z7483 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5418 u29 29) u32 32) u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6074,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2876 u127 127),(R Z6782 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4201 u22 22) u32 32)⟩,⟨⟨Z909,(R (R (R Z5551 u29 29) u93 93) u109 109),Z909,Z909⟩,⟨(R u100 Z2057 100),Z6260,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u116 Z3117 116),(R Z6940 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5042 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5744,Z1222,Z1222⟩,⟨(R u100 Z2279 100),Z6470,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3610,Z7234,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),(R Z5163 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),Z5956,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z6652 u55 55),Z2570,Z2570⟩,⟨Z3854,Z7542,Z3854,Z3854⟩⟩,⟨⟨Z696,Z5458,Z696,Z696⟩,⟨Z1894,Z6124,Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6815,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4358⟩,⟨⟨Z942,(R (R Z5569 u29 29) u93 93),Z942,Z942⟩,⟨(R u57 Z2089 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7042,Z3326,Z3326⟩,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4930 u14 14) u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5575 u29 29) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2099 57),(R Z6324 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5048 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),Z5754,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2306,Z6482,Z2306,Z2306⟩,⟨Z3633,(R Z7252 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z418 65),(R Z5176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),Z5966,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),Z6664,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3862,Z7558,Z3862,Z3862⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5467,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6136,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6835,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5618 u32 32),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2183,Z6366,Z2183,Z2183⟩,⟨Z3388,Z7090,Z3388,Z3388⟩⟩,⟨⟨Z296,(R Z5093 u84 84),Z296,Z296⟩,⟨Z1370,(R Z5779 u117 117),Z1370,Z1370⟩,⟨(R u63 Z2407 63),Z6522,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3707,Z7367,Z3707,Z3707⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5230 u22 22) u29 29) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1752 100),Z5998,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2649 116),Z6726,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4062 u14 14),Z7609,(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5495 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6878,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4462 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4989 u14 14) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5640 u32 32),Z1129,Z1129⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5117 u32 32) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5807 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,(R (R Z6568 u28 28) u55 55),Z2463,Z2463⟩,⟨Z3760,(R Z7440 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5277 u22 22) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u100 Z1794 100),Z6040,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6751,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4150 u84 84),(R Z7763 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5532 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),Z6220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6897,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5024 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5726 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2252 12),Z6440,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3550,(R Z7199 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5149 u84 84) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5838,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6618,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,Z7501,Z3806,Z3806⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z5427 u29 29) u93 93) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6098 u55 55),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6790 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4318 u32 32)⟩,⟨⟨(R Z915 u90 90),(R (R Z5556 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z2067 100),Z6280,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4908 u14 14) u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4934 u14 14) u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5584 u29 29) u93 93),Z973,Z973⟩,⟨(R u121 Z2123 121),(R Z6334 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R Z7071 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1276 121),Z5759,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6494 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3644,Z7268,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5183 u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1720,Z5974,Z1720,Z1720⟩,⟨Z2611,Z6678,Z2611,Z2611⟩,⟨Z3868,(R Z7578 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z713 7),(R Z5473 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z6844 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z5622 u32 32),Z1106,Z1106⟩,⟨Z2188,Z6376,Z2188,Z2188⟩,⟨Z3428,Z7096,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z5098 u84 84) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1375,Z5786,Z1375,Z1375⟩,⟨Z2423,(R Z6536 u28 28),Z2423,Z2423⟩,⟨Z3716,(R Z7403 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5237 u22 22) u32 32),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1756,Z6008,Z1756,Z1756⟩,⟨(R u116 Z2693 116),(R Z6733 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R (R Z4070 u14 14) u32 32),Z7627,(R (R Z4070 u14 14) u32 32),(R (R Z4070 u14 14) u32 32)⟩⟩,⟨⟨(R u12 Z776 12),Z5501,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u7 Z1981 7),Z6188,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5008 u14 14) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5708,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5121 u32 32) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5817 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6580,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3776,(R (R Z7449 u28 28) u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u12 Z548 12),(R Z5282 u22 22),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨(R u126 Z2816 126),Z6759,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4162 u84 84),(R Z7829 u55 55),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z864,(R (R Z5542 u29 29) u93 93),Z864,Z864⟩,⟨Z2024,(R Z6232 u55 55),Z2024,Z2024⟩,⟨Z3071,Z6913,Z3071,Z3071⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5031 u14 14) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5735,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u12 Z2261 12),Z6452,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3568,Z7211,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5153 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1659,(R Z5843 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6632,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3828,Z7515,Z3828,Z3828⟩⟩,⟨⟨(R Z646 u93 93),(R Z5434 u32 32),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1866 100),Z6108,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2914,Z6798,Z2914,Z2914⟩,Z4328⟩,⟨⟨Z924,(R (R (R Z5561 u29 29) u93 93) u109 109),Z924,Z924⟩,⟨Z2072,(R Z6296 u80 80),Z2072,Z2072⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6989,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,(R (R (R Z4913 u14 14) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4956 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5606 u32 32),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6346 u55 55) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,(R Z7079 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z288,(R (R (R Z5065 u22 22) u84 84) u109 109),Z288,Z288⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5766 u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2388 126),Z6502,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,Z7283,Z3651,Z3651⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5216 u22 22),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R Z1735 u36 36),Z5982,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6690,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3882,(R Z7589 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R u7 Z720 7),Z5479,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1955,Z6156,Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z6857,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4976 u14 14) u29 29) u93 93),Z35,Z35⟩,⟨Z1115,(R (R Z5629 u32 32) u109 109),Z1115,Z1115⟩,⟨Z2197,Z6384,Z2197,Z2197⟩,⟨Z3443,Z7100,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5106 u29 29) u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z5794 u109 109),Z1388,Z1388⟩,⟨(R Z2449 u109 109),(R Z6546 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3735,(R Z7408 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5241 u22 22) u32 32),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6738 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨(R Z4129 u84 84),Z7709,(R Z4129 u84 84),(R Z4129 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z6196 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6889,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5015 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5713 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2240,Z6424,Z2240,Z2240⟩,⟨Z3519,Z7175,Z3519,Z3519⟩⟩,⟨⟨Z334,(R Z5139 u84 84),Z334,Z334⟩,⟨Z1584,(R Z5821 u109 109),Z1584,Z1584⟩,⟨Z2485,Z6588,Z2485,Z2485⟩,⟨Z3783,(R Z7475 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u12 Z555 12),(R Z5296 u22 22),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1848 100),(R Z6064 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6769 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4182 u84 84),(R Z7847 u55 55),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z2053 u36 36),Z6248,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4674⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5036 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5740,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u100 Z2273 100),Z6464,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3575,Z7220,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z370 71),(R Z5158 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1675 1),(R Z5857 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6642,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,(R Z7527 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5454,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1885,Z6116,Z1885,Z1885⟩,⟨(R u57 Z2939 57),(R Z6808 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4342⟩,⟨⟨Z938,(R (R Z5566 u29 29) u93 93),Z938,Z938⟩,⟨Z2080,(R Z6306 u80 80),Z2080,Z2080⟩,⟨Z3318,(R Z7038 u80 80),Z3318,Z3318⟩,(R (R (R Z4917 u14 14) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4961 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5612 u32 32),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2166,Z6354,Z2166,Z2166⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩,⟨⟨Z292,(R (R Z5071 u22 22) u84 84),Z292,Z292⟩,⟨(R Z1363 u28 28),Z5772,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,(R Z7294 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1743,(R Z5990 u28 28),Z1743,Z1743⟩,⟨(R u116 Z2643 116),(R Z6708 u55 55),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z3903 u84 84),(R Z7593 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u71 Z742 71),Z5489,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1966,(R Z6168 u55 55),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z6865,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4446 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),(R (R Z5634 u32 32) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R Z6398 u55 55),Z2212,Z2212⟩,⟨Z3472,(R Z7118 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,Z5800,Z1392,Z1392⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6554 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3754,(R Z7417 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z535,(R (R Z5245 u22 22) u32 32),Z535,Z535⟩,⟨(R Z1788 u36 36),(R Z6028 u55 55),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2738,Z6745,Z2738,Z2738⟩,⟨(R (R Z4138 u32 32) u84 84),(R Z7751 u28 28),(R (R Z4138 u32 32) u84 84),(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5516 u29 29) u32 32) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),Z6212,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4602⟩⟩,⟨⟨⟨Z88,(R Z5019 u14 14),Z88,Z88⟩,⟨(R u71 Z1169 71),Z5718,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6432,Z2245,Z2245⟩,⟨Z3545,(R (R Z7192 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z338 7),(R Z5143 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5826 u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6604,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3789,(R Z7491 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5420 u29 29) u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6076,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6783 u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5552 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2059,Z6264,Z2059,Z2059⟩,⟨(R Z3120 u128 128),(R Z6941 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5043 u14 14) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1223,(R Z5747 u117 117),Z1223,Z1223⟩,⟨Z2280,Z6472,Z2280,Z2280⟩,⟨Z3611,Z7241,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5165 u84 84) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z5958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6654,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3858,Z7543,Z3858,Z3858⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5459,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1919 u109 109),Z6126,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),(R Z6817 u55 55),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4362⟩,⟨⟨Z943,(R (R Z5570 u29 29) u93 93),Z943,Z943⟩,⟨(R u57 Z2091 57),(R Z6314 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4931 u14 14) u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5579 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2112 121),(R Z6328 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5051 u14 14) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1233 u84 84),Z5755,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2310,Z6484,Z2310,Z2310⟩,⟨Z3635,(R Z7253 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z421 65),(R Z5178 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),Z5968,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z6670 u55 55),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3863,Z7561,Z3863,Z3863⟩⟩,⟨⟨Z705,Z5468,Z705,Z705⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z6840 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4386 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5619 u32 32),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2185,Z6368,Z2185,Z2185⟩,⟨Z3390,Z7091,Z3390,Z3390⟩⟩,⟨⟨Z298,(R (R Z5094 u84 84) u109 109),Z298,Z298⟩,⟨Z1372,Z5780,Z1372,Z1372⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3708,(R Z7398 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1753 100),Z6002,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2657,Z6727,Z2657,Z2657⟩,⟨(R (R (R Z4066 u14 14) u29 29) u93 93),Z7614,(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩,⟨⟨(R u71 Z751 71),Z5496,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6880 u55 55),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5005 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R Z5641 u32 32),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z6408,Z2224,Z2224⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5118 u32 32) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5808,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2472,Z6570,Z2472,Z2472⟩,⟨Z3762,(R (R Z7445 u28 28) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R Z544 u76 76),(R Z5278 u22 22),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u100 Z1796 100),(R Z6044 u80 80),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2812 126),Z6753,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4153 u84 84),Z7800,(R Z4153 u84 84),(R Z4153 u84 84)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5536 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),Z6222,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5025 u14 14) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1177,(R Z5727 u109 109),Z1177,Z1177⟩,⟨Z2254,(R Z6446 u55 55),Z2254,Z2254⟩,⟨Z3551,Z7202,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z343 7),(R Z5150 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5839 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6620,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,Z7503,Z3823,Z3823⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5428 u29 29) u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1862 100),(R Z6100 u55 55),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2905 116),Z6793,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4319 u32 32)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5557 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z2068 100),Z6284,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z3207 126),Z6967,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4910 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4935 u14 14) u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5601 u32 32),Z976,Z976⟩,⟨(R u121 Z2125 121),(R Z6336 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R (R Z7072 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1277 121),(R Z5762 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6496 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3645,Z7269,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5188 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1729,Z5976,Z1729,Z1729⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3875,Z7581,Z3875,Z3875⟩⟩,⟨⟨(R u7 Z714 7),Z5475,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6845 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5625 u32 32) u109 109),Z1108,Z1108⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,(R Z5790 u109 109),Z1378,Z1378⟩,⟨Z2432,(R Z6538 u28 28),Z2432,Z2432⟩,⟨Z3719,(R Z7404 u80 80),Z3719,Z3719⟩⟩,⟨⟨Z493,(R (R Z5238 u22 22) u32 32),Z493,Z493⟩,⟨Z1757,Z6010,Z1757,Z1757⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6734,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨(R Z4082 u14 14),(R Z7631 u55 55),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5503 u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1984 7),Z6190,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z6886 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5010 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5710,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨Z3509,Z7159,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5122 u32 32) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R Z5818 u109 109),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6582,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3778,(R (R Z7450 u28 28) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5286 u22 22) u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1845 100),Z6058,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2818 126),Z6760,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4166 u84 84),(R Z7831 u55 55),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨Z868,(R (R (R Z5543 u29 29) u93 93) u109 109),Z868,Z868⟩,⟨Z2030,(R Z6236 u80 80),Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6914,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5032 u14 14) u109 109) u117 117),Z141,Z141⟩,⟨(R Z1205 u22 22),Z5736,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2269,(R Z6456 u28 28),Z2269,Z2269⟩,⟨Z3569,Z7212,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z364 71),(R Z5154 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1663 1),Z5844,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6634,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,Z7517,Z3829,Z3829⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5435 u32 32) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1871,(R Z6110 u80 80),Z1871,Z1871⟩,⟨(R u116 Z2917 116),Z6799,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4330⟩,⟨⟨Z926,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z926,Z926⟩,⟨(R u100 Z2073 100),(R Z6298 u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7019,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4914 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4957 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5608 u32 32),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6348 u55 55) u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨Z289,(R (R Z5066 u22 22) u84 84),Z289,Z289⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5768,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z6506,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,Z7287,Z3661,Z3661⟩⟩,⟨⟨(R u26 Z450 26),(R Z5219 u22 22),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1736 u36 36),Z5984,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6692,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3883,(R Z7590 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u7 Z722 7),(R Z5482 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6858,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4434 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R (R Z5630 u32 32) u109 109),Z1118,Z1118⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨Z3446,Z7102,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,Z5796,Z1389,Z1389⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6548 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3737,(R Z7412 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5242 u22 22) u32 32),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1779,Z6018,Z1779,Z1779⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6739,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨(R Z4130 u84 84),Z7715,(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z6200,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6890,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5016 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5714,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨Z3521,(R Z7188 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5140 u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1585,(R Z5823 u109 109),Z1585,Z1585⟩,⟨(R Z2501 u128 128),Z6592,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3784,(R Z7476 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u12 Z557 12),(R Z5301 u22 22),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1849 100),Z6066,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2874 u117 117),(R Z6779 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4194 u22 22),(R Z7850 u55 55),(R Z4194 u22 22),(R Z4194 u22 22)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5548 u29 29) u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2054,Z6252,Z2054,Z2054⟩,⟨(R u116 Z3105 116),(R Z6938 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4682⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5037 u14 14),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1210,Z5741,Z1210,Z1210⟩,⟨Z2274,Z6466,Z2274,Z2274⟩,⟨Z3579,Z7223,Z3579,Z3579⟩⟩,⟨⟨(R Z386 u80 80),(R Z5159 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5858 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6644,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3835,(R Z7528 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z683,Z5455,Z683,Z683⟩,⟨Z1888,Z6118,Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6811,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4346⟩,⟨⟨Z940,(R (R Z5567 u29 29) u93 93),Z940,Z940⟩,⟨Z2083,(R Z6308 u80 80),Z2083,Z2083⟩,⟨Z3319,Z7039,Z3319,Z3319⟩,(R (R Z4918 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4962 u14 14) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),(R (R Z5613 u32 32) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩,⟨⟨Z293,(R (R (R Z5088 u29 29) u84 84) u93 93),Z293,Z293⟩,⟨(R Z1364 u28 28),Z5774,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z6514,Z2401,Z2401⟩,⟨Z3690,(R (R Z7297 u28 28) u80 80),Z3690,Z3690⟩⟩,⟨⟨Z473,(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),Z473,Z473⟩,⟨Z1746,(R Z5992 u28 28),Z1746,Z1746⟩,⟨(R u116 Z2644 116),Z6713,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3967,(R Z7594 u28 28),Z3967,Z3967⟩⟩,⟨⟨(R u71 Z745 71),(R Z5490 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1971,Z6172,Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z6866,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u14 14) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),(R Z5636 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2219,(R Z6400 u55 55),Z2219,Z2219⟩,⟨Z3475,Z7125,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,Z5802,Z1393,Z1393⟩,⟨Z2454,(R Z6558 u28 28),Z2454,Z2454⟩,⟨Z3756,(R Z7418 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z538,(R Z5270 u22 22),Z538,Z538⟩,⟨(R Z1789 u36 36),Z6030,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6748,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨(R Z4145 u84 84),(R Z7754 u28 28),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),Z6214,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5021 u14 14) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5719,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2246 12),Z6434,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3546,(R Z7195 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z339 7),(R Z5145 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5828 u109 109) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6610,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3801,Z7494,Z3801,Z3801⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5422 u29 29) u93 93),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6082,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2878,(R Z6786 u80 80),Z2878,Z2878⟩,(R Z4230 u22 22)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5553 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z2061 100),Z6268,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3197 126),(R Z6942 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5044 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨(R u100 Z2282 100),Z6476,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3613,Z7244,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5166 u84 84) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1698 65),Z5960,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6656,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3859,Z7548,Z3859,Z3859⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5460 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1920 u117 117),Z6128,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),Z6826,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩,⟨⟨Z954,(R (R Z5572 u29 29) u93 93),Z954,Z954⟩,⟨(R u57 Z2093 57),(R Z6316 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3335,Z7048,Z3335,Z3335⟩,(R (R Z4926 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4932 u14 14) u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2117 121),(R Z6330 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7068 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z247,(R (R Z5052 u14 14) u117 117),Z247,Z247⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5756,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6490 u55 55),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3641,(R Z7254 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z422 65),(R Z5180 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1706,(R Z5970 u80 80),Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z6672 u55 55),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3864,(R Z7563 u55 55),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z707 7),(R Z5469 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z6842 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4390 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5620 u32 32),Z1103,Z1103⟩,⟨Z2186,Z6370,Z2186,Z2186⟩,⟨Z3425,Z7092,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z304 7),(R Z5096 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1373,(R Z5783 u117 117),Z1373,Z1373⟩,⟨(R u63 Z2415 63),(R Z6530 u55 55),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3710,(R Z7400 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5232 u22 22) u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),Z6004,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2658,Z6728,Z2658,Z2658⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),Z7623,(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩,⟨⟨(R Z754 u80 80),(R Z5499 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1976,Z6182,Z1976,Z1976⟩,⟨Z3018,(R Z6882 u55 55),Z3018,Z3018⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5006 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5643 u32 32) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2225,(R Z6410 u28 28),Z2225,Z2225⟩,⟨Z3503,Z7148,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5809,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6574,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3763,(R (R Z7446 u28 28) u80 80),Z3763,Z3763⟩⟩,⟨⟨Z545,(R Z5279 u22 22),Z545,Z545⟩,⟨(R u100 Z1797 100),Z6050,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2813 126),(R Z6754 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4154 u84 84),Z7812,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),Z6224,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),(R Z6900 u55 55),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5026 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R (R Z5728 u109 109) u117 117),Z1182,Z1182⟩,⟨(R u12 Z2255 12),(R Z6448 u55 55),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z344 7),(R Z5151 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5840,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2516 57),(R Z6626 u55 55),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3826,(R Z7512 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5432 u32 32),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6102,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2910 116),Z6795,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4325⟩,⟨⟨Z917,(R (R (R Z5559 u29 29) u93 93) u109 109),Z917,Z917⟩,⟨(R u100 Z2069 100),(R Z6292 u55 55),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6968,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4911 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5602 u32 32),Z982,Z982⟩,⟨Z2136,(R Z6338 u80 80),Z2136,Z2136⟩,⟨Z3359,(R Z7077 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z5063 u22 22) u84 84),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5763 u109 109),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R Z2321 u61 61),Z6498,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3647,(R Z7271 u55 55),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z431 65),(R Z5190 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1732,Z5978,Z1732,Z1732⟩,⟨Z2629,(R Z6686 u55 55),Z2629,Z2629⟩,⟨Z3880,Z7584,Z3880,Z3880⟩⟩,⟨⟨(R u7 Z716 7),Z5476,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1951,Z6152,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R (R Z6847 u28 28) u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,(R (R Z5626 u32 32) u109 109),Z1112,Z1112⟩,⟨Z2194,Z6380,Z2194,Z2194⟩,⟨Z3437,Z7098,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,(R Z5791 u109 109),Z1379,Z1379⟩,⟨Z2434,(R Z6542 u28 28),Z2434,Z2434⟩,⟨Z3722,(R Z7406 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1758,Z6012,Z1758,Z1758⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6735,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨(R (R Z4092 u14 14) u109 109),Z7679,(R (R Z4092 u14 14) u109 109),(R (R Z4092 u14 14) u109 109)⟩⟩,⟨⟨Z811,(R (R (R Z5510 u29 29) u32 32) u93 93),Z811,Z811⟩,⟨(R u7 Z1986 7),Z6192,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5012 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5711,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨Z3512,Z7163,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5124 u32 32) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1571 63),(R (R Z5819 u109 109) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2481,Z6584,Z2481,Z2481⟩,⟨Z3780,(R Z7464 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1846 100),Z6060,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2821 u117 117),Z6761,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4170 u84 84),Z7837,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5544 u29 29) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2044,Z6240,Z2044,Z2044⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4662⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5033 u14 14) u109 109),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1206 u22 22) u32 32),Z5738,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u100 Z2270 100),Z6460,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3570,Z7216,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z366 71),(R Z5155 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1666 1),(R Z5847 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6636,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,Z7518,Z3830,Z3830⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5436 u32 32),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1873,(R Z6112 u80 80),Z1873,Z1873⟩,⟨(R u116 Z2923 116),Z6802,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4334⟩,⟨⟨Z932,(R (R (R Z5563 u29 29) u93 93) u109 109),Z932,Z932⟩,⟨(R u100 Z2074 100),(R Z6300 u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z7023,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩,(R (R Z4915 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4959 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5610 u32 32),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6350,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨Z290,(R (R Z5067 u22 22) u84 84),Z290,Z290⟩,⟨Z1341,(R Z5770 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2391 126),Z6508,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,(R Z7289 u55 55),Z3663,Z3663⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u100 Z1740 100),Z5986,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z6698 u55 55),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3884,(R Z7591 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u7 Z723 7),(R Z5485 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1960,Z6160,Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z6860,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4438 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4981 u14 14) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,(R Z5632 u32 32),Z1121,Z1121⟩,⟨Z2200,Z6390,Z2200,Z2200⟩,⟨Z3447,Z7103,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z5797,Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6550 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3738,(R (R Z7413 u28 28) u80 80),Z3738,Z3738⟩⟩,⟨⟨Z519,(R (R (R Z5243 u22 22) u32 32) u117 117),Z519,Z519⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6743,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨(R (R (R Z4134 u29 29) u84 84) u93 93),Z7724,(R (R (R Z4134 u29 29) u84 84) u93 93),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5514 u29 29) u32 32) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z6202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z6891 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5017 u14 14) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨Z3522,(R Z7189 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z336 7),(R Z5141 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5824 u109 109) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6600 u55 55),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3786,(R Z7479 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5303 u22 22) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6068,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6780 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨Z897,(R (R Z5549 u29 29) u93 93),Z897,Z897⟩,⟨(R Z2055 u36 36),(R Z6256 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z3106 116),(R Z6939 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5038 u14 14) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,(R Z5743 u117 117),Z1212,Z1212⟩,⟨(R u100 Z2276 100),Z6468,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3609,Z7224,Z3609,Z3609⟩⟩,⟨⟨Z387,(R Z5162 u84 84),Z387,Z387⟩,⟨(R u65 Z1692 65),Z5954,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6650 u55 55),Z2560,Z2560⟩,⟨Z3837,(R (R Z7530 u28 28) u55 55),Z3837,Z3837⟩⟩,⟨⟨Z687,(R Z5456 u109 109),Z687,Z687⟩,⟨Z1893,Z6120,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6814,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4348⟩,⟨⟨Z941,(R (R (R Z5568 u29 29) u93 93) u117 117),Z941,Z941⟩,⟨(R u57 Z2086 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7040,Z3322,Z3322⟩,(R (R Z4922 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4963 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R Z5615 u32 32),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2175,Z6360,Z2175,Z2175⟩,⟨Z3385,Z7088,Z3385,Z3385⟩⟩,⟨⟨Z294,(R Z5091 u84 84),Z294,Z294⟩,⟨(R Z1365 u28 28),Z5776,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z6516,Z2402,Z2402⟩,⟨Z3691,(R Z7322 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z484,(R (R (R Z5228 u22 22) u29 29) u93 93),Z484,Z484⟩,⟨(R u100 Z1749 100),Z5994,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2645 116),Z6723,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R (R Z4054 u14 14) u22 22),(R (R Z7596 u28 28) u55 55),(R (R Z4054 u14 14) u22 22),(R (R Z4054 u14 14) u22 22)⟩⟩,⟨⟨(R u71 Z746 71),Z5491,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1972,(R Z6174 u80 80),Z1972,Z1972⟩,⟨(R u121 Z2964 121),Z6869,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4454 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4985 u14 14) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R Z5638 u32 32),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2220,Z6402,Z2220,Z2220⟩,⟨Z3491,(R Z7132 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,Z5804,Z1427,Z1427⟩,⟨Z2459,(R Z6560 u28 28),Z2459,Z2459⟩,⟨Z3758,(R Z7419 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R Z540 u76 76),(R Z5271 u22 22),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1790 u36 36),Z6032,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6749 u80 80),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨(R Z4146 u84 84),(R Z7759 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5518 u29 29) u32 32) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z6216,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5022 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z5720,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6436,Z2248,Z2248⟩,⟨Z3547,(R Z7197 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z340 7),(R Z5146 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,(R Z5829 u109 109),Z1637,Z1637⟩,⟨Z2507,Z6612,Z2507,Z2507⟩,⟨Z3803,Z7497,Z3803,Z3803⟩⟩,⟨⟨Z599,(R (R (R Z5423 u29 29) u93 93) u109 109),Z599,Z599⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6084,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6788 u80 80),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,(R (R Z4313 u29 29) u93 93)⟩,⟨⟨(R Z913 u84 84),(R (R Z5554 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z2062 100),Z6272,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z3198 126),(R Z6943 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4906 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5045 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,Z5750,Z1228,Z1228⟩,⟨(R u100 Z2285 100),Z6478,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3620,Z7245,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z405 1),(R Z5172 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6658,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,Z7549,Z3860,Z3860⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5461,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6130 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6829 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨Z958,(R (R (R Z5573 u29 29) u93 93) u117 117),Z958,Z958⟩,⟨(R u57 Z2095 57),(R Z6318 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z7049,Z3337,Z3337⟩,(R (R Z4928 u14 14) u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31217 ok31217)
