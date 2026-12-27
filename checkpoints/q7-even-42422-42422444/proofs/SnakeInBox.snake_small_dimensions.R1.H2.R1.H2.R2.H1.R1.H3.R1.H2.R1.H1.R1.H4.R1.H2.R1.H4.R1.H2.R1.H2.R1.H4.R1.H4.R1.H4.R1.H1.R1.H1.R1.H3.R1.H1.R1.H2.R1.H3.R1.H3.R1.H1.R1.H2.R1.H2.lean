import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29597 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733704162213916) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 7527046286976412385308) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1080976068808933452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718415) (lf 7453151215494289850380) (lf 17114718415) (lf 17114718415))) (node (node (lf 13490135177) (lf 1026919680147488820) (lf 13490135177) (lf 13490135177)) (node (lf 11611234467) (lf 8855247897879028072492) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 90169080578056) (lf 6375989323) (lf 6375989323)) (node (lf 17249067233) (lf 1071957876316946452) (lf 17249067233) (lf 17249067233))) (node (node (lf 1812127763) (lf 112159246712908) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 981894682009731124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622395033) (lf 1103492969715548186) (lf 123709622395033) (lf 123709622395033)) (node (lf 3457325) (lf 972874287541518372) (lf 3457325) (lf 3457325))) (node (node (lf 14563877001) (lf 131950456012912) (lf 14563877001) (lf 14563877001)) (node (lf 140200686117047) (lf 105558888316992) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789637) (lf 134704671572042) (lf 15369789637) (lf 15369789637)) (node (lf 3457381) (lf 972891881472655422) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 85770967646236) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 810733702887145500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 125352379449428) (lf 14564270277) (lf 14564270277)) (node (lf 141303419363537) (lf 7305658327697637818380) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 81000834017446539126980612) (lf 119858982346806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 981894681472860204) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 82472767504396) (lf 44535523156041) (lf 44535523156041)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 8053751819) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 1080962874132299828) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690001999) (lf 114360215797796) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351))) (node (node (lf 1286173) (lf 7527046284777389129752) (lf 1286173) (lf 1286173)) (node (lf 12953575609) (lf 1026926276210622528) (lf 12953575609) (lf 12953575609)) (node (lf 9076870067985174806694) (lf 7674512142180183867400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408249) (lf 999917878088810570) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 119858310512647) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 918820091528314908) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698504387) (lf 125358956281956) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 891813890684928012) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 1035933476472012864) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 94566053740588) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 1103472078591655956) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293455) (lf 972874286601994262) (lf 3293455) (lf 3293455))) (node (node (lf 810731505810817156) (lf 131956026171504) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 8855464075059188760628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621381278) (lf 134704671309866) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408201) (lf 936849889374634032) (lf 3408201) (lf 3408201))) (node (node (lf 1302683) (lf 864774696976515096) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 109959216545864) (lf 15235342531) (lf 15235342531)) (node (lf 15235375275) (lf 7231871349203642138632) (lf 15235375275) (lf 15235375275)) (lf 9060384779))) (node (node (node (lf 319495) (lf 864790093561856052) (lf 319495) (lf 319495)) (node (lf 1515687) (lf 1035947771532460060) (lf 1515687) (lf 1515687)) (node (lf 112713566560397) (lf 139653412749414) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181868268) (lf 828753600833699860) (lf 17181868268) (lf 17181868268))) (node (node (lf 1140957193) (lf 1035937872303685643) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 139649520435244) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 134702523662358) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3391773) (lf 972891878788300822) (lf 3391773) (lf 3391773))) (node (node (lf 1253401) (lf 139653010219104) (lf 1253401) (lf 1253401)) (node (lf 12013887643) (lf 100063611879478) (lf 12013887643) (lf 12013887643)) (node (lf 17248821465) (lf 1769656) (lf 17248821465) (lf 17248821465)) (node (lf 3473749) (lf 936856486981271620) (lf 3473749) (lf 3473749))) (node (node (lf 10537345169) (lf 1080947480969510936) (lf 10537345169) (lf 10537345169)) (node (lf 125907840344261) (lf 1008918473160163404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999)) (lf 918817895927611416)))) (node (node (node (node (lf 286739) (lf 918820090991050763) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8053768276) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 6493929530858903093260) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 221195) (lf 1080962875676033076) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 819749695819005996) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 12349145096) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 972886381095862292) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161191059) (lf 14630838356) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1144024268595068980) (lf 12148170899) (lf 12148170899)) (node (lf 14564262040) (lf 1103473179177041956) (lf 14564262040) (lf 14564262040)) (node (lf 3211569) (lf 7305766427282834440228) (lf 3211569) (lf 3211569))) (node (node (lf 10404098780955983101962) (lf 17046757496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 1035933474257272896) (lf 12819292319) (lf 12819292319)) (node (lf 9003074083391570215076) (lf 14899937374) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 8191291225207982391364) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 810742499986800684) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 8855256896282189807644) (lf 15369281699) (lf 15369281699)) (node (lf 14564270217) (lf 131949449314388) (lf 14564270217) (lf 14564270217)) (node (lf 17248952529) (lf 6494019602851450667020) (lf 17248952529) (lf 17248952529))) (node (node (lf 112710479126669) (lf 100064618807350) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 918828887621337132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 1103475376589717516) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 972867689532129302) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 17046339595) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 1026919677798563892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576312102153994270) (lf 1103475378334548006) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3408193) (lf 7674737338654227218470) (lf 3408193) (lf 3408193))) (node (node (lf 156132597465100) (lf 7379508360984463310872) (lf 156132597465100) (lf 156132597465100)) (node (lf 17248559289) (lf 139650862612544) (lf 17248559289) (lf 17248559289)) (node (lf 1892553) (lf 6493929528659879837704) (lf 1892553) (lf 1892553)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 1008900880973791243) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1144026466007744540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 139654084640880) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 972885281047347212) (lf 2007221) (lf 2007221))) (node (node (lf 1695889) (lf 105561169854475) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1026940573351444524) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 96766955749396) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211543) (lf 1071957876451164182) (lf 3211543) (lf 3211543))) (node (node (lf 47830433718291) (lf 14630715403) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416639157) (lf 1080962874669400116) (lf 12416639157) (lf 12416639157)) (node (lf 23623114846) (lf 1103496269726875696) (lf 23623114846) (lf 23623114846)) (node (lf 3293515) (lf 7674737344151785357360) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 981894680130682904) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 139652608098376) (lf 1613893) (lf 1613893)) (node (lf 129757540335786) (lf 8191102041038283653128) (lf 129757540335786) (lf 129757540335786)) (lf 131950455947275))) (node (node (node (lf 1368199) (lf 918833289090400308) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 1008892086491807772) (lf 1515685) (lf 1515685)) (node (lf 130305886822541) (lf 16443031590) (lf 130305886822541) (lf 130305886822541)) (node (lf 141304358887615) (lf 972868788909555732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957257) (lf 139651399606344) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 8855256909476329340980) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 107762206408726) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 7453232287984164061210) (lf 3522845) (lf 3522845))) (node (node (lf 153933305774088) (lf 1080989262411497483) (lf 153933305774088) (lf 153933305774088)) (node (lf 11946770586) (lf 8855473083357955145782) (lf 11946770586) (lf 11946770586)) (node (lf 15369789635) (lf 14497071166) (lf 15369789635) (lf 15369789635)) (node (lf 3244383) (lf 936857586492899398) (lf 3244383) (lf 3244383))) (node (node (lf 15100780689) (lf 119856968957976) (lf 15100780689) (lf 15100780689)) (node (lf 918844288368394372) (lf 112158239785036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13503521126143398363182) (lf 972881982243979272) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 119856969080856)))) (node (node (node (node (lf 1138821) (lf 85770967367708) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 774704905868115996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 131956025983060) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713584) (lf 7453160222693544607756) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1269899) (lf 98964099989515) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 7527136367765052981292) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 111059801817096) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 999917874464931860) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 125353386082388) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8412634130898297126964) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 134702523777060) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 972891879727824932) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 7526974227183351070744) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 119859653034048) (lf 140200551833775) (lf 140200551833775)) (node (lf 196819964190758) (lf 828739306377019400) (lf 196819964190758) (lf 196819964190758)) (node (lf 3309935) (lf 972888583474593862) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 918828891043889196) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 981890282352541724) (lf 11611185285) (lf 11611185285)) (node (lf 1486229663507824650) (lf 1080987063388209238) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 2023669) (lf 7674611223571009454092) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 105562176651328) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 918828890037256236) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 12349177868) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178765) (lf 972868789043773462) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626131) (lf 126452897726550) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 1035947773143072820) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 1103496269055787046) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522881) (lf 8191291208715307974694) (lf 3522881) (lf 3522881))) (node (node (lf 10537312397) (lf 8264952076524132401176) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 918844283200045128) (lf 5033730115) (lf 5033730115)) (node (lf 131956832239816) (lf 7674521149379438624776) (lf 131956832239816) (lf 131956832239816)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1080958477629521964) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 1035913683047972892) (lf 12282290339) (lf 12282290339)) (node (lf 12248998395249496195084) (lf 8855473106447699329120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139654554501302) (lf 972891878117212172) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 1302663) (lf 109960223162440) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 139652607868972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 1103490770289606676) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326231) (lf 7453367393773962166294) (lf 3326231) (lf 3326231))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 864791189650931766) (lf 12416639129) (lf 12416639129)) (node (lf 123710025179345) (lf 12752191550) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490125) (lf 999917876343980080) (lf 3490125) (lf 3490125))) (node (node (lf 14966579351) (lf 981896879153971224) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1026930674257133640) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941709) (lf 7231916385199915925512) (lf 1941709) (lf 1941709)) (lf 702645114081869848))) (node (node (node (lf 9739988966106397196292) (lf 98961684070411) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515657) (lf 1035913684256079900) (lf 1515657) (lf 1515657)) (node (lf 1062962225558880396) (lf 16443228222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140204310257855) (lf 7231916391796985692180) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456909) (lf 112159514853452) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 864790090139303988) (lf 16174686381) (lf 16174686381)) (node (lf 22817710100) (lf 14496743446) (lf 22817710100) (lf 22817710100)) (node (lf 3211559) (lf 891813891624452122) (lf 3211559) (lf 3211559))) (node (node (lf 12416393367) (lf 139653278367755) (lf 12416393367) (lf 12416393367)) (node (lf 35738356211743) (lf 981894682815037504) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 1103496271069052996) (lf 15504007331) (lf 15504007331)) (node (lf 3375457) (lf 936859785516154954) (lf 3375457) (lf 3375457))) (node (node (lf 15101075609) (lf 8855464059666025971736) (lf 15101075609) (lf 15101075609)) (node (lf 1026932878649892996) (lf 1080983771027472460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175194319) (lf 972885280778911752) (lf 16175194319) (lf 16175194319)) (lf 1035911486239457304)))) (node (node (node (node (lf 1138823) (lf 1026906483658555403) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 8264952078723155656732) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013063) (lf 1080987063388209236) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192107185) (lf 7453178237092054122508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42333143965709) (lf 139650057461812) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351106279510409228) (lf 1144019870011621420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1103503963624030216) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 7305604289999667413014) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 126450682986507) (lf 29139004465171) (lf 29139004465171)) (node (lf 20669964308) (lf 119858847711284) (lf 20669964308) (lf 20669964308)) (node (lf 122060489179290) (lf 1103490771363348516) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869))) (node (node (lf 10671579283) (lf 8855139800492854706200) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 1080983770222166080) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577847527) (lf 972854494452875272) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 8781587036667273412678) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 94567060373548) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 8265042150715703230492) (lf 15369281669) (lf 15369281669)) (node (lf 14698520779) (lf 17046634582) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 119859653435456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1008900880974118956) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 114358605185036) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 8781415873493153955862) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626117) (lf 123159933149280) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091763) (lf 8412724202890844700724) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621479630) (lf 1103512761730449446) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162439) (lf 7674755355251759988778) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 810731503863889944) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1026930672914825288) (lf 14161584323) (lf 14161584323)) (node (lf 15906463915) (lf 7231862342004387381256) (lf 15906463915) (lf 15906463915)) (lf 94567060045835))) (node (node (node (lf 7231862348606289805445) (lf 94567329103916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 119857237114908) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082885) (lf 1080989262948466788) (lf 114912724082885) (lf 114912724082885)) (node (lf 3080313) (lf 7674521155976508391444) (lf 3080313) (lf 3080313))) (node (node (lf 1695903) (lf 1008916276754251848) (lf 1695903) (lf 1695903)) (node (lf 62126769446929) (lf 1026915281094344748) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178546321) (lf 14496727060) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162395) (lf 7674737329858134196246) (lf 3162395) (lf 3162395))) (node (node (lf 711652314142883974) (lf 1080987064931844192) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 8412634131997808754742) (lf 12953526425) (lf 12953526425)) (node (lf 15101321425) (lf 13289062470) (lf 15101321425) (lf 15101321425)) (node (lf 3342673) (lf 118760007991358) (lf 3342673) (lf 3342673))) (node (node (lf 15100797085) (lf 1144026465739309080) (lf 15100797085) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 1144046260170129480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177901) (lf 855785093397463048) (lf 16175177901) (lf 16175177901)) (lf 819738704125280280))) (node (node (node (lf 9740205143287027277830) (lf 119858848129076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1342096881098178570) (lf 810742496564248620) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 5436465223) (lf 81372987424776) (lf 5436465223) (lf 5436465223)) (node (lf 1153061708849987774) (lf 909828289731313684) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1712273) (lf 1026932874287022156) (lf 1712273) (lf 1712273)) (node (lf 12953460881) (lf 864790092555223092) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 1103473178505953306) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 8781559990880253329434) (lf 3195179) (lf 3195179))) (node (node (lf 12416393365) (lf 126451891093515) (lf 12416393365) (lf 12416393365)) (node (lf 12953575607) (lf 981896881838325824) (lf 12953575607) (lf 12953575607)) (node (lf 23891583044) (lf 1103496271203270726) (lf 23891583044) (lf 23891583044)) (node (lf 3514795) (lf 1071971072872398928) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880251736216) (lf 1144046256948903960) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98530627489893313900199942) (lf 1008918474770874444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735727) (lf 972891877848776712) (lf 140203907735727) (lf 140203907735727)) (lf 139648178380824))))) (node (node (node (node (node (lf 286725) (lf 864776899422322716) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 774704903452196892) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 139651667918924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 6051207673089068548108) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379382255801213173892) (lf 1026919677798285323) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417387) (lf 810742498980167724) (lf 1417387) (lf 1417387)) (node (lf 7449731147) (lf 1103473177297993736) (lf 7449731147) (lf 7449731147)) (node (lf 17249067201) (lf 7674701299961603538964) (lf 17249067201) (lf 17249067201))) (node (node (lf 10134659219) (lf 112158239719435) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 15034163400) (lf 111061009776666) (lf 15034163400) (lf 15034163400)) (node (lf 3506477) (lf 855785095276511268) (lf 3506477) (lf 3506477))) (node (node (lf 14564139161) (lf 131949449314315) (lf 14564139161) (lf 14564139161)) (node (lf 140200686117039) (lf 119859653017664) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676933) (lf 134704671621200) (lf 15906676933) (lf 15906676933)) (node (lf 3506533) (lf 972886384317087812) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 85769960259595) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1144013271868014620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 139653278367828) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363505) (lf 7674593209172499939340) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95117487743109) (lf 1008906381149601846) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 8855337969871575646252) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 1103466580496564236) (lf 62127843434569) (lf 62127843434569)) (node (lf 3547567) (lf 828752501456273430) (lf 3547567) (lf 3547567))) (node (node (lf 29138736029701) (lf 9329115220) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973625493) (lf 98964100251700) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 134704671260708) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 7305766428382346068006) (lf 3277119) (lf 3277119))) (node (node (lf 156132597514260) (lf 774702704428941336) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953575601) (lf 1144039662563393600) (lf 12953575601) (lf 12953575601)) (node (lf 15504023753) (lf 972858892499451912) (lf 15504023753) (lf 15504023753)) (node (lf 3424633) (lf 999917878491463760) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 119858311258156) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8412634117704157593628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 139653279334500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 909828289194442764) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 1035933474257109003) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 139649520140332) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 1103473178103300116) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223))) (node (node (lf 810733704834072708) (lf 131956025982987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1026919679140855860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144036915530023070) (lf 1103503965905731626) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457353) (lf 118759605272624) (lf 3457353) (lf 3457353))) (node (node (lf 1302679) (lf 8412580072309605793816) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 1008926176720977992) (lf 14161633475) (lf 14161633475)) (node (lf 130857723248842) (lf 7305658325498614562824) (lf 130857723248842) (lf 130857723248842)) (lf 9060401163))) (node (node (node (lf 581639) (lf 864790088797028363) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 119857237393436) (lf 1368201) (lf 1368201)) (node (lf 130306155323589) (lf 139654083838064) (lf 130306155323589) (lf 130306155323589)) (node (lf 141304358953199) (lf 7231871355800711905300) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3288473613) (lf 1080973870792310856) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 981884786404933684) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966672) (lf 12349259798) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3440925) (lf 8781587010278994346006) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 1035953267681312868) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752142506) (lf 119858982223926) (lf 12752142506) (lf 12752142506)) (node (lf 17248821457) (lf 134705074077790) (lf 17248821457) (lf 17248821457)) (node (lf 3490133) (lf 118760410644548) (lf 3490133) (lf 3490133))) (node (node (lf 12953297049) (lf 83570937462808) (lf 12953297049) (lf 12953297049)) (node (lf 112713432342661) (lf 1026932871938080844) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856897103) (lf 118759604944904) (lf 62129856897103) (lf 62129856897103)) (lf 83571944095768)))) (node (node (node (node (lf 548899) (lf 85770967351324) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 123159932829780) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 828744804203675660) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 1080962874132037643) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 981884785868062764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1103489669972656136) (lf 14027448523) (lf 14027448523)) (node (lf 1157564758318907584) (lf 8191246162823429537812) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10403111059) (lf 14630420491) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 918833285667848244) (lf 1499315) (lf 1499315)) (node (lf 123159866572952) (lf 1103475378200330276) (lf 123159866572952) (lf 123159866572952)) (node (lf 3244337) (lf 972885282657959972) (lf 3244337) (lf 3244337))) (node (node (lf 1270030489893355530) (lf 17046634507) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 17114325175) (lf 1080969471202066496) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 15973679214) (lf 1892455) (lf 1892455)) (node (lf 3162479) (lf 999917877686157380) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597603) (lf 810742494416699403) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 7379562406379015110684) (lf 125905692565667) (lf 125905692565667)) (node (lf 7969930299079227113608) (lf 139654083772500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248952497) (lf 828755799320117260) (lf 17248952497) (lf 17248952497))) (node (node (lf 112711552868493) (lf 100063611633675) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 981896880496148524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 1103478675124649996) (lf 53331750395921) (lf 53331750395921)) (node (lf 3260681) (lf 828753600967917590) (lf 3260681) (lf 3260681))) (node (node (lf 83417800140907063963435012) (lf 14630838358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 98964100268084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195727) (lf 12349390886) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440961) (lf 972886382303821862) (lf 3440961) (lf 3440961))) (node (node (lf 10537361557) (lf 7527082313574408159256) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 918844280784126024) (lf 17248559281) (lf 17248559281)) (node (lf 1974501) (lf 828744803935240200) (lf 1974501) (lf 1974501)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 1026915282100977708) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 119857237098524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 17047437432) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 7674737324360576057356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 139650862735424) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 1035947772606201900) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579145) (lf 134702523645972) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))) (node (node (lf 47830836387863) (lf 14630871160) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 1144046258827952180) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818512) (lf 114361021104176) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 972886382974910512) (lf 3391821) (lf 3391821))) (node (node (lf 12819095707) (lf 900803496411463704) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 8855446071655795523656) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857051963562) (lf 7231889363602151653384) (lf 130857051963562) (lf 130857051963562)) (lf 9060679691))) (node (node (node (lf 1630343) (lf 918833285130780683) (lf 1630343) (lf 1630343)) (node (lf 1351817) (lf 8855464061865049227292) (lf 1351817) (lf 1351817)) (node (lf 1062963875027697860) (lf 16443064362) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141304358756543) (lf 8191102047635353419796) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5436219409) (lf 139651399639112) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607919) (lf 819754096281436212) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 1103496267982045206) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 8191102050933888303130) (lf 3195173) (lf 3195173))) (node (node (lf 10268893333) (lf 125353386246244) (lf 10268893333) (lf 10268893333)) (node (lf 104465551409306) (lf 1080963974181027894) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789603) (lf 1103512763341062206) (lf 15369789603) (lf 15369789603)) (node (lf 3293535) (lf 118760544862278) (lf 3293535) (lf 3293535))) (node (node (lf 15101075613) (lf 139652607705112) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 139651667624012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1648378493358686254) (lf 7305793433487435923464) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 119857236639755) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1144008873821437980) (lf 1351717) (lf 1351717)) (node (lf 1477224663142154308) (lf 14630715476) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1657386792661942320) (lf 7674521151578461880332) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1400971) (lf 98965375615028) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458404) (lf 864785692092792876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 114358336749576) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 6125012669280108625942) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 125351037141003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8855355988668131672116) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 1103486373316771876) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 999917875538673700) (lf 3424565) (lf 3424565))) (node (node (lf 10537361555) (lf 981870490874511384) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833759) (lf 105561170034752) (lf 140200551833759) (lf 140200551833759)) (node (lf 196819494158374) (lf 7231754255613330292744) (lf 196819494158374) (lf 196819494158374)) (node (lf 3408241) (lf 8191264204709729747014) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 918828887084204043) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 8412580074508629049372) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 123153356161110) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 972870987395973132) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 105558753935371) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 1144026467081486380) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192721) (lf 1103486371706159116) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149))) (node (node (lf 86321931657349) (lf 131950455947350) (lf 86321931657349) (lf 86321931657349)) (node (lf 1396149973036613654) (lf 1080983769416859700) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 140202833862815) (lf 134704671277094) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 999917875672891430) (lf 3547567) (lf 3547567))) (node (node (lf 86321998758028) (lf 8412526029114077249560) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 1144026468960534600) (lf 5033746499) (lf 5033746499)) (node (lf 16040960227) (lf 972859992011096072) (lf 16040960227) (lf 16040960227)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1080958476085461003) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 1080949679992766492) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 1035951067651424352) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3080313) (lf 999917873928060940) (lf 3080313) (lf 3080313))) (node (node (lf 1433735) (lf 109960223178824) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 108861583835156) (lf 132505178579089) (lf 132505178579089)) (node (lf 3408153) (lf 7674728322658879438870) (lf 3408153) (lf 3408153))) (node (node (lf 84023517438318590189256710) (lf 1026943867054456843) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 864791192066850870) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490649) (lf 134703329247300) (lf 141302345490649) (lf 141302345490649)) (node (lf 3539277) (lf 1071975470382039088) (lf 3539277) (lf 3539277))) (node (node (lf 14966841503) (lf 8265060162915189489688) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 1144039663100264520) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941677) (lf 7305703361494888349704) (lf 1941677) (lf 1941677)) (lf 774702707851493400))) (node (node (node (lf 79791760533807327459983364) (lf 98965375320116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 1080949680529866780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062963875027648652) (lf 16443375696) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203773386943) (lf 8191147083631627206676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14026940557) (lf 112159246434380) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 981890283963154484) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681532436) (lf 1103512760656707606) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227943) (lf 8191210137324945391642) (lf 3227943) (lf 3227943))) (node (node (lf 14563877015) (lf 1080990363466727526) (lf 14563877015) (lf 14563877015)) (node (lf 1432179870104207390) (lf 8412616123096857378880) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1859779) (lf 114362363281476) (lf 1859779) (lf 1859779)) (node (lf 3408225) (lf 118760813297738) (lf 3408225) (lf 3408225))) (node (node (lf 15101075601) (lf 1026904285978066968) (lf 15101075601) (lf 15101075601)) (node (lf 56630151028807) (lf 119860458618956) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194287) (lf 7674737322161552801800) (lf 16175194287) (lf 16175194287)) (lf 1080947482513244184)))) (node (node (node (node (lf 1204359) (lf 1035913683047514123) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8412526031313100505116) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 123153356161108) (lf 14027399367) (lf 14027399367)) (node (lf 17248952559) (lf 972867688861040652) (lf 17248952559) (lf 17248952559))) (node (node (lf 42334217805837) (lf 864791193073483830) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 7527172396562072010796) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 122054918258696) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935))) (node (node (lf 46731190509587) (lf 131950455947348) (lf 46731190509587) (lf 46731190509587)) (node (lf 169328347742228) (lf 1008905279020630068) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410617757850) (lf 108862657576996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 891813892429758502) (lf 3359031) (lf 3359031))) (node (node (lf 14698143899) (lf 702645112806801432) (lf 14698143899) (lf 14698143899)) (node (lf 21475369022) (lf 119859653312576) (lf 21475369022) (lf 21475369022)) (node (lf 16040911047) (lf 828743704423596040) (lf 16040911047) (lf 16040911047)) (node (lf 3539313) (lf 999917877820375110) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483134469) (lf 94563637493771) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 8412616103305648078876) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 1026943874973335648) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023635) (lf 972874285930905612) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 119859652853771) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1026915279752036396) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 134704671064076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211535) (lf 828759098526138390) (lf 3211535) (lf 3211535))) (node (node (lf 6641530511650192507012) (lf 125358956118027) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 8855446060660679245876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 1103478677137915946) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227975) (lf 972891880130478122) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 1144013271599579160) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1080973869248577608) (lf 15235326147) (lf 15235326147)) (node (lf 16040878283) (lf 7674584199774221926408) (lf 16040878283) (lf 16040878283)) (lf 98965106622475))) (node (node (node (lf 1105927) (lf 139649520558124) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1080949679992782876) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323595) (lf 1144046262049177700) (lf 130306155323595) (lf 130306155323595)) (node (lf 2105589) (lf 972859992816402452) (lf 2105589) (lf 2105589))) (node (node (lf 1695919) (lf 1026930675263766600) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1144039661221216300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 1103472078725873686) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244315) (lf 972886381230080022) (lf 3244315) (lf 3244315))) (node (node (lf 819738705199775878) (lf 123154362990688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 864792845495992472) (lf 918834387595395126) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17248821471) (lf 134704134553680) (lf 17248821471) (lf 17248821471)) (node (lf 3375445) (lf 1071961177267748926) (lf 3375445) (lf 3375445))) (node (node (lf 12953313433) (lf 119856968663064) (lf 12953313433) (lf 12953313433)) (node (lf 97926681079912863791333380) (lf 139651399483464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 882806691161735176) (lf 15906676941) (lf 15906676941)) (lf 864774700399067160))) (node (node (node (lf 10268778629) (lf 119858847449099) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 981883686356418604) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1103464381204840456) (lf 6376005711) (lf 6376005711)) (node (lf 1153061708313116862) (lf 936849887495585812) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14027202705) (lf 1026932871938015243) (lf 14027202705) (lf 14027202705)) (node (lf 16174817457) (lf 1144019870548492340) (lf 16174817457) (lf 16174817457)) (node (lf 188022797295686) (lf 1103475377529241626) (lf 188022797295686) (lf 188022797295686)) (node (lf 3309867) (lf 828753601907441700) (lf 3309867) (lf 3309867))) (node (node (lf 14563877013) (lf 126453166309478) (lf 14563877013) (lf 14563877013)) (node (lf 12953575599) (lf 8412634137495366893632) (lf 12953575599) (lf 12953575599)) (node (lf 23891583012) (lf 114362497499206) (lf 23891583012) (lf 23891583012)) (node (lf 3539297) (lf 122060287705182) (lf 3539297) (lf 3539297))) (node (node (lf 1008911880251736208) (lf 139648178257944) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217785703672605851654) (lf 1026932873280389196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718439) (lf 999917873659625480) (lf 17114718439) (lf 17114718439)) (lf 774704906874748956))))) (node (node (node (node (node (lf 548869) (lf 864776894657298443) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 774704903586414620) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 14630436948) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 6124994649384040972300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1138699) (lf 1035926879402246196) (lf 1138699) (lf 1138699)) (node (lf 1433771) (lf 1144013272941756460) (lf 1433771) (lf 1433771)) (node (lf 6375989319) (lf 93467615510536) (lf 6375989319) (lf 6375989319)) (node (lf 17248952545) (lf 7305793440084505690132) (lf 17248952545) (lf 17248952545))) (node (node (lf 10403094675) (lf 112159515148364) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 8412616116499787612212) (lf 1482931) (lf 1482931)) (node (lf 123159866572952) (lf 14496776218) (lf 123159866572952) (lf 123159866572952)) (node (lf 3522861) (lf 936849888569327652) (lf 3522861) (lf 3522861))) (node (node (lf 7969822186296669536392) (lf 131950724448368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117023) (lf 1008911876090396736) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 14497218640) (lf 15906676901) (lf 15906676901)) (node (lf 3539301) (lf 8191246189211708604484) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 85771236081692) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 819740899725983772) (lf 11611185315) (lf 11611185315)) (node (lf 14564335817) (lf 1080990361923141716) (lf 14564335817) (lf 14564335817)) (node (lf 16175177937) (lf 972868788372684812) (lf 16175177937) (lf 16175177937))) (node (node (lf 112709673787525) (lf 1035927978913873974) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907620) (lf 900814491527741484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 1103472078054785036) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 17046339591) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 139650057011252) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393488019486) (lf 1103503965503078436) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309887) (lf 972885282792177702) (lf 3309887) (lf 3309887))) (node (node (lf 156132597514252) (lf 774702706844860440) (lf 156132597514252) (lf 156132597514252)) (node (lf 17248559295) (lf 1035933475465379904) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 6051207670890045292552) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 1071975472529522768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 119858310512651) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8855355975473992138780) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 126458467909734) (lf 1679437) (lf 1679437)) (node (lf 1108019663920054450) (lf 936849886958714892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302673) (lf 1080969472745799744) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 91269397528596) (lf 132505178595529) (lf 132505178595529)) (node (lf 3195157) (lf 936849887629803542) (lf 3195157) (lf 3195157))) (node (node (lf 810733705035423876) (lf 131956026204272) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653868811560468630) (lf 1144039661758087220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 134702523875376) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 7305766433879904206896) (lf 3162443) (lf 3162443))) (node (node (lf 1564831) (lf 864774699392434200) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 1080983770759037000) (lf 15235375299) (lf 15235375299)) (node (lf 130857723248810) (lf 7674593206973476683784) (lf 130857723248810) (lf 130857723248810)) (lf 125353386082315))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 139652607737884) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 16442785800) (lf 114912724033677) (lf 114912724033677)) (node (lf 141304358953151) (lf 7305658332095684329492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5435957261) (lf 109960223457352) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8264961099116549947444) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 104463671476246) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3473693) (lf 1071975468637208598) (lf 3473693) (lf 3473693))) (node (node (lf 153933305790484) (lf 1035953265466703883) (lf 153933305790484) (lf 153933305790484)) (node (lf 12752142490) (lf 8486511180285328752694) (lf 12752142490) (lf 12752142490)) (node (lf 1153045214564909264) (lf 14899675230) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3539285) (lf 1071964475802632260) (lf 3539285) (lf 3539285))) (node (node (lf 15100780697) (lf 139648177963032) (lf 15100780697) (lf 15100780697)) (node (lf 125907840311429) (lf 1035940071327039564) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856897071) (lf 999900281473581064) (lf 62129856897071) (lf 62129856897071)) (lf 83572212531224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767544340491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 125358956118100) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 7231799293808627335180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 1080962875944468532) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1103490769484300296) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 972891878654083092) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 123154362794068) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 981896881033019444) (lf 12282388643) (lf 12282388643)) (node (lf 123159866572952) (lf 1103478676735262756) (lf 123159866572952) (lf 123159866572952)) (node (lf 3309873) (lf 7674737337554715590692) (lf 3309873) (lf 3309873))) (node (node (lf 1270031589404983306) (lf 6346382606463792283672) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 17114325167) (lf 105561170018368) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 1103512765488545886) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 1071975471724216388) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 864785690750451723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 7527136358968959959068) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 17046634580) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 7305676342096147333132) (lf 16174948529) (lf 16174948529))) (node (node (lf 95118293049477) (lf 900825487650652224) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 96766418878476) (lf 62127843418129) (lf 62127843418129)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 86321931657363) (lf 123154362794070) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296204436) (lf 1008926175378800692) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202833862875) (lf 1103489671985922086) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473729) (lf 8191246172719034187814) (lf 3473729) (lf 3473729))) (node (node (lf 10537361549) (lf 810731501447970840) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119024) (lf 981896882375196744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876169) (lf 7231799291609604079624) (lf 1876169) (lf 1876169)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 1026915279751708683) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1008892084881096732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 1026943868396666976) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783927) (lf 972886380558991372) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 139650862153739) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1080983768879988780) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 12349243412) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277079) (lf 8191210135125922136086) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 17047437447) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526455) (lf 139650057306164) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 134704671359024) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440973) (lf 8191246178216592326704) (lf 3440973) (lf 3440973))) (node (node (lf 14966579355) (lf 1144024266716020760) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1008916275747618888) (lf 55531042021443) (lf 55531042021443)) (node (lf 1974509) (lf 7305676339897124077576) (lf 1974509) (lf 1974509)) (lf 702645113813434392))) (node (node (node (lf 40133852209157) (lf 918833289358835764) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515697) (lf 1026906485001322524) (lf 1515697) (lf 1515697)) (node (lf 936861435992506508) (lf 16443113520) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140204310388959) (lf 828755799856988180) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 9731940489) (lf 112159246417996) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 119860928987282) (lf 114359276273686) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227941) (lf 7453250302382673575962) (lf 3227941) (lf 3227941))) (node (node (lf 101715094462613) (lf 125352379449355) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 900825484228100160) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1103490773510832196) (lf 1892579) (lf 1892579)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 12953264273) (lf 8412724187497681911832) (lf 12953264273) (lf 12953264273)) (node (lf 1026930679425286276) (lf 112158239801420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 7453367386077380771848) (lf 16175194343) (lf 16175194343)) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 1008892087498440732) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 7527082315773431414812) (lf 29140078338083) (lf 29140078338083)) (node (lf 119310502125765) (lf 17047437396) (lf 119310502125765) (lf 119310502125765)) (node (lf 202317723467824) (lf 972859992279531532) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1663115) (lf 139650057429044) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 981890283426283564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 134704671031304) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 828747003898052630) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 125353654517844) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 918833288083767348) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 1103489671851704356) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473717) (lf 7305703377987562766374) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 8412417942723020161048) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588483047582) (lf 1026940574693621824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911075) (lf 7305541231908302716936) (lf 16040911075) (lf 16040911075)) (node (lf 3441009) (lf 972891882009526342) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 864776898415689756) (lf 12148056197) (lf 12148056197)) (node (lf 13893214411) (lf 125352379449430) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 8781415867995595816972) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 105562445086784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 94563772039212) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 111060070252556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301))) (node (node (lf 99516339658901) (lf 9060679766) (lf 99516339658901) (lf 99516339658901)) (node (lf 170428463505430) (lf 119858848006196) (lf 170428463505430) (lf 170428463505430)) (node (lf 140202699612367) (lf 14496874534) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178821) (lf 972874287944171562) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 8486313005409049673752) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 119860189888584) (lf 13356277955) (lf 13356277955)) (node (lf 16040960203) (lf 972862191034384392) (lf 16040960203) (lf 16040960203)) (lf 83571943604235))) (node (node (node (lf 13221666949) (lf 94567060668460) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 85769960718364) (lf 15503646887) (lf 15503646887)) (node (lf 1495237412451287052) (lf 1080987063925211232) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3080313) (lf 1071975467966119948) (lf 3080313) (lf 3080313))) (node (node (lf 1695879) (lf 119860190306376) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 8855446056262632734764) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1103496267847827476) (lf 132506252353737) (lf 132506252353737)) (node (lf 3490073) (lf 972885281718435862) (lf 3490073) (lf 3490073))) (node (node (lf 100615582834835) (lf 1035951068658057312) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 900819986804178998) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321433) (lf 13154844740) (lf 15101321433) (lf 15101321433)) (node (lf 3178833) (lf 891817192172601406) (lf 3178833) (lf 3178833))) (node (node (lf 10671595673) (lf 8412634115505134338072) (lf 10671595673) (lf 10671595673)) (node (lf 55531042086981) (lf 1035937873511891016) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177957) (lf 7674638242969750470664) (lf 16175177957) (lf 16175177957)) (lf 810731504870522904))) (node (node (node (lf 9740205138888510980100) (lf 98965106901044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 139648446693404) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 2007256) (lf 1695823) (lf 1695823)) (node (lf 1153061708850118878) (lf 882806691967041556) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1187977) (lf 119860458258443) (lf 1187977) (lf 1187977)) (node (lf 132504104607917) (lf 8265006135112823734324) (lf 132504104607917) (lf 132504104607917)) (node (lf 186922681532436) (lf 130851950936086) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 119309428007063) (lf 1080990361923141643) (lf 119309428007063) (lf 119309428007063)) (node (lf 1432179870104141854) (lf 900825486644019264) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1859747) (lf 134704671522884) (lf 1859747) (lf 1859747)) (node (lf 3440993) (lf 118761215950928) (lf 3440993) (lf 3440993))) (node (node (lf 864778000343957648) (lf 1144039659879039000) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 56630687899719) (lf 139652608131148) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735783) (lf 972886380290555912) (lf 140203907735783) (lf 140203907735783)) (lf 83571944390680)))) (node (node (node (node (lf 1335431) (lf 1080949681536499740) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 8486313007608072929308) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564270279) (lf 139653009899604) (lf 14564270279) (lf 14564270279)) (node (lf 16175194321) (lf 6272640659568023879692) (lf 16175194321) (lf 16175194321))) (node (node (lf 80999653353768227677749252) (lf 100064618512438) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 900814489111822380) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 81373255860236) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122323) (lf 131948912214027) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347742228) (lf 1026919677798547508) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 1103492970386636836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 936849888703545382) (lf 3424567) (lf 3424567))) (node (node (lf 14698111123) (lf 1144000077459849240) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028272) (lf 139652608032832) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 7231790284410349322248) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 1071975471858434118) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 94567328809004) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 900805695434719260) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198019) (lf 123159933026400) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 855785093665898508) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 1026926277217255488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1035922479140995116) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 14496661516) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244303) (lf 7305703369191469744150) (lf 3244303) (lf 3244303))) (node (node (lf 702645114753925252) (lf 126458468032614) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 1008905280631341108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621479582) (lf 96768432144426) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260743) (lf 882806693846089776) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 7379562404179991855128) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 109959216529480) (lf 13624729795) (lf 13624729795)) (node (lf 16040878251) (lf 972867688592605192) (lf 16040878251) (lf 16040878251)) (lf 100064618266635))) (node (node (node (lf 73735) (lf 139649519812619) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 85769960734748) (lf 1368229) (lf 1368229)) (node (lf 114912724082829) (lf 139653278531684) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105581) (lf 7305649324896429572116) (lf 2105581) (lf 2105581))) (node (node (lf 7600842271574581133446) (lf 1026930672914726923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1035922480349102124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966728) (lf 91269531746326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 819742003801809030) (lf 123153356161035) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819259547) (lf 1008906378532257846) (lf 12819259547) (lf 12819259547)) (node (lf 141302345441489) (lf 13960151120) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391829) (lf 891820490707484740) (lf 3391829) (lf 3391829))) (node (node (lf 15100797081) (lf 1026904284635758616) (lf 15100797081) (lf 15100797081)) (node (lf 112713432342723) (lf 112155958083660) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676909) (lf 891813890416492552) (lf 15906676909) (lf 15906676909)) (lf 864774695634010123))) (node (node (node (lf 13490004101) (lf 1008905281637974068) (lf 13490004101) (lf 13490004101)) (node (lf 11745468587) (lf 8264952087519248678956) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 82472499068936) (lf 7449747535) (lf 7449747535)) (node (lf 1148553160883421374) (lf 118759605043220) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1543675923) (lf 1035940071326973963) (lf 1543675923) (lf 1543675923)) (node (lf 16174686353) (lf 7527172400960118521908) (lf 16174686353) (lf 16174686353)) (node (lf 188022797295638) (lf 93468823470106) (lf 188022797295638) (lf 188022797295638)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789))) (node (node (lf 119309428007061) (lf 139653412872294) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 918839885153534016) (lf 12953575583) (lf 12953575583)) (node (lf 195719848296484) (lf 134704671539270) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 130856380727406) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880251703440) (lf 6641602571436743295004) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 113812943986883) (lf 1144039663368699980) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040911055) (lf 1071975467697684488) (lf 16040911055) (lf 16040911055)) (lf 774704900767711243))))) (node (node (node (node (node (lf 548875) (lf 900805696441352220) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 981879287236100124) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 131948912230484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 6272568601973985820684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106507) (lf 1035926877187244043) (lf 106507) (lf 106507)) (node (lf 1400995) (lf 7379517379178834346028) (lf 1400995) (lf 1400995)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 17248952513) (lf 7674737328758622568468) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013707411) (lf 9060401236) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 900818889574252596) (lf 12148170915) (lf 12148170915)) (node (lf 15034163352) (lf 1103503964831989786) (lf 15034163352) (lf 15034163352)) (node (lf 3178801) (lf 118759605174308) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 139654083960944) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1026926274868314176) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 134705074339934) (lf 15369543845) (lf 15369543845)) (node (lf 3359079) (lf 972891881875308612) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 139648446816284) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 8412535038512355262492) (lf 12148056227) (lf 12148056227)) (node (lf 14027399305) (lf 126451891093588) (lf 14027399305) (lf 14027399305)) (node (lf 16175177905) (lf 8191102043237306908684) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293082253) (lf 1080963975187660854) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 1144024268058198060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 1103473177566429196) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 17046757460) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 119858847727668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12913153249393488019486) (lf 1103512761596231716) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 7084360455804573614104) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526449) (lf 1080969471739166784) (lf 12953526449) (lf 12953526449)) (node (lf 1974503) (lf 6124994647185017716744) (lf 1974503) (lf 1974503)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 1008900883591462956) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 918820093944234012) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 131956026048624) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 118759604977676) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 105562176946240) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1008926174841929772) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 1103475377126588436) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162391) (lf 118759605059606) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 14630838392) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1035926878395613236) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818512) (lf 108863462883376) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244363) (lf 972885283463266352) (lf 3244363) (lf 3244363))) (node (node (lf 1826975) (lf 900803493995544600) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 119860190183496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857723052202) (lf 972868788104249352) (lf 130857723052202) (lf 130857723052202)) (lf 126452897726475))) (node (node (node (lf 1237127) (lf 900818886352863243) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 8412724189696705167388) (lf 1450149) (lf 1450149)) (node (lf 130306155323533) (lf 16443015204) (lf 130306155323533) (lf 130306155323533)) (node (lf 141304358887647) (lf 7674593213570546450452) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288473609) (lf 109959216431115) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 8412535051706494795828) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609772716176) (lf 1103489670912180246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490077) (lf 7305658335394219212826) (lf 3490077) (lf 3490077))) (node (node (lf 153933305790472) (lf 1080989263955099748) (lf 153933305790472) (lf 153933305790472)) (node (lf 12752076954) (lf 1008906380142968886) (lf 12752076954) (lf 12752076954)) (node (lf 1876195) (lf 1103496270666399806) (lf 1876195) (lf 1876195)) (node (lf 3359063) (lf 909835988728627270) (lf 3359063) (lf 3359063))) (node (node (lf 12953297041) (lf 1026940572009267224) (lf 12953297041) (lf 12953297041)) (node (lf 1026932878649893058) (lf 1080976068271833164) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13503521126143398363182) (lf 1071957875511640072) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 83571944112152)))) (node (node (node (node (lf 1106053) (lf 85771235786780) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 126458467762260) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723713616) (lf 7305586270103599759372) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155211) (lf 98965107179572) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 7379562415175108132908) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 108860778528776) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 8191291198819703324692) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 123151745449995) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8265060178308352278580) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 96768029491236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326257) (lf 972886382169604132) (lf 3326257) (lf 3326257))) (node (node (lf 10671595675) (lf 7084252369413516525592) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 139650862317632) (lf 17114325151) (lf 17114325151)) (node (lf 196819964190790) (lf 5534653800828964536328) (lf 196819964190790) (lf 196819964190790)) (node (lf 3285391) (lf 7674755370644922777670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 900814492534374444) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 864776895999770652) (lf 12148121765) (lf 12148121765)) (node (lf 12175202411205714526218) (lf 14630715478) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9445818464107209818288) (lf 7453250294686092181516) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 112710479093893) (lf 918839886160166976) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 8855355984270085161004) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 134702523580428) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190675) (lf 125353386082390) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 1026940573888315444) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 1103490771497566246) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506497) (lf 972891879862042662) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 981883685014241304) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 8265060189303468556360) (lf 4765294659) (lf 4765294659)) (node (lf 1974473) (lf 7305586267904576503816) (lf 1974473) (lf 1974473)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 1026906483659014172) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104516) (lf 1144039664710877280) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16577781943) (lf 972888579582279692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 918844284206678088) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 119858311135276) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 1103489670777962516) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293463) (lf 7305793441184017317910) (lf 3293463) (lf 3293463))) (node (node (lf 47832447049751) (lf 17047437323) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 7379562420672666271798) (lf 106115288719513) (lf 106115288719513)) (node (lf 23623114832) (lf 14496956464) (lf 23623114832) (lf 23623114832)) (node (lf 3457357) (lf 972891880533131312) (lf 3457357) (lf 3457357))) (node (node (lf 12819095703) (lf 918817892505059352) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1144037464076976200) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941733) (lf 828759097586614280) (lf 1941733) (lf 1941733)) (lf 702645106632753163))) (node (node (node (lf 40133852274697) (lf 98965106884660) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450121) (lf 1144039660147474460) (lf 1450121) (lf 1450121)) (node (lf 1062963875027697804) (lf 2007224) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140204310388927) (lf 828759098391920660) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187981) (lf 112155823800331) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 7527136372163099492404) (lf 11879686289) (lf 11879686289)) (node (lf 22817710148) (lf 134704671146006) (lf 22817710148) (lf 22817710148)) (node (lf 3162407) (lf 7453277323980437848090) (lf 3162407) (lf 3162407))) (node (node (lf 10268893321) (lf 125353654681700) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211759) (lf 900825484362317888) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 108864805060676) (lf 15504007363) (lf 15504007363)) (node (lf 3342687) (lf 1071965575314260038) (lf 3342687) (lf 3342687))) (node (node (lf 15100747921) (lf 8855446045267516456984) (lf 15100747921) (lf 15100747921)) (node (lf 1026932878448541828) (lf 1026940575498928204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114734831) (lf 7674728314962298044424) (lf 17114734831) (lf 17114734831)) (lf 1026904284635267083)))) (node (node (node (node (lf 1597573) (lf 1026906486007955484) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 981883685282676764) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490512069) (lf 1026943867054456916) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 8781325796003048243212) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 139650056749067) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 864785694508711980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 14496628744) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443))) (node (node (lf 46730922074131) (lf 126452897726548) (lf 46730922074131) (lf 46730922074131)) (node (lf 20669964324) (lf 1144026467618357300) (lf 20669964324) (lf 20669964324)) (node (lf 122060489244826) (lf 107763145932836) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506485) (lf 972874287675736102) (lf 3506485) (lf 3506485))) (node (node (lf 14698127515) (lf 8486204919017992585240) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 1035947773948379200) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 7674476113383164837896) (lf 15504007367) (lf 15504007367)) (node (lf 3457393) (lf 8191291226307494019142) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 94563637493767) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 981894680399118364) (lf 15369412773) (lf 15369412773)) (node (lf 13758980291) (lf 131949449314390) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 828759097855049740) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 105562176667712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 119858310840364) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 1103496267310956556) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293453) (lf 972870988067061782) (lf 3293453) (lf 3293453))) (node (node (lf 99516071190661) (lf 17046757462) (lf 99516071190661) (lf 99516071190661)) (node (lf 170427993604118) (lf 139652607934516) (lf 170427993604118) (lf 170427993604118)) (node (lf 140202699612319) (lf 1103503965637296166) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195205) (lf 891813892698193962) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 8855247886883911794712) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1008916274136907848) (lf 13624713411) (lf 13624713411)) (node (lf 16040960171) (lf 828752500516749320) (lf 16040960171) (lf 16040960171)) (lf 85770966892555))) (node (node (node (lf 13221798021) (lf 94566053412875) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 139648446398492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920055308) (lf 1035953266674679908) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3080313) (lf 828744804740546580) (lf 3080313) (lf 3080313))) (node (node (lf 1433759) (lf 119860190339144) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 1008900882584829996) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 114359142055956) (lf 123709085524113) (lf 123709085524113)) (node (lf 3522841) (lf 7453376400973216923670) (lf 3522841) (lf 3522841))) (node (node (lf 6715326495144419672198) (lf 1035951066443415563) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 900819989085880374) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 134703463465030) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 936853188446388286) (lf 3244369) (lf 3244369))) (node (node (lf 12953313437) (lf 8855355973274968883224) (lf 12953313437) (lf 12953313437)) (node (lf 55530505150469) (lf 1080973869785677896) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175177933) (lf 972874285662470152) (lf 16175177933) (lf 16175177933)) (lf 810731505138958360))) (node (node (node (lf 9740205143286557491204) (lf 119858847449095) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 7527082324569524437036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 1103463281693196296) (lf 5436465227) (lf 5436465227)) (node (lf 1153061708850118846) (lf 891813891221798932) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1450129) (lf 1008918475777507404) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 8412580087702768582708) (lf 132503030833297) (lf 132503030833297)) (node (lf 186922681532436) (lf 1103472078994309146) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162411) (lf 7674755346455666966554) (lf 3162411) (lf 3162411))) (node (node (lf 10268876937) (lf 126452897874022) (lf 10268876937) (lf 10268876937)) (node (lf 1432179319744348190) (lf 918839882737614912) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1876069) (lf 14497120324) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 999913478834339920) (lf 3490145) (lf 3490145))) (node (node (lf 1008893188419813520) (lf 1080947481506611224) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 56630687883331) (lf 8412724216084984234060) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203907735759) (lf 8781541966586139164680) (lf 140203907735759) (lf 140203907735759)) (lf 83572212826136)))) (node (node (node (node (lf 1597575) (lf 1080949679992307723) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 8855247889082935050268) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013061) (lf 1080989262411497556) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175194289) (lf 828753600296828940) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000833945388945089052676) (lf 100064618528822) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 900814489246040108) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 1103464381473275916) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023))) (node (node (lf 29139004497941) (lf 9060679764) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1035926877187506228) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 1103496268921569316) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 118759605190694) (lf 3522871) (lf 3522871))) (node (node (lf 8043492070650799079562) (lf 6641602569237720039448) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 1008911877701107776) (lf 21475369008) (lf 21475369008)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 8191291228506517274698) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 94567060389932) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 1144024266984456220) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 1080989269525135460) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 882806691430170636) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1080958476085788716) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1103503963892465676) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260687) (lf 7674638250666331865110) (lf 3260687) (lf 3260687))) (node (node (lf 810733705035423890) (lf 126458467762187) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651925142) (lf 1144037462734798900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371954918371161129118) (lf 1103486373719425066) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293511) (lf 891813893100847152) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 7527136356769936703512) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 139651399188552) (lf 14161600707) (lf 14161600707)) (node (lf 16040681643) (lf 828753600028393480) (lf 16040681643) (lf 16040681643)) (lf 112159246352395))) (node (node (node (lf 188423) (lf 819754097288069172) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 1026940572277702684) (lf 1450151) (lf 1450151)) (node (lf 130305886871749) (lf 1080990362460094566) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 8191093040436098662420) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 1080958476622889004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8265082710607389065360) (lf 1103475377260806166) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293467) (lf 7674755344256643710998) (lf 3293467) (lf 3293467))) (node (node (lf 819742003734659206) (lf 123154631426144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819194011) (lf 1026920777310175286) (lf 12819194011) (lf 12819194011)) (node (lf 15101272273) (lf 16443441336) (lf 15101272273) (lf 15101272273)) (node (lf 3424597) (lf 909834889216999492) (lf 3424597) (lf 3424597))) (node (node (lf 15101075615) (lf 1035911484024717336) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311491) (lf 119860458324044) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 909828288926007304) (lf 15906480301) (lf 15906480301)) (lf 900803497418096664))) (node (node (node (lf 10268844169) (lf 1008905281906409524) (lf 10268844169) (lf 10268844169)) (node (lf 11611234467) (lf 8412526040109193527340) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 84671522357256) (lf 5302214727) (lf 5302214727)) (node (lf 17249067249) (lf 999900282278887444) (lf 17249067249) (lf 17249067249))) (node (node (lf 1812111379) (lf 1080976069815566412) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 900818887158333492) (lf 132504104607889) (lf 132504104607889)) (node (lf 188022327394326) (lf 12349292570) (lf 188022327394326) (lf 188022327394326)) (node (lf 3440941) (lf 972870989006585892) (lf 3440941) (lf 3440941))) (node (node (lf 12416393353) (lf 139653412601867) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 1144026468423663680) (lf 17114341567) (lf 17114341567)) (node (lf 195719848296484) (lf 14497136710) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 972886383914434622) (lf 3424613) (lf 3424613))) (node (node (lf 1008911880117485712) (lf 7379472334386467536924) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 927851487757353094) (lf 1035940072535146572) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 6272559594774731063308) (lf 16040911023) (lf 16040911023)) (lf 810733703893778460))))))
set_option maxRecDepth 524288 in
private def p29597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be615786f904ed414e1da841707d9410e2e88660a04f19cc1678394a027161c1f650038db206227fec6a900e11ece1da83ec8f63174c15347af81f207da1ddc3bb07721912151c04f054611a405c47ad83721de23d2c2cf0cd20e523cec2b10f23038c01d82910f211e6607c84de88cf139423384e0868701340d8904286770cec31e83428f23021c80946ef810e1bba3c5c0611ff9001603180048f13021c8134755810e1d5203ac05d00e901c602e807080ef017403b407380ba01ca124c0610491028604380a084f3022c13c4189811206220c6c08903190fee03183fa813b021c04e43f980c60fe2126c0610499054e02f815282a3017c0a8442f811a10ba218c08d0861027e043809e8f0f12a4227418b8112062a38ec7a50e391dfe3d2877e8e971ec43a546fd8f621bf2370c7b10dc11a4e3ce86928ddb1e7437647798f5a400a346c7ad0d191d163d6878a8e671eb43a247318e661cc238cc7330e311c1639987048dd31ccc37446d78e661b5a3bbc7790eed1d8e3bc87628ea31de43a846e78ef21b9a3c0c7990f111d3e3cc874e8e871e643a1476f8f321e023b6c7b30f0d1c9e393876e8eb31c9c3ac47378eda1e42348c7af0d211bae3d787368d2f1ebc375400d8d2e003234ac69500191a4e349800c8d231a44006468d8d1a00327fdc0611ff5110e04a8442817b023c05e40b9811e02e2194c64906510cae324832a84af01a412b440180d610020abc06702ad057e033815e8107019404140b7811e02da05ac08f016902ee04780ba82b3019c0ac45898c8e1622193c649064d0cb6324832c864b19241924fad81223eb20cfc091033d100e0358402880b01ac2024fcd8c923f327e4c3bd1f91083e034820ea0a31a04330504f8bb619820b6c16d2091413603381c302e2055a802c1c300ce05ac802504b8ae600b2824c10302b7019c0ad42d18c060b42823c7150e031e64380501781ce405a233c4671f6941160e1815d80ce0572821c0ef011e02dc05a81f703ea1a2426b4fc38ab23f0a820c1c70aaa07da203c06b080d40fe204850aa07b155481dc1c70a8140e62f7867f0cf51c963b68724a06f0ddc379c6f30f3a1c82367c1bb0d9d1b663d686d8a047021c07182910076027237ac00d20461bd235fc1c301b9044e0aa81128497018412540bf8d7e02fa81ac0fb2067123c06e5015801a405435a46ef8dde0282818c2e701b90ba617480dc8e731ce4352479b8f361ccc398839ea05f0d4419e4ffb856e3fea17bc2f701b940b607b81f6a01702fc8058152a0570cc436747558062028225bc755096d40a6377809c8d871b0c05f50158f3a1a4a35cc0bf0d721eb43528074a0071ae405f4ffd9ffa092a35bc6b70de91e3e02e878e8e171aa4385407980ba01e23c7c03500e11c8e02e8ff88d9f0174367876d0dea0924004800320051b3e02e86ad0d9e405236dc78f0e451b2e36586da8df71db437d46ef8dde02fa35dc6bb017d409e02e80e1013a01cc39fc6a90d6909de04582768d6f1db435b42a1811e03c4150873ea04b1e8c395468f8d1e1d62811c76d0d2d1a86350876289cf139c2a447a38f4a1e8a360c6c1017d1d763d8875ca043133c317479781de1e5a80fc49101b91bde3d686f6a03b074c06e501b8f3a1bca354c79d0d51405e0309016a03303e42af81fca01f0c5c7facff50ca91be637c900f05b9405e01980708d671ebc35947078e0e0b7239fc04f01691bbe35c87ad0d611a6e071829105b91a66022804703651a3e05f869b0d85001637786f50d1e1a64352873f00091af635e80be800b001403a473b8f3a1cea80ac07100020542809c09d05b64046359900f8f5e1c22806c48b01b9402680480be8d971e74365500b8d961e7435e50098d7e1b340a8470d8d321c32002c00507f51e5e04781b10f2d1b1e3d686c69ff301c405f8ff90d491b763c786dca003400437750078f5a1bba39cc7ad0e7140160818156a007054403886c720031eb435246c58f5e1b127ffc6990de93ff637a80bf0d321b027fdc20704911c1e05f87071ff31eb435c4797809a02d234fc69f0f2d1c7e2578fd68d471a8c38f46a18d421ea27fbc0a908e53fd63d087118f621c427f6c6491fd91a763d1869d0e560e627f9c2d307313fc607c81fa9fdf0fd427d4fed86060c9a38dc7b30e351c4e389839b0d3a1caa7f5c14d06693fa6269862e9fcf1b8c3afc7a50ebd1b5635086d49fcb1d6c3b3c7b30ecd3f8e3718fe18f4a1c4a175c2ff05d603727efc6170cc13f760a684fc8e6b18cc33043d987b2003439a87ad0d193f6e2e88fd9887211aa7ebc6530a8e139e3d187a50ee9137626e80c909cd3f56009802907d10836106820b06d13f4e1bf83649f6f0ef47db4fd18d0619827e7c0c901b207da1ffc06b07fd1b363c786cc9f9b0c141924fcb819e03540164fc980d6124c1ff4fc7830614327e2c49d01b93f0e2478fc1838e14ea0ffc0c301a207ea0fcc1ff018a07e27dfc0d703f53ef607b83009f77192c2d84fb9858618227dbc0950926110a7dac5630cc1155e2ab86608a7b071c0fa81f70a731a2433042418a7a036429c422d848208b40164fb38c6a19827d8c6550af63ebe3d0877d8f621df226bc5df0cc1130e26184d701b93eb6088819e858b0b5c30a420f841e0b1412b4fab85ae0a4a7d4c4a7095e2fe27d3c3f50825) (ReplayFast.packedGroup 6 0x45ce253860ea2e3025404885189c1b45c470984471c1945c6224844b1da545be30e84e4a2db189427250918b9a42428b5c3d50af145a62ea8660a2cf0f5427751658b92172c2e68608a2c714ec33d5161824a3fd2400c5d71001457e0938ff59fea0c628aec7ab0ca5456e3b7857aa2b315ec8abc76f0e29455608f8318901f086c7d84801812a023c267846e8fcb0254048852d0a311f463e888010fae049c3f248018242047c43947d18fa22004092880ea2a7053409084fd1fca13c28a8c4f1229f0c6438c8764a29b1a0c33c45958b2a19128a3c08f0126451a8a5c5d9054d45263b78578a12302540499090a28f0bb41535145845e0aa28a1c3350d47194c35187aaa2831924330513f89ca11ba89ec5ef0c5d44ee02880b88d1b0184101868ca27302342408778a26f0ae40df86bca26b080c1105133826e0cb2898c0f7225f071406e512d88be1982895c0f72253071c06e51279ec610447ba51259cf6104473a512389361012890c3a707423d1288fcecd0e5544762bf8faf9f5e195288dd10901ba02441b45119a232233c1e988f8a2330f541e788daa22f184488ac69f0f4d444e2e585d1088544460188449013d443e0298140a21b06d408081889ffb3ff435a510b8e7e0272846c0e1006242242ac84df03424232884c093058e0372883cfb7220b17442e2510381ce01c2805c6910d4d1b2e02f900a84ef06d43654207840e09da880c057005943fe3408674830303d40c08082a1fb15bc3278644a1f70bcc2ef80ab054d43e61578205051609da87bd01105b943d630682dea1e70724085815e87e3124c1f850f184ea0d8a877cfe10e5543b61bc830b06c543ae3be857aa1d304d41934145845e0c9209fc145002604fa873c3c909dd43961638394a1c7173433043f1877a10021f3c3e7002e0fc2870c0f30171437e0288461076e0fa286ec719062d436e3208588a1b30c141b450d78efa15e285ec3d508a9393e3ae84ee92ff0c14195497986aa0cb24bac0b312cb065c0d949578d0a198249fc28306d10bde17b897e91fb230c27848e18ace170a461c7630f52194a443c7a10ca51f1e323904e8e3f1a1c33042f785ee1c7c4b242f7910e1a044ab87c70f421ea43bb874b0efa0bdc49f851f0cfe25d42a390c3093e23f47ed884f879215e240dc56b0ad200b238fc8870d06230c34089570f8e1e8437090b710361ea43bb86fd12f20bdc28f867f12ea1974043808b0e3e151c470849f095223f41f084730166213a3e3c65312f10bde17b893e8dd313bc1e48473093e153a17bc8870d0219743e38085011a021c17b863f0dd223f421c85190b92170c1648601217a1b8c85b881b03220374054846f1c9e133428150bd9d9a25e2374c8870cfe25d44bc868112ae023404384a91d9a1d3422942f7910e19fc4ba868112ae023404385150a2e10e447e84a908a61d4c37490bc85cb0b9417b50d5832e145a868c5f901b9409632990250735433e0f481d901b931ae2da8674909f213c48cc2d70529221e4438957127e14b448c85190a2a18d431d86790cea072c16787c7011a021c04586010cc216dc74e8e2e9233433c47e8919110e255c29690d10cea16d42df8c6aa1a7049c0d34c6b811631ac33050d1811a021c31889790ca61e843a5845507aa25942e78660a19f221c4ab852d2196433621c8514a19718d482150c986da0e6a863c2830b89221e44387c70112021c045893f0cc218d431b8979217e42dc40d81971946145c67d83650a6e14d41638e9ca18b0a0c1b14887910e17344ba4887910e430c2e888fca187023404390ba910f221c2e78964910f1d4c38280870116174c4278297052a084c10d82d7110e230c860c3531f9942fe76686e2a17b065c85b881aa17712a422950b9832e145c3388364a16f022404381a49de718c43304ecd8f46194a74ec08f01de037220ac3b5082a0ffa74bce97036a3b3274bce9d1d2e06f47794e9d837606dc0df8e9ca11303e48444ecd837206dc76650b5893242d406e4e3981d203840738e388e730fec39c8074a16b12640e090ad0a1e07a429d5033838e03e481950b38ada170a7a3c40d1e8d42c604885310a5a037400d819e82df05bc0ac50af8bbe11c2856c50f1f5942ae0dd833102a141be2e7906e8df30a2c10286f8a0971a9403a4f9f8ac219827c9c57520953e3e247854087830f0423d84851f1d0f067cf84791f250efe1e083bf0c8942a61dd83e8a14f0eac33050a5891a1002851c419080942862fb8674a13f080c3c790010491427618183248527411c149509b8ab207f284cc03108221134039873f013d425e2e885c8a12b180433a50938b9a42462f785c6a11f41fc1ca46bf80ce1afa846c445013d422e070803100e142262ac81faa10f175c33050858306420e2af850aa10306dc0c4507f86160da283ec37d01b93f160e98fc4a0f704f40a28107064941e630490778ada17221fcc3af07f141d62f880dca0e70eec1f6506b893a41aa7e2c2cf1f8941c624c8404a0df159c2e4506d8b9a1722835c67320c541962469064a0d30c5c38887290731119e83380ef08cd419e31486250cc141961da83fe896f1de425b5063859e1822830c0270485417e09882270059417633586608d97054c3658188a0b71aa403a505989360ed42005057875e0fea82ac5d30549073e0e7810302ad)) (q (ReplayFast.packedGroup 6 0x24b2667c40d081e102406a80c300d23e1c7928f8d19ae1392649c47f08120354061806b00ca324c48691ed1bea3e0c20883d31f2a334c4a84c9388fe13ec6678c929b770344061806b02f207dc0fe81a103620e5c3ce8e4c999f333c20480d501a601ac00f800f07da176c8f68f6b1f3616ac2d2826d12b23d2c3068f9d0c12199c0bc8e6099a716ac2724c9388fe256c63cc3c908261d0c3d386528aa701ac0348f2a89f711fc63c855312b613ec496455398f201ac6498e871d12473c6688e8b0812154c8e58660999f10242c04c9380d631e47458c930aa23a22649c47f0812035406184e50b4e25544ad86530f3e1d9c7f7892c98f331e4206847f0812324c6698ccf2371335e2c685a712a9334e20780d1018601a40338e591cf6399c7468cd303fa0e841a68e830662228a669c3591cf1324e63c840f1926156466b4c939d22157c7474581803e003c1f444b1879216042bc895088ff1024032854508fe12c42818da28963151423f840900d601942588ddd23e237d2258cdfd19a612c423f8c9308120354061806523fa13946dd51fd80ca47f46ddc2691b7547f68b686291cc137f6669847f081201942858de299a712c423f840901aa030c03480651bfa37846df84e522de334c6f34dfd82fa324c23f806504d236f2649c40901aa030c23f8c9309ca18b46fe91f1042601a403282729cc3006c0079141028137f606a80c3081211fc64984e522de12c403480651bfa371c669c58d0b4e3982649c4b100ca324a23fc40908fe334c8f884b11fae47f2815c2b9205548061368f4ea3ff092c1978fa4a3fb334c23f84b108120354061806923fa46fc2728f2f04d23c4401a820304da3d3c07382b123fe1fd4038909f06b20d443528fa5200e092a8ffc0691e5e0ac406880c302c207dc0fe81a103620e5c3c88e50a3fb47f42d3897707ea24d27c6cf8722de3e328fec4b108120354061806b1f2a35f48db51ef8e3e07f27b9c71f1cf139867eb897699a739840358cd29cc312c47304e7981a2030c8f74e618812103466791b90a063a32667c01f001e191c1f68cce8e6f00c47fc447f8962102406a80c300d601a47b98e7b1cee398427284df081a182c2228e7508b245bc73c8e8108fe0ecc15d858d0e6d3dce7b9817b207d3dce258840901aa030c03580691e3e3dac7ba840d09ca137c8b78f630c1611147be8459090e0aec2c68f7307661cda8e3cf69202710347b04f7f803e003c80944b1896201ac6e891ed1ed512c68fa8409096237448fe91ff0a063dfa27dc6590f3e1d9c27d4f7f82c2104420480d501a201ac0348067003e003c6be91c71f063b6c7958e890a8203f41f691cb0b0e3c3c3c786a50d8e42ac82e8f7ea3ff47f48fa84111ba2102403580670a163b6c74481630fea1f8c350c6590d4213ba8fed1f50822374425284af08120344061806b02f207f428583a91afa3e0c33085d1003e003c47f85ab07d547ee33f8660a3f3160c33051f78872170a8facdd123e701940358c8ea3d7177c05984729ba312bc20591eb130219643d0875d09de246a6dcc3a103f91e2e2d8826d04d2162c6e88db904061e2a8f7c18303f9139e2738658a3d747ac8f751f182fa142a8f7c0650816103c6f891ed8812140a8f4c01f001e47a28f5c01f001e10248f4c5ab07d9479e136862ea3cb2154447821b12d5478e388831698f3019463c51e1843615fa8efc01f001e175c2c183eaa3bb0344061816103f9476e0328087011a1efc6c884611bbd47663e186caa3af0aec1588de70c3e373a453cf5d1bb91ce645388a28007002c0018738a3ab13cc8a4d1490ec13b3e2088ecea3a723440938806a3a301946ed51cf80d6473c20784111d09473e03580651b3e102c6ce51cd860a0c9a453c4af114d3d7620784111eb9472e00f800f0b060fb28e4c5dd0cc1471e03580651bf6103c7cd51c580d601946fe858d1be91c2e38582dc9f4b034403580671dc23e54198858d1f02409c7d251c381aa03442a051c180ca37ea8dfc0d5018613947d151bda2da19828ddc1631d8945b606a80c322d946e606180d5236f419c272519d8e220c623b8c7711fb91f368ce87cca36b01a4033838b06160d1286dc5dd047a436c19251b380d2019c18183408ee31d9c3b8516f81aa030c8b751b180d2019c1c0833a9fcb46bc7f28fdca35f0494278478b85621e2a002c005049546b618583648eaf080c25ac2bb049503b625a905b0ead011602280ed010546ae24d8400a35315b42e550a18cfe42828d3c461234b0edc22147498c9a19da39bc42f0bce1cdc3a451a3837e0af41bb46c180be06f436051a187420d8a8cfc0ef035a02d21e2c3c50c8905ae0b5815894371d7c39549959436467c4ca8125149d467e08f812713b9286e4d98a1b02422c723e6c7cd0fc6049c3ea519da33a1ffc092880aa33b048408f886ea337435c3d051998c9619d23b2c7650e320c6a8cbc34b1fd945363268381229946561e88578a2b7456c38a831aa3270714884519187a6435a8c7c43908e146362bc844f0ea21e0a8c5c65d086a11ba8c4c5df01660a9a8c3c051017941de04a809320ed3d967b28de7081a3dba8c2c77f0f29460e2bd90dda1ba1e128c0c71106353f867f08316a2ff023c04985dd047a0aa28bec22f065945ee28f854aa2f30484278517786da19da8bac11509e1) (ReplayFast.packedGroup 6 0x149c6f58daf1b3e060c2af8f9f037a37cc1a1847b1b2a021c01e80e5089a09b46e982b10d1e1bbc306828d1bee16dc6e645278d821024068806700ca149c6ce8dad02fa06f42af8f9f1bde0d0c6c980e50f15149e2af840b090a1b042a280d100ca016c3df8c8302fa06f427c83431b2e09b46ea8527010e0ac407186c299270f042a9806d00d601946ee8ddb0816157c6f04c8380ce01946d6840b1b6123b620488ec8f7f01948e78da08d83019400d800f0c9231dc0be81408abb0f042a9806d081201ac03480651b8637042058dc50aba01940348c8319250f06036840900d601a46748dfd08220f0478d8e651e5205f484143c199d201b403583c10d821efc2ae8cd11aae1982668c55d00d6392466886609c9305f473047bf8d8201b42048fc719d210240358d5723711b061e08dfd082233a42a9806d081201ac7b48e8707e605f47cf850a878337f42088ce9081201ac36083c104061efc1348f0c8f7f035406184808d8337f4208855308120354061806b0902471a2fac6a500e10f0613683c0890318942fa43c19bfa1044674806d081201ac3e28f491bfa10440338ce900d6102403687c51db2052c28f80e705621734724858b0b4a092c7ff87bf0d82120424483c10b6a3e62731c29101411f162af916c8f7f1f141e885d10f7d39262e785b09bfb154c674806b1add33a6207840d0aa635cc674855f00d933a66748161207e01b2674c40d0aa635540a5806d0aa6103467480691bfa05f4731826d000239c26fec14b0aa610346748ded89f21f9a674c06719d11a3e34784b89b97149c3614dbb82d21b5c8ae45538aa601b42048db9830614226d1c20304911c9e03684091d05154e2a98409003e003c1f684631d1601b43938cd38aba1982393c0d50186334a2a9c06d08121c9c2a98e7a8e4f368c032840f19111b4636885278e4e149a6d1c06d081201ac73b855382f6372c2b0850c80db052c28f806900ce01947c2806d107e368c2a98dbb090a375c6fc8db31b8e03ac15884f90f8609a43608dbd1ffe080c124832f066237a46dc91ed0ac936e606880c302f236e26ddc06b00ca37d22a9c83f199e01ac2a9851f00ce3e547a58edb01d211ec15881bd04d23c3c01a8dbb01a2030c035805b0aca1a240bc81f5034206c47268087052240a2667c40f1b0901b620480671bfa455c7c8840d236a01b46678ed480db052c7c884091f0a37f46f69157081a47c427c81bd081210348da80d50186016c83384e1088a3a347a380e7000201b41348f0b08ce3e5c72451f180d2019c7588f2509f23a327c8cdfd22ae102406a80c300d635f47c88fb4a3db034c06886890d020e528abc40901aa030c03584e51f3a35f48334f9d8812035406184e5081a46d48334001890a016c0de84f90f86039c15887790d961a9400080709bdb052c20480d5018637b4272916f00d601a40338f6b1d8e3c7c7be84f90b1a169c4984ded9bfa01ac6f64e8d9d16118c3308681126d368e0358da31d12103c7464da380ca368a7c2c06504da378c41f840901aa030c035862d09ca37b67b5883f081210348da8f63199f118c7da483f80d63e747b5847f881e3dd21f9cd79082235b20a5c47f199e0fcc41f840f029637b41368f749bdb102420691b51f0a37b427dc26d1ec5052e1f9883f09f611fc667814aa25b086c8ad457f863a455c2bf414b881210348da8f85225a052a8dace8b1ae944b62048c9381aa030c6494f91a0ce17d20a5c40d081e1024034806700b6007c0078f2f1b063e1c7ba8ee11e9e198413480e702f2160c78883eb006a11142ef84691ca20a440a58f96907f13ec23f8ccf07e63e148da855300d61024033805b003e003c7b58edb1f2a35f420880e91f0609a47878179006a19842c1826d07d63d2c222912d0bbe11a41588f911c9a11dc41f51b5999e11fc2ac91b488c70354061846323be13828dfc8b105ae246a7fec98105ae231a77ec0e700d601a477e8e21006a0a447fe8754a36b01ac7cd4f519ef609b47a84f859f0a103c2ad85631f453e16035855b1f350fce667847f09f601ac0328f8507e637d241fc29102961bba1f9cf9d00ca4704204806900ce016c00f800f192a36cc6e38df9081637c41348dbd0406156c0bc86610b0609b41f58dd7088a11a42ef80eb0562366401d829107e6052e3e9814b107d3e760328de29f0b333c7ce80c3081203547c284e08e131a5c3844f859f0a419a8d6c5d90cc13e7623f8ccf23823e142e885569f2f0ac4101829107e71bbc05083f30d6a3e2680d824a9f0b019464a4e91926622dc16b883e9d1f17ec33b4e8b803e003c32383ec9bdb035406190670cc2118c2704ccf999e13ec20480651bda3794741c17d0a1137b62aa847e9b97472c730478b88f201946f68dcb011617342e7878a9bdb01942e685cf0b721e2c0468dec9ccf065c8d648eda23223b41e889109cb319348da4ccf88fe333c20684110abe01ac2aa8f9699af191c3304ccf89f611fc2aa8409003e003c66b840f0ac239640bd83ed199e0fa272cc55f1f11335e035801f001e3e147b683ed07d205f42b08ccf8bb63982649d0670cc217d62e884e088ff47b4649847f12b6102406a80d100d601a46fe840f199e335c4aa86530f421e9c3be869f096239642a0864b0b4217842fa860f12b139662d391be9bfb019464b4cd787ea))) (q (q (ReplayFast.packedGroup 6 0x321c0b0840901a2030c0338039008200fc6c88ddb1b6e119c15186611bc215840fe83a50d0e11de19d8dd906621ce216fc009007a019c03282df1b5603f423b8de108f2128c0de84f90a4e373c25085e7088a157403282df081200f40338dab01fa11dc6f0800908f2102c6ed84a3037a13e42938dcf09621b2435980691b7e321c06980c300b6472c7bf8db704061a441d98ddf08c2429c6c880e501421b2c14491d70601179e03282df081211dc6f08009081616046ed455d85be019400484771bc2102c6ed840923b611142c0452780ca019c6d580691b7e0ac407591d889470b7c032800908ee37842058ddb107e01a46df806b00ce37942aa8dd10946228c19d89610ce619c46f383410b1a19042d089548947256c0328de500ce36ac0348dbf00d60cc42518dd889630b7c032800908ee37842058ddb107e00f40338dab01fa01a46df806b215637642408de50aaa37444ad84a392c219cc3388de70b1a25542d08faf0961128601f82671b6d11de03282df190e102406a80c3236e0b7c032855f1bc5119e23180d50186119426f895709c10b7e16f80e701c20024207840d0812119c7a08f3d040e38da233c2df01c20024206840901aa030c233862d09c2139423b84650abe3d8a23bc55f1c8d119e004840f1ab6119c313862b0cc1119e204883f00d6002420791c705be03847228d5b01a6030c2c08469214e0c040598f9f03fd0b7e01e803300e21a9436386a70012103c01e806900ce119c16f883f1d8a3c7407e90ab1eae11dc250855509023dda250c03d0012103c2048e8b0d6600cc00f800f07d2111422f84611c8a027c0d081ff09070e943304477807a002420780671d8a03f40348f1d0d4a00cc2048f71011a0ecc3468f7f1e090b7e23386a50e8a002420480d5018601a403384771d563b1c2af84e522de182c3168ec905be3aea23bc4091d160354061847700ca002401e81150812019c0c291b90ab237b47bd4481837a13e40a944678012103c2068f631ec2157c004840d00d23c642078f610d4a1d1420480d5018601ac03284e522de182c3168f651e7a0b7e243858d056a179a004c40901aa030c03591f30012355c23382df1eba3da423bc55f236d0b7e233803d00ce01ac0048ec323e6058c019840905be3da407485f5001247cc01e806700d63b0c0b180fd081200cc23382df1ed203a424085551eda06f423d84770ac2355c2418f3f0746154c330448380d601a478d805b05621de404580891e6e0d7c77844818812140c233447780ce01ac76180691e36016c19d8f5505720cc43de900885bf019c0358ec301aa0344061805b0abe081c26f84e522de390422c860b0c5a3dbc04380e11ece01c479f82b509061a9435386ad0ef21acc38681bd05be3db41cb908c88cf01ac7b58009801201ac6bf43c1803e003c22c83e8840f3a2c037c0d508cd002620482071d1600f48f9826d006601ac08a806703061b04134800902c601bc76c8ebd1d4a0f0476584811c1e128423b81ad01fe3a62240c06700d601a40b18ead030600cc061805b010e0a440a881a1023e410489a8edd0dda11ec89b41518522080c158879102a20e5c35a86ed203644d41248315065e0d6a23bc06700d601a475682b108123a2c3608ed90306030c02d800f094206b42408e990dbe1b7404481b70e1a02fc251847705ba3b5c14484610171128606880c3001e07d40fb80b708d214e2240c06700d606840d690811d310f06033806b00d23ab41348ea504060ac40c18e8b01a2030c00f800f074212040fa832f0342092437886b302a2383c1e0858307e711a41f5415185220272004d1f3007a09b4035820704d2060c019811500ce0fcc07480710d4a1b1c25080091d7a03f485591211e8a39e42408555065e3d340de8150894301ac134826d0066045403480671d5a3c5407e806700d601a475680e903061ed402d80710d4a1b1c2938f23056606ec3bc84a108ee1f8477e84611e4d149e033806b00d23ab40c183a1090239e4197855502a206f4796400981d21fd408a82b1202e1a9435686c7200e1c341348009065e194c3d387ab0f021cc424085270406092c2ae858f073643d22aed0070562080c12587b500b6163c87a847d06e21de2293c06b00ce3a9478480fd215512061d0897f06b5002603580670fb2427c124834d1d4a00243ed90ab20490fce103818318f21fd2103d1f3081201ac10385270306142c8f9806b040e149c1f985610cc247cc035803d040e149c0c1855d23e601ac01e82070a4e060c24081630fea1f6c3f186590f42102437785d70baa446486b87ec8ddf1fcc32c87ab0e62174c3e986c385ae0e7a240c06b00ce3b3c76c4207881203540618481040d1a3e0f8855d83d60d4c3e64207840e01ac34785390ab9081e035868f040d1b0606a80c30f8a157c7b984e48d1f10248428d7c8abb01ac204855d1afa03540618fb509ca18a4330455d8abe39e22a9c0d30186007c00791df0602177c2ee83ea8a4f3e0c2088f9487833e7c73c4343837640aa15bc6a50db24432103c4092371052e15b820680db1024284403d80da00f40a584091f8d052e06a803d018610240a584e507820194643906682970f042a9806b00ca052c6ee8ddb081637820a5c55307821c9c3df403d8782154c036814b01a201ac033806500b615142ae8c930d82) (ReplayFast.packedGroup 6 0x224043808b0ba6173c41d891304360a5c38186e703d6069440647398dda0234043808b0ba6173c424895304360a5c381875108aa0f5448747278caa215a376c5cf0dda174447d46ed8de2174c37646f18116021c10d82970ddf3f8437f46ed8ba220ca36fc30b06791b4636f86d110ce173444585cf11060f440468087094e114c3a6877f0af11b7e2e8886a8da316b4441808d010e174443586df0e9e1b4236fc7a70ca62242368c45507aa21c2364c37f0ced1b1e1c087488d83185488a86588d6f039c002469d860a0d92347c0f30175001600180048c5b1a0433c462b80a6050a313cb051772049c51d45f5984e0f545ff4071806201c22f4c203057209222aec5710059154e343862e896b166c8d5407181c2442c03844698ba215cc21b85c288c71a148d644238066440a104c20904ad0fce14182a48547014405a40838096108c041420781aa030c0358065003e003c2d685af07de138c215403da3361952004c58d0969000606a80c300d2019c204803d00120a8c00083f308d200cc206840f1d623b54770820704da385476080e108c6137c8b784451dca16341348ea91cc61adc3ab446387e60004004840908d2019c2078ee1081a3b542318cef1f6911a603380651b650fce033806500020a8c004840901a2030c034801f001e15742348c7b1b4e060c360806d1cf207dc2a98397074e06846d482691b4a19843ce858307e6363a234c40901aa030c00f800f081a17a423484df0aa60fac03691f888d3102420685e901aa030c8db8409081a17d42f4855308d201b433045f5881210342f480d5018646dc207806701a2030c0348eaf1c26060c1348e7903ee09b4753839703421e7475f45e980ce3a2c673455d8abe019c032800105460024204801f001e154c2ae818304da36a42fa858307d611a42ef82691b1e369414885e88beb000420480090aa63a2c7cf45e990aa179c3e942238d6a1bb411145e78ca61ea436a81668abb00040338009081e33b22a9c067190610342078ed289f706b405b43c18eba1dcc2a7406d875239e2000c001078201b2258d1170ca5128e34e865889031ac4399842e88ef154428144678a22067a1e0c00103060a8a037c4ed0c89000601e80fd05460024034806f081e058c23b80011e5e0f040f8826d1e9e039c80b82b10d4a1b1c80382691e22427c101832f049612047d28fa287830024037840f000200f40b182a31bda3e8c90080691e5e058c07e80e7202e0ac435286c7200e09a48558f111f02427c10183a123fd00061e084770ab200f40378163001210340348f251f1613ec0008f46878300f423b85590a8a1024004806f081a46d40b180fd0782119c2518009007a00cc15180691e66394c7d08f51010e0ecc80b86a50d1a09a47894477801211dc25884f9126912c6004847712b601bc01e8163081e03f415180690fea15343bd87311f3a3cbc1ac88c704da3d3c80b86a50d8e42ac1cd447781aa030c204847709ca182c01e806f02c60024207840d00d218b42588f471e4a3e3480b82b1090e163435287450bd112c620480d5018611dc8f484e488ef0024037840f081a3e1c204801f001e11dc1fa84f90ca61ea43bb83ed0a8e16944aa447780de0024207892d069f196416fc7a90eee153a037c06500de37e4004834f0812102c16f8df0869f0a8c004806f0aa600f407e847700ca37e423c834f01aa0344061805b03f60684258855d0bce02fc36586dd09f247048868fc1032e36d22f3c06500de37e42f3814f23ea24b22f3c2a3001201bc0328df9007a03f423b8479069e034406181fd23ea0d44451455380d201946e382b10aa5157603280eb0aa709b46eb44b1810e02246cc81ad1b690d3e03480651b8e016c1d383a11bae37a415880eb066206ec80487b5069e1ef2037c47700ca3254004803d0812035406184b109ca01bc34391bc80df019400480d1018600f423b84b103f6102406a84df00de36640d0844509ca45b424f8c950aa637ec8fd85408aa700f401c80fd001213e4240892d116e1b24359809f01c60e7c2a785278eee1cba037c065192a102403744b181fa01942a285591bf6128e0de848509f21b44240447780ca32541518009007a102406880c302c211dc6f8840b1bf2128c0fe85630ab237ec27c8907079e0f4c479904f125d128e1d4868f237911de0328161192a0a8c06880c308ee07f41d486610812472a250c63b0c860d1223bc40905bf472c0048065192a1984340855b1bf613e449b42a3807a019416f82a308ee058c6f144778546117e0338ec6854700f416f816100ca00242048067054636ac670840f094646ea151c03d05be0584004840900ca058c22f82a309f237942aa850a88bf019464382df02c2002420491d10816128c6f042a380ca0b7c01e8163190e102403484a1054647742b086610aa609ca151c06900ca0b7c01e81631b7e10240b08c87094637842508db704060a8c00f800f0962117c1f5858308ed12c616f803d094207ac08a832d1022047c43a445f85be00f40b1844523b603f40b0800901a2030c032805b03ee068423b846908be36446ef80e5013e0ecc80a447785be00f40328163190e11da251c0d501a2030c3e2855f23de1392250c4091efd11de38f806900ca0b7c01e81631b7e321c0338661074a11da151c06900ca0b7c01e81631b7e)) (q (ReplayFast.packedGroup 6 0x45405c509f8f4e1e042c85099893e45ea846c51f0cf142261e784a509de113c3a78760817306cc07780b8a107005401583e8a0bf0b5c251504187be162281fc08f012a0304067913ea05700043ef4019812200647ff456b804e13b42b550299fc60d8a813c0f91fed1b3e7638f1f1bc63d0c73e8f5905720cc40b180e70d9d405e24a8540a02b3e94804c1c506c93ffe1b2836701263f8a7f9c09101260d9a7f3c49d1f813f8e188831300593f86048808f03653a0e7418f989f8f3ff442a4faf895e0b127d2c1b301de07f27d1c2d707313e8616486769f3f036c29d4f9d86c616f43224f998d060dfc33c4f978c8e17548fd456b8c8e0c442b586449f2312a42528bc49f1b12945514f8b84ce162277ac64f1de93d2613a8f489f0b049c8ad47138e260c5a7c0c1270ec93dee1b6867a9eef0c2c1c583649ee70c2c1c583629edf049c18c4f6d89521b027b3c5e10c213d9616b8dc49eaf12a404d84529ea30b5c3084f19895e3e9a668ccd10d063c627a6c1ab033d15c632785710c893d261b683669e8f19041b14f45813606926e9c6530426374a79fc30b070e0d8a79cc2d309453cde1ca83629e5f0c2c1b54f2785a60e7a792c05707d93c8e1ea90d69d9f09547674f1d824226ea78cc37f1c913c4e1fa8f129e2b066c1c785170c7619e2789cf130ca51db63b6879e9e271e9c3c0858e9e1b0db47f94f0b85f60eb2784c64f06813c1628986449dfb035c0fa4ed7832e3b5a77cd14f235d3bde17d855285d30bf41744ef584aa40ba778c21b23053bbe02780bc9ddb086c18b43c587860f126eac21b07aa375418e4ee98136115276bcfb30a2d3b5624b80dc9da70c2c1bc83649d9f193c36f4ecb822a23f2764c63b0a2d3afe02780b69d7b0bc41524ebb89161592753c213062d3a9624584970c5d3a36275819d0a2d253e252894e9d170f5465a4e838c7a3f4a6eacdd50e2d39c61ea803c9cc70e2c32686789cc30f548ea4e5384660a926c7c3b71b1d39263c586789c830c2c1c483629c6b0d8c0e5819e9c6302c415341a7824e069c717cfe709e138b621291ea9c5316842d84e1d81b20e5270cc34d0675385600088e4915b000445645278a4e0e7a700c4cd01b91ba637486589bff075406e46e98f421ea43ae87770dd137f624f860e9bef192c2d04df3867e37be0e4810b033d37b610983c90b1137ae07c84e49bd3084c8074de786da4092668c37f19a1379626485649bb3049c0d44dd58ec613d23b2c76509e1339e1768ce69b3744946cd499d824e04944ce4dd3a3021e826e8c1271ba1263e0938125131d374618c8dcda1de0e7a6e2d11f073d37068938de29b6f0bcc1554cd18d0633426dac3d309dd36c617682aa8783049c1e084f09b5b0f842c44da980ae11ca6d2c12722a136861cd8a1b09e1367e1f2823f0b1136764b380010b5a238a6cbca73024e30a26cac1f10a11364e0e080dc9b1f08cc2c44ce980022192673c2330555201e000880699c300044684cd18b7e19ea65ac1271927453c27b4c83838207ea63cc2ef055503b607480ec977301ac85a4a3b846a417a4a7c3d1231924de07590f491e7018489b48e1839a42c20b7c1c302dd0fce2e983f291bb00ec7314853806a44d241fc2c1226109de08082769023039484c478980621e22233c1cd08cd01b62b0806c82d7070c0b5480d83a6409a3f9c1c721111d5607087548d8f1a0c36347ef860a0d8a3f0c5cf11c11c9e09a91968ddb073485646d18b9a1c9c2e789690da21bb4043808d0116174c429821b052e1c0c3a8845507aa24723e7c04f04851f162d385af080100162c680048f7f065c28c475f832e1d5e28b864306d11d4e24e82c901b9105624c84148e8b3f8c18c47398952151a393c6d10dda0234043808b0ba6173c39388451276242c10d83d5052e1d1422a47278da21c9c39c85d30dda111404680870a22065c65a874d81de02ea3a2c7050ea51ce6044808d0116340c2dc8cfc8e4f1b443a287bf0dda1974044808d010e173c393875f08aa114c24f85650eae203449090bf03491c9e2e785d30dda021c045873921861d343a987a30e0a1c9a3dfc7bf032e145c28c86430b720da23dfc6ed088a1efc39c87c5129d1d5e1ea87568f8b0224046808701161f142da85b71c5e06b477647c58cba1f140f485d30c16021c04586750cf618f41c683010f9e0da40d68e350c1a38a23e7c089011a0d7c2dc8ef90c1a3bba3e2c5d30cba022404680870f8a19d48cc867b0c7a18e432682f7071a1f3c1af85b9041e38647748ef71df2163487080f31dea003c24691928f9f0bdc043808b0b960da488381ad1c6238d4716848b0b1a444c70e802b04ad1f162e9808501120234043808b0b6a16dc30186011e7238bc77690e101e6063c00780dc8f7f1bb4861875f8e9a1d4c3d18705010e022c2e985cf0e4f1c9c14a829705ae086c45f47458da21bb43a2873921861d4c382865d0ba6173c3af837f0cf619e42db878b8c7a0d8a3afc087011621743de89708e8b1b44376865d0ebe159407c81eb03e21e2c3a247bd84360a5a3c5c4450da204fc2e980bb0f16049409387ce8f170234043808b1bfe16e4700475f8dda1d143af85cf0eaf0234043878b11ba129c1e7875708a51e2e280896d22c21fba3bfc5d30b9e21323afc6ed011a021c1ea84550eaf1d343af84ee8e8b) (ReplayFast.packedGroup 6 0x1c6c19b839705720c5c1ba82031f121c821b9c5e30a461d6c442839700ce0194329879f0f521c6c3b3877709fe0fd41b983372286091c63e8ff506ea00cc39086a900ea03a42a743738ca61e7c3b384ff0f421c441cb895100ce163449c806719ca0c5c1b986f30bd1221643a85e311ee22543ad8ce90ca61e843d3879f0d3e1c6c49688850c9a0cdc42f48858ece13fc38d877d08121484326885f0c9622143dd858d0b5a16bc44088890af215ec308860f008603ac82d492d8c9a217c03584f9029a1f54486c3591ab123de3ad88d989ce178a3adc88f1312192c3268977115224343ad88f70cda19c446c858d125a0cc41ac8f5a91b3247c034801b001e23640f1814319891d6e4c4864d1152243449a891f00d601a43ad8f2b03063c6a486c935123e019c00d800f0fea0504283814d024a396a3adc06b06b22364278875b0ece13fc198837f1ea923de49a88f7128e262432589770c7613e41fa88e5121a24b4283495180d2019c66e492d86b224b249cc66f19e924b648f80670036003c0f188210286049c72b490da19a081a47bc9350bc6262432688a9123e23dc3b9854891ef3f943fa875d09e2236609381e31041228e1e4849f085521f61bf867a908f16a43284815807a22022f1c92d0bc649244aa47eb80d601a478d84f91e411a8e32086390681178e2f188a31cb225822f1c6a312b605343f585e306ae000432a887d11b21e842d6871112a20c6401e8eed108e0f24486812707aa205447b80b3231e24e22f1d04b00d2019413982d312b601ac03480650002195446c87a10f4e16bc2d6877d0d3e25644a8857b0c2200f430a85e3008624341ea80ed1b7e16346ee504b92b6084c000865511b21e842d6877d0af62542351c0010d46256c32987a10f4e1e7c3be869f0ece243427f84fd090a412c46c85af0b5216b44ac895512a216342bd85790c1e00d4921504b80ce019463e468d806a1a34825505b866a1d9c033806509fa23cc82d8c7ca49300042d488d8a48f04547fa524580ce338a351c06900ce1a8c755524387aa03b2351d24312b60d4445186a3066d490e03380690a0e3ac2920d00b00e948fe33f8748a47b431c1418f46a18f174c86346f584061bd42f44937856a24da90bc5cd242d46e633f91b8a15f02cc8574d9f8bbe367a46ec0e311b9463e2e8918e82d7040c0b5415181c2054291dc411006e01ca171c2f305c6037291cc0551faa04f291bc5091abd181e32586070ced48d66af8660a46701541f4523182be0c24193522f81f2407a868c11f1fe917de2fb90d0a45b0b0c8954385870a0e0c06e4f079cfa378c0b18ec69b6f029c6db479d9e863c1c723879d1e3d48ae047809508e1423e04880950a35096e19f825b068900660488093019603348478018a45301540a05227805a064c7ff5225860643f2911c5f3243a18ba910c5f30b8930e61fa8c389f4f127c7d352178bda171279ac09101260da2780c095242d3bfe0e983649c67064c09881b29c371d5c79a8e3b051e3c023abc75705160a4471947579c360a3477f4195832a1d5a90fc5410a31487615f82c30b89137e06284dea4373c1c72382911e8507260e48158a43307240858156a42f0edc016521581fa054a1e1c3c3088506460c88516a427193c18686449d6f3aa475b828b1d814846098802ca41f0c1c184802c861b0c34187802ca41b12942a7520b816611ba083c10702121912904c0c901b207f26ffc1e11bfd45b60bd81b29b1f1294904475789d6145a339c5670ba60a0c2e2916d1b1e065c3ab8367059e19cc0e9908e9b1f481c6c74bad895e3e445d65209879e3e1a903c5d3050602cc11982a8a38719bc322516d8ace174c14185c50b92025432392032386363c32392030506159c2e985c90b8a125c90080b3231245b41548fd11f72168c2c384e508e5363e14185670ba617242e284971b1e110a83ec37b20f9470e90081970eae0d9c7e891c31f8948160c78366a407174c29c5201814e0bcc15343ef801e007c032806b07de10aa8e8c1ad08dd2dbe01091d0937b2dbc5a7814d137947fe1ad8d60a3fb000441751fb832e146a8fcc29100e147d60ec81ab216947ce06380c5072947c61658272a3df2b7410d8b46a3db084c13951e9876a100a8efc4c709b6446a8edc14d1d8d47661608394a3af460419251d5879200f28ddc3d52375474600881411fc1473e56f821b1691472e37e8296a38f1d748ba5121a2420a628e0c58d066546f61c7818f06c946ee1e98bb0a3730e342fc86769f4314c433d44d1871a3e841b144bf89a212fc06e51b7829a338a8dac77d232915762b7855c8ae315c40165197832e0d928c9c51f0cf546361a68f0b8d0e3c2a8c0c227046a00b28b7c5d708e545b63439086a2c7147c2f0867ca2af084c2bd514f8cfe421a89fc3d1007944de0f380dc975f0f541e98baea26b1d742785131824a0c62830c05320c1449e39486c2a24b0b5c83451218e0a1e1288bd0eb0f251e6e3cd8614a22b125429d4e01897a3802562c14d1589113e253844ea2271a7c162510da02e146a26fc0d909bd441e2d28b88a207127429d50f58d06458a3b8c7710a8d43be06c84e28f2b3b343ca860ea1cb0d5c8744f8d89523e32870c2d7156d435e02881b2a16b0da487283649df3049477c456b805615aa858c0c90a8142b61e784eea157)))) (q (q (q (ReplayFast.packedGroup 6 0x66c34e4a1d86d2072c1b14997932e29440928a1c933b267478e8a22a497084c1f9453f8a7e487c06e5249812a024c83652458952153a8b2c095012602441b586430a35451604780932289339e2ee8ce69cf3024c79a8ff306fe190473c9164a4770044011923aa4870e847f9523b85e2090a90fc0cf01960254048921ea45b174c83b51a9812a024c8d444578136115a8a5c08f0126452a83cd0790b8d48962ed903f07c248aa83fc093012241fa797c09301220e2c7975165819e033404a809322c94366049809121b1488614d82c106d2072c06e4fff805a06747ff52178ace00a41418313218e41bc1b48497033a110a8d8c093012a41ba8d2c283233b0fcc15480f1016d461611782a4a2ef046418c50b9859e171284ec49720c51cfe39f8754a0b7416c59149f78c922d244fb8c289a33103c68c508d881e35f282dc3d51629352607480e71a91412e1018316849b080c126501d832e3b4a22ec45d01e6122c2704bb7850643b2125c2030562092a51ccbb7024e28e2806c0e924753f76319865f24413e760938a3c9f1318dc79a4f5b94d2049c60d47b38c8e1eca7aac9b9043627ca790c64906b6354a78dca55024a28823e8c1150c923f843e849f7824a27da1a2c64f06893c160e381c11d051bb61b086ed1f393bfe2b68ee58bf61712764c38b06163ddc0e4834482b30e4c0ac4ec186fe0eb275dc38b1d9d3ade16b8611073217848bb427f84fe0da2754c04d01793a961098fb09b5f1274916470988721efa110c1cd1dfd017e02e805f00c636ba102c0e7055e081401a828b05b61c2411044679e0a0da2087c5d305060d9c1b18641021e119c2e44e798ada485a72dc1050212145a6dfc349213933d604982c9245d0016243800499df038403a4ce5891a101248ac683070a19e241ec0f90ac9088e439883d0436245201dc03b0522088c46e4cdd892a4692662c587129931f606280d909c12586216851483a307440ae449383863e920e4c10b0391101e24983bd080d200e2e78802866f017c030833692b710e428d49598a5a145a4aac125233925462958ebb0a291c2e073870b00e9253602b82429273483c016812f064d24ce24a8442925b1924912492b894e0f44486c60f121346142bc48f79d4a17c42e148d989a64072469c2ed07e52296220851491430d1c7f64895868e427235bc2b10d6d22161b28637208521e60e0809101f2403235cc05d0d711c3e3ac870e904f09b41f948038ace17123f4c5ef0b891eee16991ec8ed70e8c84685488e831d743a047218e4221d449a8ff50e4221d43f38125120d1c863908507065e00041ba803900ce1dac70a87df0cae05343cf8ec722861d9c1ad836d0d061eea3b5c76b06e51f4e06181fc8ed71c843f4814d0ed6141c1ba806906fe1f4c78f83311eb11f4e3fa82690b5a09b43f683f3101e1f4a3f4c5070e420cbc000837500d601a4033806519de3b6c6d98eb11d8e0d6c1cb868304d209b47548ec1006a080c15880e700ea1a9435690070e1a002416d8ee5048e3ada3b5c5070e420cbc1ba803900ce1f540a68ec7111e0d6c32b879f0ece1daa3ddc6790a3e13f23b5c76b1f311ede07380748ed7147c7ee472181a2030c0fe83750e42217c3ec88a90cae1e843ae91af11391c861a691b08de7396444d44b39cb222a21bac895096626241ba86f303061fe2379c1610a0d0dd632987a10eba0dd432987a10e2201a403288cb0a530c5c10985291b8912de2b690c68967262400088e90bc601ac03286530f421ea43ae8777096e249a0a9c1970143190c1b2403982a603440618039014212cc0fd46bb8c7a18ec85c44b38c7a18ec85c89468143262401cc1530072218446c851f0c7622e47fa88b1024e43544014039814200e400086530f561cc43d487770f421d7438881530c7a235418b82130966178c06880c300d601940fd8e7907361c8425bc4ef1146153a259c06900ca1bca050c8d90072054c2f186530f561cc41cd839f056606fc31d851f0f421b8405087a90eee0004032805b0a9e11ec07587790d4a403c7fa803f00ea322473c8c96814342dc259403991b2147c2f1863b00b61eec3b58ce910be102432b87a10f521eac37087770e62225443a85230a4221e41cd836d06de43543ff854f1b8a03ac35d86b31d92061c0d281a300721edc22284b70d8602823dbc869095240e4444476b8c9a22523adc0eb073d1c861b68365032e2422379c39f0a530b4c1394373818603440fe41538bc61d6c32987a90eee054c2a442478b6e19820a9c8850eb60dcc29486f302a613e412386f28d5718ec6688514896743543db424780d624320a9c1610c9a192c2f1806900ca1f0c498889f0002234c32987a10f521d743bb890706b216bc49987210a9e06f40a986cd0d5611ec25986cb048e01e46df472181fa13c2379c6530f421c4437987cd06311bce326851f0de6228428f86f3125605343f446f38c764352294c75b129a147c442863b21aa209c7fa8127124d0dce28f88850eb618ec1b9894d248a14a41ac87f88a53194c3d486d502ca047c86a882686eb141c49384f1024e078c41343738eb60dcc326889f0c9624c4341851f072e194c8a187a70f3e0db43c0871b0cf60cdc2f0858f048e06fc242852906ea1c943b543738c9a192c44285e30eb6148c1b988a50ca6450c3d0879f0e22) (ReplayFast.packedGroup 6 0x4ba627c858ea5cf22b432a87a70d3e232c34085010c1e127c2b252e58b522302462c8c50b5e22b2971c64309d64b861438368a1af015486b52df8ba60a0c49f83670c6e190418581d30cc21e948634f4386fe3fcc9304f4180ca019c0c24e2984ba38a276fc02900364aec51d8dbe9b2702446c94e379dbe39140758e369dbf038c0728f408a87150c29d4e9f8c8a13ae27584e9005938467be860d1e8538367068e9f1c22113476f526f8bbe49ba2a1c5430d0219da96ec0f707460c0296dc1c70ac94a8e340862d2546159291dc62b2476162296cd265092e431a96bc56724d14b5626d862ea5a701e435286d903190a062e9857505021712968c2830f611cde0b187368ea7024c3a947ad81121eb2967c5b90cc14b360708004a597031406c84e4a1333f6c84c90cca5930dfc1b152c7810216c295fc43f257d4b1693b8999024e26da961cfe321694b06067843f0a32146c7e2863f0b954afe29585189b5f070c0af4347a29a0e041a38daea57b0a0c40152bb86923fb23a0c46f05470a8c235441389de1d042095269846649a2187c64d0a5a18b2089c30f02254046254861491bb2374808869aa57319e43bb851f0a914ade2fd90b2a0a713bc1e491e293cb0f848f1499d933a279452b811f1649292e007801b00ca292a78dc0570b0e414a525c1430309089611282310059276e52589db024e26ba4f1c83d03e9266e4cd8f1b0242047c591499b93c6266c09389b8a56b29248af8bea859b083c12b82cd10054ace5358b41183e457c62c52b19846457c53752af975a3572951c0f92545092615c8248a55b0dfc7f9509b838e426a47bc5cd11ed2ee60488bb8a517177c8a04ea18cfe3a82677c03119dd1fa62e687e88033009400c46058d02181205bc1b1016d488e0d5928a977307345dc40198022006288ac5cd24453c5629b8f14a0cb3f24832846e89f703bc27d50f78a2244521f5c051076e11841f54f9581c643dc04e4df19be23e547c148a7914e3da22f2c2d50bca18420bfc17f1ac1143e321863b1f32143c7e95251869a4942718c5df06c238c47f151698c8e45a2850c53521414aae8c88886a29345246da52a98c9a3ddc185838b1be54a9e1c68366a54b17842584de58a0237928e4c64723913fe60738ff8a547124489748c3918642b2950c3d52292459a935c12111f93e569358f949ca717741768e5285eb1a1c17a42cb8596083c1b1529f87ce0fb4028846e8e6f021c02e80e10e6d4a7629b85190a2a072c31d867c8683037429a8601067b146428a863b0c7e19f41af85ca82b3193419e815906814a6e0cb80b8a533141c26a8508a52f17242e182c90c11381e34491409c0701541f64b1f963e380c7034211850e0842165c2cb04ad49861bf92519b5e3e628f1c5cf24a13b063418ec0a0db1784306917b0cf93c0e10d91e29dfb498c31f895a9df73e4c8364ea39df63c0c1988ea28c47109426e46198c4618643304ed1823e04945174eb58ace498c2ed9251231e013c14e92608c0b192c29886050ce936be34183ad1b5e19da74fce0d1da12c7e04b8e031d3e0a4475a4b05877e0ffa57fc0c71df92bf65828afd07aa2bfa2aec139026215724efc05520e526d6191910e932f265c4ef8121024e26d24efc9df023e2c7a94ac05120e54a4e1aa8324a523192c33c448b8916110a947c2b9085d24b6029804f036515c6181892d0ae14a36082819ea51704140e0819e816f03bc02680b6a51313ac274822c9f231a148714bad975a3e445f851a78b920aa424b91a6832314bc0c851f78ba247da79ec57524c5373e6e78f4108223cf2890d1210af54a1e2e9828305514a16254860ea507175c4ab423b827208ea940c13912fd17b62f684b6a0eb17cc83a527fa41e0caa1a5c89500a62282194c303069604dc194527d8cb2059436a87a8a4f7014c0248184a4f308bc6df423b847625fa93bd2770242049450f527794a6047c5904a4ba4ea292c08f8b18a4eb04840928a16a4e72b7c56b84a915613b5604a8069059a3b52894c095092a44a2938c65d075949be26484729d8b3b1473d81631bc144560e69114a4db18ec321833e85eb0bd41d6526b9be210446fa4f8d8ada159c2d84a9b9f1a2a6a934c5dd0b11499e2f08802a02f43548fd8221202d49962e982830b91498e21c9096a4c302d40798fdaa4bf03cc05a4f4d838247340828f4ca417177c905525d8c8218e419e525b88f606fc3bc512f859e44ba92cc609092e172292bc08f015e489a92ac4350ba242ca01bc0370822002a87cc59b2245415e39d9056a00300d403a86a50dee43e2126c24d006a400282bc4790816415a928c5670b11406e1da925081f703ec80d424986620922880c03701d9407e23e82bd0d79406e161901e8bd30cc42f4442f81d21ae21d8c3b1085d4006800807487f70eec880400b81d201d2004c58d090e1cec80d83fb00160022929c0eb0576103c00245958b321652928c4170969493e326867f07163a862f786769be33a846f8840f1f0d3a86205840d1bf11db61928fed00a604f22c9c6550eda164a701ce03051e0a2c7044e039c060a3475049fd971a28d40938af893cb26744f2498d931a493c501812513f9493e08f812114f126364d1898d024e267a926c531214142368468d82a47701540a14f1da4760aa20bec17d190d1ece02887b294a3)) (q (ReplayFast.packedGroup 6 0x1df429191eb03ca1392291c8db0fb615e227ac0070002034c0398ce90666238c13682690caa3fd43d391d30d3e23547c691e30b0207fc8fb91fd0bc23d4226ac35719d10f6e1ed85b0896700041edc89b11d10a7e88e896281a7001c13480d2840f15e44b140d38b5e034c48f83330caa1eac398839f05a60fcc8df8838826b0b4c1f940d38666034c09a82d3040e0a7c2d780730b5a19543d083db0966259c4078f2310a207fc47f44b386660b4c16b82d909660fcc42544b3800e19543d087110632047418b803f0002019402d821907e61ee401e83cd2482117e0c18c9687b70b4c444888105ae3c8c41481ff10d10a7e1348006840f04d416980d3000e16bc0c181e51ffa2154134820703ff02cc2ef82aa826b001c0c18007025709b46a7412980d6019401e88a30d81034e06981291b8a0cca094c00706ae034c2d788fd05a60ccc09487ff103a0b5c807924b0ff504a61698333000e049c44482d7105209a41f940d39042001c1ab8da5111d01ce1ab800680830db481c4007853e001c3f1800706660104039817b0a5247344374073808201cc2f18007120e194c3d587310f521ddc199829f00d601a403380651ed63b1c6f18f1f09f215340748343073501ce4578501008201cc094800710de1eec44e80d310c2117a094c007124d01ce02088af0a02491c7a04041923e001e14f88af0666001c020888f0fea04a403985011e8204541cd806b00ca1ca4396875d0d3e13d41e4842b093e1354264898112020b141ea885521b625aa039c041000e223c14f80730fe904a61b691cd0d3a045409a8187104238bc0d140fd8b6e19ea020c007053e01043ea833301a2030c0fa902506da4734075c1ab0d39010602085e3115e14047658f4081a70db446040418a8a001c02087d310ea01ce0ff81352399010632987a10eba13c427780410f521ddc2a28007053e0344061806709ce153c42f900d0d4e1b140fd81a1102204ac07e80ff1c1606b474a4007853e22bc204833300b60c548a88129023a12cc2f1803906ea1dec28f80d3116e194c6e287a10f521eac3a5875d0eee1cc42a7839b08f603ac1b681bf056619e433e867f0bc2148c42f84ef00e61a9435387790dd6001c3e490c30de60f6a291c06700ca016c3e1889f0d961f046d540d3866622bc14f915109660c541ba8e59066622bc14f915109660344061806500ce04542f187b503f606143bd8935128e217c29185210a3e0c541ba80390252034c03488a90fb20db438981970ebe084c8b682730b5e0a6c18047d98f96016c33c867f13021f0439787770a9e491424f89010e521d7427783c91fb51f061cd839f06de3fe23bdc06900ca15243b9877b0e221cc41cf82d323da0c5a3dac3150e4112ce0948115081201a403384b30a021fd43f386530f561cc43ec851f10be22f43da87eb1d551ed63da806b00ce22c42428ec30f820e6a45ec0e71b8922c603986a911e60e6a42fc06b00ce01946d584f91bb91f6632987ab0e621e7c3b384fd07361f042aa87ea89673d0425987f48f8301a4033836d06620cec3ec44b38ca61eac398806900ce01946e2839b05a60db4367429f866601ac03380650036003c0b0829f0966050478391dd0aaa1f044478935024a395c73b84f91cfd1f063e0916100ce01a442f47c180ce195c3d08711226246dc43a44b3853e0584457840906660344035806900ce019400d800f096621bc0a087c11e0e406476289070cae1e843d587110e620e6c1b6833b113a0c640a6837102463b0c6d58eab08f24a3a42fc8b110bd12ce4938935117a12ca460d025066522f603391b6853f0a7c49a829f123e473408a833300d2019c1ce814d11520cec1b68da0873b059489a86d2853f0344061816103ea47340d5811503fa192419988bd1182414432987a90f560c147e6836506d21b54398836d053e05941ce85cd029a3a42460c8bd065e0344061816103ea47340d580d3072a1a7245ed1cd022a0ccc0348067116223f444e48b98662409245bc06900ce22c66f3833a915f338470a83330cae14a43d08ce90eba45d48e648ad9d963382294c6530f421c4403480650a5121867ac806906623c7a3edd11911da23423ddc64d23651bce03480650f421e9c3be869f0af61eec3084333918a232c1998861117214b44574333918e1bcc43088ad00d6019432a87a10f3e1d7438d85a90b5a230445e803d079210ac24f87951fae0ccc2f146f3918e22dc43088cb115a194c3cf87671162178c28087db09fa053437948b190c2151445c88af8bc6231c32a87a90eee1ce445787a10eba22c42778fd71bfb0f246f2c49f1fb5218646388ad10c24b9244dc06b00d215b42fd8df690c3147c46588ad0caa1e843cf875d0e361d9c43085e11bfa178c34086750cf622dc326836d11360ccc28087db029a470427f43339196178434086750c9a226c33d836d116e01ac0338de50fb6053419992e98b1a3b6a6f2c8cb0d0219d433d863b115a035400f8de5115e22c48b388bd10061f841af8959088537f643085e10a3e22e46fe92e7a3ee18fc8664dfd8caa1ea43bb9245115d1f4e06885450fa5218645b86550f4e1a7c3c087a10eba147c6fe85e325ce1f6c97488b111961a0443088af22ce22f493ec6470b9e4142430c5d122822184092927c9bfb4a1445788b9116213bc1e48dfd1fb5) (ReplayFast.packedGroup 6 0x3a61aa817b23990356447891f1b4a2082069c5d30b8903460908e608187078c001407387a6452202dc09b0531007e0f88002801701a47344007860a4b22001c073000e000c005835b1cb21fe2005c01f022a002a00fc00300e6052447e87e2801701cc00182d90291000e00381490ca61ea436a87a10e22000c02d814d01a222741a4886f0016048c0b480350639002e0058333000e007c0a483730ca61eac39880d10006016c0a6889d069221bc1cd87a10e22412c12490070d4a0e7c00087b701850346001805b0292007c1b986530f421d742788163018701ac0328c8f0aaa13e464d405b8292194c3d08711120e016c898887480db401c35287b680b7002c0018149000e0ccc1a488b9113d002e00f80730a0e007c0018129000201b400580c302c6068403485551cd606ac0d88eeb1c4e06d402d40c380d201942aa8dc88017007c001800b0a8a052400081bd09f2241c32987a10eba030c08a812510ea25fc10982371f6224ba061c5250ed21cec1fc84f280db0684035806900ca370c0b185551cca3cb40d581b1037a3b9c710805b820233bc80186a4801701ac034800b00b611e423d85551e59016e03580691e5212142aa8f30801701cc06890188007052400f83330006194c3d587310f521b543d3869f00d2019c032806d1b4e01ac7568129034201cc00080d10186016c007816503fa40642aa80330a8a3abc759800b01d211e435286a70d5e03b43598759088a12ec361809d0bca38143d684fb1d25000e034806700ca01b46d3806b1d5a034c00f80730002034402d82f702961e843d490190eba1b547578165122e03a423c8033022e000c92083af09dd01b60a480d300da035449886530f3e1d9c27f848509f9052e329814881ab01b406a80d30666052400089310ca61e7c3b384ff0d6e371206ac5e7029101b60a4801f0666194c3d587310f521b543d3869f02520684039800101a2030c035806700b6003c0b28167006601b40fe90190aaa151476c8edd01d211ec00580ed0d4a1a9c35784450d661d6425d86c3013a179470787ad09f63a62036c01f01a201cc80c80d500ce108467680d100e6030c0038149003e0ccc32987a90daa059c0b280330b1a07f42a2855500da40643d587310f4e1a7c0008067001e03a423c800b01da1a9435784450dee1d6425d86c30bca052c70684fb073a0934217439d811a022474d424d82920ccc0338de71d2d052e0a58067049a33cc9678eb8849b019c2da85bf19be19820a4c00701a625dc03987f5123e0524092888f022a12ca0a4c0730fea247c49a8149115205341ce4149803e09342f18555000e0344039901901aa24d448f87f500d601a400d800f0692050444789550da605940b4814907ee399427c8e6a87ef1f2c000806b07ee3a1c07487cb000201ac2d6842104d225ac7428e5d079a1a321fbc3f709f209b473980e70d1a09a472f44b384d225fa16cc97f042608dc16acfb10fd9093600f80730a8a141a103c11512fd035600f80730a11034e2d484b2803f001c000833301aa030c00f80d304da14a412688df04d20f6c103849f09c21b0416b882f03fe04a2126c333000e000400f80d30a5201cc13485a90fe225dc103849f1262195c36087a70f520b5416c869f0eee183c12685810a9a25f2126c06b00ce01941268df509f236ca126c06b00d2019c3658f2b1db63c3c0a6824c8d9701a4033800509f23ac22c0c06b00d201946fd8f33000a3e6a2a6c49f0a3e15342f1852d127914a647185a912e50f6e2d488e4840f000400f82070b4a16b446f420780d601941ed842b079219543d0877d003e16a410343db81a600041ed40d3803e00042d385af11bd007e069801f066601ac032852912d616bc4c086cb10aa3f1c2c046cb800e1a5e13488268b0316043cd8729093e1df4427842a8a53007c70a412980e6034406181f481a7007c2d68e14803f034c0948d9d0a52000446d8007000219543d5873100e609b42c0882f04d20344061801f03fe07d200fc01f001e0fa496b452981a601cc29485ad0fd914a62d680d30252367400386550f561cc413685810a52212a2c0c6c3066514a600382690caa1e9c34f87a10eba01cc06880c3122207d40ff83ef093e183c2f085290b02058c278437380e60dca094c0d3000216bc2d588da81a7001c32a87a10efa04a4069869704d21b2c32e8649123645ac82188fe8d9719543d080d3130e1df44bf830500e6006c007891b027a45ac47f89412282465c33587088d8b0a0c8c246978aee00042d788e90cfe00f43ed84d58bae4502069c6550f421df42bb80d3088a45ac2bc891b0b5e1f6a069d1d500e6000406880c301a6238c4678ce9101e20bc26a91eb03e9135603984cf0e41034e0358065085616bc47f84c901a504a619980070caa1e843be85770b1601cc03580650c1615ec2bc8043079213541ad831502520b6416b85b10856127c3ca85e1000201a42c080750d4e1a5c4298d348b0301a403291c51b8d14a6035806900ce4ba475841298c1615dc2c581290b61135630585770b1616c419986550f421df42bd821302520b4c16b8e5907e6216a069c72100e7000406988e5000e034c26a807301a616ac00088db101e20bc291c2f109eb492c80740738002034c06a80c3003e003c0398ce909ea236c1f6880f0caa3fd441787a123a6))) (q (q (ReplayFast.packedGroup 6 0xb545a786550f3e1c6c19a82d91f9a0d5c4de42d585ee0b5411b8fba866713e46e542f785b20b56182832b022a0b541b6915d0ca61cc43d083990eba0b4c27883f317760b5c54e42d9800243641828649022e089c11a8f8d1d3d0b565eb82d505a60b5c55285d30d890b5686c8bd705aa0db41cc87290e5a1df434f8f6717ae045c14c8bcd05b2159c5e885790c2a0f2424f84a91fb62ec216ccbcd17ae47dc5d884dd007312a401c42d580020e2c5ab838f071a0db408b863b0c721aec3378671219a2f0451e90c7067a2ec4552842d087e0b5c06e83990e521cac3a5871d1eae3fac5e681ef13950a7e2fd84b6853314b487f41678002475a0a5c001044e46042b98e9e822f059c5e285cd0cfe045c0a58bc3053e1cac3ba829905a618bc24f82d506da45ec81c42d5853e1cac06a839b16e10a7e3d18655178d0a660b38bc50b9a045c0a580d516e20e641b6824d9d4240e431e863906ca43dc2e141678c16045c06a8b71178e19543d587311f1a431c3618aa0822f045c5e3414b978e052c08bc5e10bde045c5e2414b829618f40b3838d050a0d8a0b3c14b0c72431c55080d516e22f1c7b2800102ce235c340824d0cf614cc06e8bc50b9a0bf496a424d8002059c0a58639218e2a8406a8b71178e1a0446b836d071e417c06e8bc509b6173479c862e82cf052c31c90c7154203545b88bc70c621a04298867b06da417c7c88bc482971a040b1814b0a6242520b1c38d0c0619da00ec01d0d85052e5e380010d0203545b888d702962f142f785cd1d420db41c780dd1e724b520a5c681000203545b888d70caa1eac39881170bc219d433b81d306da03741cc82d305ae2a842e9828325a2431c2e380ab029315cc49941178caa1e9c34f80d516e212c47a882d31542174c14183f3230a084c8078b0081ab0004341837f1fe6035408b85330a62052c33b86030291052e00080d5022e14c4299837f1fe618f49648285029307cc06e4117822e2f1c5e180d50a3e052431e86390cda3f4c87b85c31fae17442e68bac8293045c06a837f0d06050e7f38676822f035429a811700020dfc7f98f431d8218f48958129850a4b2208bc37f1fe6035429a8537022e1a0c1ac850b0252173c2d88fbb1d1d04a663a8fd0824709d4933411780020bac2f785cd1d42154c31c91f70f31035606a806903d62ed45e38a3711fa04840f889c881ab1a0c731837f252239241078e8321e619ec89180c38a0636246b48d351afe33c427c833116a901a63558f9880cf17ec8cc40658bf616c201cc5031b090076396869f1ea1006e1ea8d72801f174c330400b836204fa001c00102724842000c00104ce003c001800b003600748608140803b000c00083a70072002c001801d03d61c8200ec065003a019c032800b003a1f543e68ff480cf019c3ff91611015019e32b87a10eba43448bc886e80cb035400ec00100060d4c00e803984ce0cb200fc2bb25990076005801b001e04f2005c01f0bc60074000800304da099c06186530f521ddc03289790072002c1ba40658036003c7e68142803b0004133826d1f9a019c000826d00d2000c1d1833b1152099c1768e151d4616b48f2400b8d061daa000c01d00060004212800b00ca01ae0f5850c80cb002c00e8001084a019470a902b19d24344403400b803a0004212849f000607c42f1834f1c290006001800103c60004032872103d6000a000c065003a127c035801b001e045c410888f024604ec3fa811f0002385400583db0b5e45544bb89810e2a1a7c307858d1d11048e00183590245045e03281170f9a19543d0875d1fea1ffc43791790fa9045e001806706b2292a032c01d000601a4033806506a609cc11b8213022e07c42af81291e0e0b543fa4117803a05242f1849f069d00760b3801d0296058c08b4169847a0aaa0b1c00300d201941a985ad04e6007c0f582130ca61e843be875d02c615ec0b441fd8ba2381a0b4c7ed22f224420b3c01d0296045c001806b00d201940b3842b07920d4c13982130b5a1a8488e891082cf007428380e90005058e2bd8816803b052c08b8003003a058c32a87a10eba05a41ac87d502ce141a0b4c06b00ca10ac1e485ad1029059e001886f22f207ac3ff416380d2019413985ad04263ec4440401d8296045c0b185ad02ce0fbc032806b0b5210ac1e486550f421c443be800300d2003c00e8169048609cc1ac8579053224420b4c06b00d207fc9059189042609a42df829f1ed63c7c2c68f7c82c7045c0a581630caa1e84388877d084205a44888eed0af6492c41c41698caa1e840b387110efa000c0348065001e00740b481fd23d6090c1398359049a0a6689887ec849b3bb47ed884283fb23e42bd8eed04260fcc418416980063c8c0b4826903d63b041ba4169800601a4032827306b245843f641678caa1e8438881670b5a19543d08711102e3bb43fd924b1f61059e18b91551ede084c001806900ca1f8c1ac8272829705240b1896b0296084c1f991e482c716b408b414b8292460c44741238246000a0a4c00306a6048e7608988822f385409188ad022d04a6001801b001e07ac0f8813c8247000c0008ce106b20d4c815916110c9045e0338065022e048c28181848247045c035806900ce01942868f070fbe09cc7bf8df0822f019c032801f00021f7c7838d95000503b628f849f1fad) (ReplayFast.packedGroup 6 0x486745b5800240ca2c0c001147515360008fc48a53000481a42eb80020baa06ec00101b9130e00084c2805b000401641498bde0a0c0a445258bde19fc86382830c8218e4849836921ee19d2288c649250513fe133862e8293052433a42778a5a09da279d0d90a5a038225fc30506ae0512243c101218d11e629690cc87ef3f242d043a5800219fc84890e30c62428475081e707090e0632490e2869f177c7e8415f8c9a057a1a3c0010cfe135c178914b231218cc31885d70bde3a8447b827d0c5e236433a42d98ba23b92116c5d1256d057e000838124a1052684981490fd1054e000864d068d051e95b85b0801300242d5822c822f00044ad819d219a10e42e6835f1df6171c7e284d300730294237401b85063d1c93240098002057c0048bc911d6006c2b380390872425c0a982871d6a0f941ef84eb005a06744ad40bd817a461c02791e28073051c26e800917b200245e780391765006e004814700362efc08b8bd282a7054c8fd42b3800248ba0a3c147045a173c32382b2845b00245df8bd3045a045e0048bc917b6045c7d888fd16120454093821b147e25d4553422d80120b645e94147800200245e488eb069e191c2b381470872433438490970c76190c75a828707ca3a7a0a3c34f00122efc5e488eb17b608b40a38b090cb2403c3d0821306ef1d74829422d80122f6c5e48e8d177e435428a8a3f088208b447e437586ae3f32116c001001223ac08a8127161208b44bf434f800200245e488eb17a60d3c21c85d1219a146431f84e90336425c14284bf253e3f6a1a7c00905b32efc0048bb31ce22f6a16ac2d506be256a16ac5d10872498c2e3856d20d506fe866863f017d006e0048bd3177e2f3c5ec8bb309ba0f9c00d415f80122f6c0df8bcf02be0af628f84e682bf00245df800902be2c240df8bdb179223f40938a3f04ee0e94345415f801206fc5ec815f177e074c28f8009179e2f6c5e48ecd022e1dd45e987390ace2ecc8fb8207893a15020dfc00917b606fc0048bbf0c9200241038bdb022e2f4c2e782b38ab61982104c09704ea2462103c00917b6057c0dfcb09177e002447e8127024a28fc0f289cc82bf00240af8bbf001223ac5e48bdb022e2f4c2b38803017e0d7c0a3851682bf00245df800911d62f24182864917b6045c5e98567017e051c28a8645087e16648314147800213a4944897f2466478a08bcfb111fa084c10340e18002065c23c90d502724b8a06ac21b1f09030e88b8f50803712a400d40bf8872498c1af851880ff1a04316867b0c7618f428a85bf06c5002616c85ab0012169416c400981c200041ba811705b201fc0618d6920e235fc03185370a6a03548d885670fc2200c6c591f70a220a1c14282bd090e137468280dd1b0a02240db80df203e02fc00486db1a6a0ddc197825681c301fc16c85cf0c8e199c33040c38b9e191c82e407f86ea01fc6b48d8905b2159c08b80c31b1647dc24480e08187000408b82d91d1a051c1ba807f1ad2362406a91b10ace191c8918d7f090a030c33180e1219a498c1f28643050e3a7a070c11705b23a340a383751b1206fc06a91b109ba420c6c284bb005e01440258cbd192e021c07086b9251e0acc69a825f1a9d051e8d885670b9e162411482390975030e3019123022e3a3416c8f151cc619e40af863b0186433410482572106478a03fc2d5069e01fc0a343758a06035600082d92362173c08b80d50a5a1a041ed8ed71e2a0dd40a3867b0c0618040f780dc85b30fdc08b850318ea0b6408a84ff0b16192c2b685fb23ee0f9c6bb852509fa045c8fb83e71aee362c26e8d8508fa14a433b8d690cba0af427985c28a530b547fa8afc8a4b2ef48dd8bd089ff0fdc2818c7509fa16c216cc3f70a06336463a82d909fb19fc87142d987ee140c08b85b10b16192c2b685fb218e47dc6c583e709ba35dc6c2847d05b219dc6b4865d057a42cc279c5eb1f921e3482b8d7e85b30b541a78afd00fe28e416c8627101e2a6a26dc67f0bde19d431890e28977000427588a5005911e64bf8305032e1c24496893f01710fde08b852d0d02019c1ed85b087df14b431f86390a2a16ec14c43db8bde173414c839d8c6241421bac6810a5a14244f142778f7e3b5c2dc875e82e30f248cd410180023e4a03fc11701aa0e2c1ad8197030605c40d08161071e0e346828cf1036a040413b83750a6a01fc0bc8fe080ff00040b080dd01be01fc9698c9686eb1efc6c48fc909f235fa1b9c0010a5a1f949518298828f051c16a836d07361ca439587110f46195458382d906310d3e0a3836d204a35841a78d6517820e3c1c5811706e6338c27c8d591f920cf42fd912286e705cc0ae434f97ae31bc08b866b0a5a410c5e68bb109ba12a46ae42d99f3a2ef20a3c2d501aa2bb41a780d516ea0dcc08a838b169e0db40a382d9137a338a1b9c0d506e50d3e16a80d515da0d3c08a83739fea2dd21a7c2d501aa2bb41c5835b05b30b6432180d516ea045c8ae86531fea403c38287a104261d745b6812709de28ac1e481970366478c1b4893f012e2dcc13a87bd151d0b6600080d516ea045c7fa838d16da049c51590d523f607848944147828e450a16ac0d505aa2dd406a82d507162d3c86c830506da045c32a879f0e360cd416c866f0ce226f419e835708820bde193812f02cd0b661b680d50716)) (q (ReplayFast.packedGroup 6 0x16941a9823509c207f400444e187da00a409e91cc83fb07f411a88a10a120d4c6f8856d0c9216743f691cc83fb22842d2850906a624e40fe81f307ce13842468973927a002249cc939114343044508687070122861138237115e0d4c0f885b10a0627240f681db12e6228486c81670fbe11a41f38976939307c411b85b1115e137496585d120ee07b40b387df08d126f62058008931f3ea46008c291b1e315223fcf6b08fe378a4c4d2590b89261e7e4859b0fc126062e285c7012a04024becdc1001125e66de8f11081e3c3a4bbcdf100111ebe7da87ae853b0a741b449739fda25ca4bac26b1f9925ce918818491431924190812f114d0d2e450834b100e3b4a4b5c029002e04f24b3c64921b20c143e443ff87fe37c2453c59d077e3f2c582440b914e102c8098de092c713746f849618c820f1a49ec93d1ec5251e2528c009283314461883f51795102e7ae840b1bb5138e07c84e288af129c1e78456927b378c2068f6a92733f3c6f548d991b20cb2209c4a7079e0fd420949358c9a0dca498c5a9080d24be1c5830e924f084c14b491f87ea35fa48dc75d09de0f3c488c5ad00110dd6049808f055108f611e85df06560dd4320904086eb08f48bf832b0f4619046cf42a78bb2024c0478f1d054d0c2611b8374860f190418483070b120f7c1f2802c866b1b6c488802c829f0dc40a78334922f0ba43174915931e3b444e04911832607143dc49078c7618b2480cb1b1ce22c3a47fd2c524ee278247cc50d1abd23ce107827291db2bfc2f348eb8c92255a474c22f12fd227e2f0852d1ef50bde18282f68fb3459444f42ff8bae0bfa003c0070fb103868b880e086bb18f41ae48e585824b72471c0f92135215634088548deb469c2e2406180c21bd246fc05d2481054601881508ae319242b8476d86061db23b5c08f0ed51cee8b2873a8577174c8d240058576001237bcff30ded0d56824835491b7129c16248d980aa41ea46bc1930d5d23567e4846a91a309b40ff48cf8bbe02ac63c48cb943a3cda1aec64306ba2562463c3bb246501660578058916f22dc5c747b786a643643db48c5846a015419648c18f561cc43d3869f1d6d22f618288b98c9241cc4ef823512fd22de3618ac28c4f0e3c1c6862682cf0d5c36281668dd713c45c341678dd6009c0b348b1832e42d217bc35705ed22be11a813712f11c2e158870a8f4b072c3d247ef8d3a1fbc0c788ad850a037228ec19b0a3922a60cd88a50a32190c11048a58336146a451c22121690666189838f03320daa193c89d046a089c193489f8d56465a44ec325065a04e4362432780061b14193489b87aa2dfa42fc1dd0a110a9642f82a486bb14b41ae862c911f191c2ed9050911304fc64e488181ae3e7a12dc1c904b521e6401906f10eb180422147ed820e04f23e0c10d067d17e63f685310f810e461c885f9247d21be11c8229005921a628f896082d317740b44865818e036c271486189be3fc242fcebf054d216e26984c101b9036606480d903f5215632683930a6619e2429c2f107e521468648e6689b313643a0484b8a0e358228ec4eb0a39210e1bc918c907f18fc28a483994de2b6c04d8bfc89b3031485844c5898a136406e4831a56a2c5a417c38707120372414c541039a146a410c0a901b902962378515014a13aa40ec46b252a11ba40dc30b06f237cc76947ed83ba1fb23e0c6810f81205e1c58e66868b07241a2481586f20d3476748118c9a052c9544329846a0ca2405d1cd100f041409e47ff9c223dd23fdc44124c91fe610988d28feb1b2c37b47f18882170a3efc5fd0bfe03721fbc3f721651bb61bf864d229a1bb4363424d8bde173412642ff85fe3fa2376c6ed21d9052633f81488fb31f643ef47ed83de03723e0c7c10ce91fae17082ef01b91f9e0638fbe8fc7192c2fd867c8897032406c81f48893063c171444788961f8c22484471c7d1f8e7af844d1c85112e7228f7108963d820a1c1430cf108b621c822c89273c9c0ff4355a432124a1a0c53303e617da0a9c2ff0d06054a15fc37f1fe61a0c0f382bf03ae1aec2fb8676857f0dfc7f9868303ce075c2fb80e921ea18e447b415385d617dc7d040e986fe1a0c7cc91030ced001e074837f1fe60c140a980070d3a0d5494990f31d82473493d820b057e076c0f6812f244600b422083408fbf0dfc1a987d31d82294417c81f68e530be439447db83e603723ecc7d30fab14b403447d386fe1a741a98f4c8f9b03c405d400180024b8a3a9c0010ea51f2e0008d928f93000474f44eb800213aa3e1c0011e851f0600092a2844b000411247bb80024b023dcc00125850d0600083408f6f000493047b5800238c2174c00105d11eb60008efa8f47000493f4795800244a22aec0010ab915c600085708f1b000483a477b8002495a1fdc00107f503ee00080fa8eeb0004897476b800248823b4c001226d1d6600092128e7700047ff472b8002206a29fc0010a7d1ca600090308e43000448a471d800233d237bc00120510b8e00082e2870b00041c246f3800221e2375c001127117de00085f68db7000491346d5800237fa369c0011e011b2e000907c8d8b000490746b98002477a186c00106191ade0008e008d5f00048c046ab80023f8a346c001225519c600091088c4f000488d45eb800220fa172c00105c9179e0008e9c8bc7) (ReplayFast.packedGroup 6 0x16cc2cd8c7d0fe6158c4f1459b8ada37c42cd859d0c8a3f242e585c3050a197496d8565177242d22d9c0090b2a1744821856311aa37c22cbc5b1005609c400385970d161924821459780560984134800706ae192426e850d07ce00246f885970b3616748d4830512fe08441df800303f1167e4c789391f0d07f60fe8d988b2b25ac701451d8aea1472180d21d060113667c784d88a3b040428e809313010e564e189c11cc226fa102cb53138a2a5c4e68b928057001c0158205060a47d48e642058056192486c8305064e15cc10283950b9a170c3e983c48b07065c27484410a35036e06d8e1c872b3f34135802b060a4364193820508d247340988235046e089c87480070c92160c2d885070ca20eec1df842b10ca16548f990ef072916560d583648b0719242d488a707ce13741c0c50d12ed08161028305000e19242d785a90d160e04123c24706c50e0683182cf1c390816015830521d214347e6823721b20c9c003864904d6081430d8380840b16c4345859b0b2a410c1dc82048adf190c4b040c7818e0324304451d820216f42d980cd0f2d08164b18008816f08842a0402b840a02dc86c883905ee00a418280070a3a00ac3db84e90a2a07bc234880d0ea60d8a28ec205016e436441c82f7000e00ac01483050f6e13a428a8541093a11a2015d0d910720bdc102897500560c14110851d239a04547e682130b3d0f1e1428320840b02dc41c8975114102de41c89751f9a02dc32890d905ee00a418280070c92052c2c187b6816f16a405b83050c92436441c82f7077e167432840b7907221841e3830907ce3f34324826b016e419c4bb40b7816e08121e3cfcd04d620e4184897521b20bdc18280070b6215bc1f380290056259c1e3820518fa11043db496789d61edc63e820490c3259c2d790d910720bdc18289670b4e0c240038fcd0c9209ac4308651077d218600483e70a0621846f8496792ce20e44ba8fcd21b20bdc01483050c92271c328814a938f473408a8c1509e21d8c3d486531895259e2d490d910720bdc1848975005200ac7e683050c920f9c26e8503001209ac4538df08b0707142c149399272259c61049798b5200224bac2352265259e1e783d317f524e61e883d317d123667d489d69073001c1828fcd046a20e41108fcd046a473409e8e8d18963f3411a91cd027a3a3411b88af84263ec4621489da39a15ee08a82130af5211e26485d108e520e618291cd100e42d21ffc3ff00111f4e2d3865081af035c06283008f6f067c85a41cfa432073c1b2401f8c0219ea003c01f0f6e001c35d87d2800f001c00f47b78f6e007a410cfb106a723f4606416b8c820c84362401f86a63f348e6801f06f205aa00fc06b21b2007c17b8573005622bc410884712cd20861a991cd022a3f34109801f0b3f0c2444e4583860a3d341b2434b89de2afa00fc353239a007c0f5834b003e07ac2cf401f86a6473400f858306f2399c4e943fd87ba1adc41c840707fa2084236489d989615ee32987a10eba1df4278857b184520e6135842a8f2f15cc4c08fcb0c11160e1a5801e864310dc84b416b82d6097419d42cb892a171a00fd0c121b20c8411a82270b3e007c2759016803f430486c82270b3e000c2c1832105960d4c035864913a619441df8115081206ac0d8848306d216dc28389eb003e36ec625469da21a145a2cfd0d921820c8411382350c9204f408481050b0619442cf87c906d2170428d459f8b0643041908235027a0414328823702124364117864906d21fb42e0889d027a0414190836904ea274c1bd869d022a084c3cb83c90b3d1e5e03588390d6e1e5c236489d913a23164ad8c4a913b29d44fd8c5d185a03446014895980231647308c289073084c32987a10efa1bf42bd8839052e2b6a3c8c3d518511a761be869c8b3f194c3d0877d0eba15f427b8c228b0716a403544d5982e0f3c5fb445b87a20f4c55443e987a20f4c5f0432d886e41ba12bc59f04e508161f389bc83fb24e4728415b87e246ac3f040b78c4a334a035c35312ea01ac22d84d503fa0d4c0f580b702b6161c1ef92251139056e05b81fd06a6116c26a85b121b20c9c1dc864908d20c142ca40b783fa078c1a981eb08b6231426a864909ba0f9c2c1858707d20cb41da81150b4a056c05b89cb11fa271a05bc1a112f223646fc80b7214e39448fc89e082b7116c46281fd07d20ed40f188951faa056c196908303d6135426e81a1072e192418a80b7214e339c1398257041e0ab470d8205153e476c543420592f227841028791127236624f0cdd71e9e103c7a542059bf2081479d445b88b6277e11b91e288b7135422d89df06a625f24efc5b106a607f486c83270d121374965865d086e11a423880a90fbd116e0fe81eb03fa450426a835321b200241938dc10b6215bc1a98deb08b61234248863b0c8638a419249d797ae2ec42548bcc89ab16ac4eb868709aa0f9a4ebc9d700d707f40f1806a93af0d4c324906712f9274e911869c939b053458f49c99da60de40e4833a9273103c72648d991b227bc25389d28e1f3f2489187e089731c3c25c445b89ba37ac22d848d078d236625284af13ad07f61a98fcd04d607f2450c095086e059a0fec64903fa138634390e283fb22841a981fd09c223648f185b0803f3c7c7238f6b003e3df2270c2370b6207f61a98fcd1142))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c01641378242174c8a2822f028a08f43828651064a45f4393813702ce22840b58597053616c41ee856f083611b22cbc7270ca21c140a292c70b2d1c9e09086510c9249e42e9802b20a2212a382c12124f2174c01586490bde19fc17890670c5d1946090822f104d165e0909279045e23cc2cb423d824208bc11e830512fe24fc0d79286887b10f430085c2847b0484117865103ff0aec026928682d3174c8ce85c90b8a005c43a4145824249e42e99145005608bc32489df0ace1c9c11e83df07ca059c362814504da05a40ff84610e0a1fb2393c121045e19447e6812124f2277c2d6802b0c9209b418f8169118e437c382c7e10cc64722328c8e90243048411b8dbf024208dc324802b2362277c2e785670ca20f7c1f286c51f9a25fc1308211005a041408383650cca1982002cf531bae3d2c4f08f171c720012375ce551c7636647288e4d24a638921a1ce3d1c3e382c1a18d908daf13bc55b4651824208dc2b385ad13be00ac32483051f9a0c244bf826100aa08447ea923921521b4c075c7e10cde03aa2decd1b001234842078c8080df0eec03745b38cda24cc2e1459d8886337400f457b90b611aa23cc82f06c90e261c48a50860711e4924425b805a11043d641659302024c08087f10059056686c8583064d04be3268f770716096a090c57b02420c0c0b2812f064a4aec098872704ba0562097c12f0af7059444e8fcc825f0594090812f25523ddc0ce876c8653127494b412f82420ca40b28fcd239a04bc2bd84f39f9a43641818649102111e631f908e824300ac0b28fcd044e048486c823502da473408a821310410e562818d6086a710942108fda82cb0d240b2424f899e479a05fc52d07de11e405f890682cb04840b285cd11d50596015812102ca13cc1a9824f1d4a25fa127c3530c9200ac090812b060a001c08a824f22ba1c1432987a7233623f434f8ab717be3044162905f05ae11341b690f105290d4e1a984b284a7436409c813102020c8c18286490c9617ec12983bf04c237da0b2c165096505b62968e8d09750596324802b024204ac754868102da04541ab8305000e05942968661072a194c3d58731219203f607e8362872b0e5432987a10eba13c45178b5115262e045bb814d013632820b2c165005604841ab8115000e1924095859d22ba23f43988ab70d8630422cec39514622de40688b8282cb04541ab80070b3a457432987310dae1e843ae84f1183e05944ee4353822a0d4a095c5d120a10486015864909fa0c1409090e50256212a19ac5730c9617ec1df825d1bed04ae09584b283471aec0cb80010c8904ae0908115000e04ac0d181ab060a379c1b241a391fa2e2a095c121022a0c14872800703460cd40cb85b305ae141c09545b391fa2ada0b2c6c302ca2b1454643358346045418290d906ca0da41b682870006160c47e905f156d068e08a81a3032e093a0d1c115060a43641b482870006160c127412182420cd47e68235239a068c1dcc17b1ac1068e182836d10160d92090c33506ae0484259830506da0d940c381150772457485f86d703460594514814d14b50ee64cc90bf03450486182833506da0d9409084b3060a0db41b28187022a42fc8ae88fd0e62068c3618a028243001c1ab818702423ec485f865904261e844bf875d022a13c40d18a2e824328cc4e190bf034604845c34335a04a0cd48e681151f9a084c00383b88b3b23f45c343b98ca61e843ae8fb10dd50cd6003835703f10b7e32b84a905bd093e47e8b8281c316bc004402b849e16ac12785af01c200ac2ce83350c92093c2e6895706ae14341f38c2d18ba46ec6bb4335860a093c00387970be60ee446582870b7e0cd2070c24f0b5e03822cac4ef18290cd612785cd21b2001c265846b07c60f7419a40e1800e167407085b30b2a0ee60038305049e17cc46585bf0c9217341dc90870c4211ac32888b88b67167401582690c92093c2e683b9060a43644bf9281026216f408085b30b851e5e324824f0b9a255c18290d900560d5c00384690b7a25fc46b90148b6719441e2459d8056001c1ab824f0c923e440fc456386d2287494643b98b4e093e1278c63049e158c11b897f000e0c144ef802b06ae19543d0875d077216740708c488b3b01543cb9024877304541e484f71715093e2b189df046e25fc02a80070ace0c14127859d236216b401583570b661edc369802d077225ac8fd8c4a8f6f042408288c51fa91e5e1b6880706c916ce02a91b10caa1e843d387ab0eba1a7c39885b30f2e1b4c01687e107be17847a88aa722e62aca3cbc305020a43241b245b3879213bc5c74563800e16742b180e10b66312a2dec30521b200ac0038323027204c40018101049d03861828197114603822d9c5b3115e25fa2d9c11511fa30522cec305000e08bc14183f305c2232a127c211050e093c46545638ac600ac1ab800704da09a44bf8115060a07e42ce8ea90b6629d45708c631752300c16b809b195916ce32a87ab0e6223f445b8c2a8b3b167440390092169167602a804d108d094e86c80030ada094a2b1c5630b61166e1f890590b85165e2e991848ac700ac138859b0ac600ac18f800723ea165a129c2530421166e259802a8ac700ac1ab85090ac5165600486590f421df45fa91951885158e015826912fe001c01583570b2e0c7c32485950012) (ReplayFast.packedGroup 6 0x4a5c06384910e81091e00e91e3046f16b432987a70d3e1e843ae83c903f908be5f890ad178907f6277822e803b08dc2e7856723c607f41f0859b003a0f2432c87a10f4e1d743a1869f04a613bc1238d7e84a713bc2b3825305a2178440191f7041e0b32168cf510c1e2db42578b84859b002469a8d7f180a0b44607425395722ad454e8f19157908de8f181fd07c2007428141fd803a16b48f182530792194c3d0875d230e173c2b3859b21060b3411b81fd09de2f9a11bc6530f421d7411b800909de34d46bf8bdd17ca0b462c68f1284a71084281401d911e0072123cc25180e0fd45dd401d8b5a000c8f183c90b9e159c2cd801d04a619643d0875d09de2eac5ee824717c9094e11b86590f421d742778c25180e2eec123c3f51ab108de32987a10f4e1d2c34f8236803b0d6c00e824717ce29148af8b12848f19643d587310f421d742778aa90d862dda00ec6590f4e1a7c3d0874b046e19643d387430f421d742778c11184a301c5dd8fa7003908de11b85e10fc210b4227800883fb194c3d4877709ba091c129826d04e200244f085bd052207f211ac787250a10b411a425389ba00246ac8d5d094a2502123cad5241a2a8a11bd173001108d62f087e0845f2e3c6158ac317d6236c5df42278ca61e843ae8e71149245e44ec41af8b9e159c03741a38d6e11ca0b2d1b1025d052e248848f0cf505261c6828505a104f621a80dc826f0a0c09b8148827324b405c412f8c06180406e412b8976199c0b241218b9a17bc2a941098d060e0c30341038b46261a075c43912b6146431f866723ed02d631f85c280831a0c1d091930a9100ae2a4851f00820e6a00ec52d0d02060c2b240038242000c86c8305003a0d2412a8f091fda36fc75d8103044e08d42b8846d18950076015801d0169030e60d83d517f10076001830521b219241ab801d05ed02d6001802b060a436432480c3060e157409c81a30c92000c015864b060a030c86c83070aba191409884ed060a000c3248253003b0cd47e6400380060d247f6830521b2007432480b50bae03ac843832708d210dc2f8862108de06bc054847881d7000c05a924f003a14446df8235044e436407582f708d217c4084838909d615048664109816a000c92783bc81d7000c1a480b5003a36fc7f68121249e08d408440b5800636fc11a83491fda0c1486c801d0c9202d48728edf064e04bc2e89043020211a421b9297092206c48c540b5800603ac09092791b7e08d41a48fed21b200742e8810905ee22842b98469252e031c24880b508dd042609e880702122312075cdbf046a0d24182864d07163ddc279810b067d000e00e86490056453c00140c389664732003c2830ac5000e18280c321ca192400e802b0256141c001800706aa46f42e8866121b203ac11a814b026216040808469086e10f41e382470cd21fbc1fe88bd015211c20a5c649003a00ac095800701860c148728355000603ac11a8507237a174433090d9202a064c08086af064211a421e83c706be198c3f783fd117a409a075c30521ca141c01590d9024219244bf9281026204040d1823681870c1400e80c3045e12fc943893f12fe02c440340c3803a1744015830521b21924183835705ee25d445083250052030c82180eb0295030e00e90d9060e0bdc23485e1060a0d5c19282130242000c0038c4717362b3c0618c40860f192400e802b0256137a11bccf116c630bc0a689e8800708dc7e6801d21b20c1c184802b060a19244ef856707be0f9413082110006201c3f683650cca410a183c2370bb60c1c19543c598722f6a1dec12118950ee62eb867f0bde424442d891685370f14238406f80de16220b6c3dd0b6105661f28588803b05b400e8fcd239a048411b811502b20a6a0b6c16d003a3f3411b812118ba300c9508c2c82db0ef400e8fcd046a089c86c816d003a47341dc84df800e07e21dec01d1f9a473411b8121077911b686c84ea88bb302461383f51779110e49c800888373edc20543f789e230821f5c79118010f7628085f8863f125c33a423d87ce002428184dd0b3d081628085b0839f21e41db906e82d72b045f4809b14a904de31c87e881fb071433c40eb8c72198c2e1401d8d2e09a41a4802b0c9203ac259831f21b2007494081310202068a00ec34909660d5c18f81cf01d609b4134802b0242001c32480fd026e05ac754811503f21a0433082990bc216dc44a8205003a0f7207ec34906ae03ac136802b0c9203f40b5c5ef0cfe17342d7862f07b6137c3d740fd86ae001c07e81f8826f277c2d6923881fb09a4259831f069200ac31d8ea9022a03ac1368121000e192434086610a5a25642e780fd112a0d7c0b583dd05ae34f4656828f1a1d03ae1348121060a25fc08a823d250203ac09b829a87bb2ac41ee8ac081d70484134897f022a0c1411e834900564364130928102620404108800301d60a6a1eece6115b1091e331866f048d03ae4bf89df076e03aa11ec26912fe0d5c090896b047a0ef608a829b97e631047308c12847b277c2d6923282d72e845be8e611719059e2e285c70ae6110a09bc64913be16b48544121824249e42e9802b026e15b432585fb0b52059c12f83f682cf048411792790ba604dc2d291450056169c2d480090ca20c948be85fb256e15b432582ab08ba0fac02686c5077a1684131840a828b)) (q (ReplayFast.packedGroup 6 0x1cc43d4877710a600ac5564383803a214c54842e195de2c3c32a87a90f561ddc398802b162d05a67388b24825316bc12340d181a2000c094838302d2000c094c655007a1e8438882e100120fa44078ff509862fac5208bdf02521a048aa83ef06ba12fc96c89cf03de189a261d161024e29244c88a010d0214042e98c750cc10fa6001886d142a2c5c5868b0b0d0214b49358f1507d226aa170c00307a62fac4788b0b17be1a0440783ef1e2a2aa496c87eb07e505a6001801d0caa00f43d583d507a2002439881290ba6130c7fa859505060fcc16982e107320db400d923d06c616ec92c835d02d116565c788b51706245434083ef1e2a07bc11144c380062c9458c887307e61a041f78f1505de088e09790c682533ec400e80010252203c7fa856f04462adc4c686810a5a3c541f4c50103de159409784c3071a19ea094c7a70d3e04a457842f7918229ea094cb25164229e458c868120be227c7a840d190a6007c00180d107d20f6c4078aaa81a32c5c1ed8b0c803f16bc89f8008803b000419381290b2e034400e83590d06194c3d4877705ee0dfc7f98ec103da0b9c0ed80dd0a92147c00f42f794ce2fdc569809b1d821f3465841298002007419380d100060f1c2ca915d0e3204a417b82df148643444ea459786b20bb476040d191a603421c1d13f12f103461c180d1064e16842cb83591f62086c2db88350b462aaa2dbce711f62086c32987a71d821a7c1699011157d165e00183590ca6165c4368b0d0b473b040f682e703b60374097833d8a6a10fc19e45978f4e1a7c76082d3202211b21c1c597003a0e0c2cb801d1f62086c7388ab88b4303441ac83dd064d167e86e91e08b2f0074001890087bb0bec76040d181a2165c1ee8fb122c2086c4d045979ce20f767d8821b140643444d14383901e2ab2068c327000600741ee80d105ef194c3d487770b2e285417b83830a91165e2a4851f248a01a459943dd803a000c329919b0b5e00241e883dc81a32c3c50c8b1b01a226c22cac9ed14ce434459c4581901e2802193c581064e00049584581864e000c0008b44864f0c9c00182268ae319343e1456f901e158e7fa8ac3024e284a193c8d30599089e5928e71162d04a64f88a6b22aa2d0200ec8d3025235842aa82270d12007443e4227844e04a419385011ac10c9e32987a10002000c27683268253158c094801d8c02180c1bf801c8253158c2b785310d120dfc33b801d0c7a04a22b7c68910f9158e1ac82278002000c113455d901e2cda113c6530f421c4419382270ab900767f9801c8abb267418c8b24842315d410842d98ada0b6221ec57308790bfe34382fe864315cc19042d59fc21b52052c0c1014906fe3768ed2822f045c16a81be8a8303243dd451181221ed227bc0e7200113ce078876a89db1df42798f0309d913ce58b9195001113b655391951565137e31b86251f69116e22d803c89ab10346ba446d88da2c4a25fc283021e392225dca771ce229e2224c5d307e64a1c6db808f015a112436592d90c8204040c9893e826b04d480844b394d6457c60f4131805204c43d144498506006c1b3923d092e1122252c5d30506431c50e87df131111e61b685e1247911b67388b2087d3203c55942cd901e0b3219acc2322c227d2193ca6f061f2d148af8c22859b2acc7388ac284a3203c592424787a2002211bcabb14fe3dbc505422f87d213520b7c2eb0d960eb2000c5a50b5a0002037c0110da900060b7822f0002478c2b385cf0c9a191c18588171faa01ba117c22f0b9e04ac2d582cc845f191c2e7905102de08bc8f180030ce607a489d85ad0cb21e843ae83c91faa48a44b28594845f07940b741fd84a208420b7c16f00a2478a0d7c65506ee1e820c8c4f724ea276c4c9416f825605bc0fc8001035e0e2c0c841af8b5a05bc0c880010c9a3a848f185670b9e166c26e83510a06000436f8263064d06468f1812b0b5608da0b7c5ad0322478c1e4812b00020e2c2d5816e8323000418591e31faa0f2409586470b5605bc326830f035d05be32987a70d3e1e843ae81fc8257478c2d68fd5000204ac131837902de3862095c5ad06aa173c8f185670b561694281859b066900760ef87da8003007433991e3000206442d583c90b5a19543d3869f0f421d74123822e800300048f191b10b9e007432385ad21063f54330819721ae04aa166c68b19ad06462e786471fa20006166801d0322478c8d881970b06435c3558001202d064632385cf20a20644166d1e307920b320c8c5cf003a191c8f191b10a72065c2c1905121ae00040c887b884ff1aac13f42358f4e1a7c3d0874b0469113e2778b2487fb2afc7b78a0e87c317bc40143dd962e0f1e1bf824c877b07cc3c643958bba0d5a1c4c2831ca50e0e28f806886af191c7e8401d86ae16b400e839486af16ac2d691e30b4a007428184dd0b9e159c2cd8271064d007600e83558b9e191c29c434983b607b40b2433f8d06173c66b433589ba0c9e0048c97199e35fa17bcb0d21a2274200ec2f7003a159c193832b88724992193c56723c6173c00e832585061bd2184c85f25b50c1e39f908a85ef478c00e805185760144943401d8b4a16ac00e42d19b5e0612117c22f1821091e277800917be2adc46d8b82803b478c1e485cf0ace00741668253048d0b3632987a10eba1652129c43923ee) (ReplayFast.packedGroup 6 0x48d2068c5af01a1045e166822681a313b44434069800604d408b80d100d20d0432a900f04260c3c1e581711fea049c4078ab682e31e9c34f8170879704d40688069201e084c18786550f421c44407811707f90d0632a880f201e1e843d382130efa1a7c1878a0f140e213c1cd406980d2045c32a80d1026a0d0459986550f561cc47d88213061e2bcc3618a7a877b0c4c11243418f521ddc3d3869f017e0d040b8c171073710e42e88fdb231e48ac24f80f30c1e1784973929d0b8e14d44564341967600f46fe854e861f17441419287016202ac190808f0d561bdc50e8627025e10d42e340d1822e01a409a80d1101e403c109856301b70a0c1f992870642023c05886ab0dee036c27940d19696226457d830f01a22a12187c6550f4e1a7c3d0877d0ba215741628439093e213c23542eb8426047a08bc135022e0bac33f8283097e424c1c7838d086a0ee2175c11705d6148c59b42ff85a613d2175c2eb022e048409a42eb80d2045c3428283235a3f7431b88ca843b0a0c46542179ede28c208bc21d042e0bac32a8069026a045c3d587310f521ddc563802b15290bae0348135043a085c08b880f0caa1ea488f877715e600ac59642378cb21e848c88ab6822f42442f791f70c7e18e408b8ea0842f087409a85a707b608dc2d785ef0012194c3d0875d042d08de1ed80e1101e00f41e98b18843b04d410e84cb046e47547ed426f850e1bda127c55d15a108de32a87a10e2215745618a131ede2a1210ec0090caa1e8410e85631509087640791911649085e26786850ba211a4317824f080609bc20583c90dad01a6001806882370dfc7f98689250618c47cc83410ced01a6034811b0ff2403a090d21f06e1046e034811b0d060dfc25f411b826a2264068c371166d01a609a80d1101e158c40786590f421df42bc83c900d2281c8af8ab681a304d40688a85007a0f240348a7a81a3048411b82eb026a19643d0875d1f6200f410e8217079201a443d8a17163221dc93583cd07a613c44d7800902360d6404080d080d30dfc7f986831e2a01a47ed918f208614d407986370c62134406e42eb826a174459f8b251132195401e83d30f520f240048b370eee0c3c21c8fdb23ee094c45484cd0fbd08de09a823705d609442b142eb901e08de34481350242410c12882371509094634490430c6218dc7e984d11f3207cc47042378c6604d42e88251007a0f4c59b80090b52094a090c121046e0f1c2b74237878e2c9401e815387a60382090c153026a2004090856e82a704d44008121166e200411b82ea8243133c09081df0746054a175c4cf03be20042eb82ff0aa61d0421982ea8707178425b43718872499400d863f022d0d7614190c525b243ec365430f8c7e15cc2ba9099022e0f8c39d42e1850612dc2ff88ca846f077c1de42118052067a0e5cde9003d04d6752801f8006000400f801d1622290c7fa812717c500760018001003e04d400e81cb0422457c11b42bb8cfe046211bcc23182e457432b87310f521ddc015924509650846000801f026a00740e586530f4e1a7c3d0875d149e42b453380e10966404416b82d307e6282a0e5c001003e04d459c865309ce1ea45a2851f0eee136c9228b40834b0c441084135834a072c000801f22be303400e8001003e069415d830f223e0d74000801f0caa1e8438892b3026a1b0c11b42bb834a072c8af8001003e0c3c1ed8c0c8397000400f801d168a072c5a08001003e447c597835d026a091e3618a7e83970f6c59741a5803a007c0008a6f003e000488f8a5f07b60d745358135031b1b0c505401d8002007400f8a3315ee457c5c3416987ea3e0a08cc5cd2279007e0018119003e0074418864d06160e2c8628ea102d206345778a771eca2c4a0c6c80f1fea049c55441698b02285209ad287057624fc86283f309e6004c0e5819f25b214ac21f883e823f431478683f28233000c0b4801f201e086410f880f026a0e2c185803d07aa0f441e58247218a3fd450188371076263408f811882d3007c09a801d007a0f54578838b0c9a3a84590816900c22c6c4978b1882d30b4c16b83f314f104d600f8169201e3fd401e821f043226741ea83d10796091c0b08929124a295c08cc1190269034634880d0826b1a441a8808101a31a9c03b8c88813315b43ac406189521e6a00fc061003e000c04c880f01a204d48af8dc505a60fcc5544135948a28041f982d3096211e425140d1803a28b48af8b76813300745778b130caa1eac398839f0d860b4c1f98a7680c7147c1b687e280c30074068801f000600f47d883d707aa0f2c03086550f4e1e7c34f871b066e018c407821905c20e0c09a86550f561cc43d487770f4e1a7c3d087110dc245dc6e290b70736003434a869306e20dbc38686dd031a069404c869b089a1af494284890a9504d6501813514a50e0e40786550f421c4460c8a4d121e2ae48bb83f30d260b4c25886c1094612b41b8901e85c32e145c581351525018e00e86550f561cc4578839f05a60fcc23686c30975018600f801d01a200f41e880091f620f2c1ea83d716a20b847fa806100c616a416f8b6880c716a45b24061843219543d087a70f561b843c0873116ba289408c90b7073601842c9859100c6003439291a309cd0b860018ae905be2b9200fc01d01a2007c00182e1101e0e0c95a86550f56))) (q (q (ReplayFast.packedGroup 6 0x105e2b3832a8817105c8f441c981ba1afc0e2926c8387070c0e44403892218221e2c34d1392100c1bc825f0789100e1a6884a87fb0d342b843ef9eaa26921f6c0270026090a1e2c689069a0eb21d5c7c10c890ea6135858886970f2410991e2866f159c8fb432994de0ca45a2430d87be0f941864329824e308a003c5730ff6001a183cc27024e29c2180d02d07590b463b987388393072434e424f87a6093a156c3d316150a0618590c484fb013c92f42799f924194238424fa29200220fecc0307aa30b2006c64d0019074e46c8c55128e2f5a0e6c30b071643120c5c3c518c104b62e890cd087204b20c0c053048505fe2e884391fb612f494b863f12b643340e68f8e82670c2c0fe40b181620f8c937411987a60f445bb406f8cfe17bc08c8ea10cea074c42d400d87161b7a002c06f0082000c006800502660d6c26584cf11f2419a099c06900820064006800509a61874833863303aa04f2037c00d000a134c26084cf0cfe421c12686370c4d0016020800300de0034002835b0b5e174491b895680df051c002c181000a14340208025800647fa002c18b02fe003403485770ba216bc0028025019a033c037922a800b00342d3818b00d216bc12781d503c2182c2e881a10f1a09e42348013005e02bc099805908060b44237826d04c210d400286eb01ba0ab414287571f2909e6020800d0f1a11a4034857707da45bc0d687b8849f19fc08c823784da35820c5c503030316bc0064059815e36a2006c06900b20104001818106b6093c6af800d0ba23ed403480410ba2000c0c0835b049e357c00682370012089c330856d20ee07640f4855b0fbe0c0438487ff0315093e11b81810a1108de020800303020d6c6b0804100060034264818106b615142e884450ac2155433084091ab6358c23d842108523c848808c86840f174423785c3212e02a43a9418b8cb21e840c58b3307a63c0c55f406f80de0fb20c5c6590f421d741a5880f16650606006814783ca01a2096c3290b850036001800c81d710dc016407ba1ae0fb203bc04300ed0036020800d06b6212a038d2d104ce4a1a02cc0b31f62084c943400d82c2010403481a1001a1a2c02c82890166135c075812d030632bc0388c8700f60602096cd5f197609c40388c9481d702cc14481610342102404083ab07510166006806900b201de1e5863f040d0166127800d8ba201a42bb800d207e01642d885fb1dfe4adc140846904fa10d416a812d026600b202cc577001a00242e880590872051a02cc6590f42464411b880f163100360348307001a09a4468400d80d20034021c5d101d63ecc1e5400d810219643d08ea521d610240b08069008219643d3869f0ba200f41e483fd2456003453d8b2d15e62c6482f8f510dd20db42f080af08d209ba006c5d100d200f41e4922b008611140d0880f04323fd455b8845108204541e6811d00b21a4434a800d0d261a9c36e86fb0e8e01dc0c58279086231fc6428c91032616fc2e082be860f02040b0844500d20cdc14480b30756378c1838e46866f01a41f7833701d7065c07543378cb21e848758081081205842d4804107fa0cdc545880f15c50ff6599880f15990cde32c879f0e361e9c34f8337007a32240218b3114f62c9c579887b029e3d4416285e508fa10ba19bc6590f3e1c6c407821f04323fd419b803d19122adc4228077079a047480543ef80d2174482186370c66357c79a91bd08420fbc097813c8083000c02043ef899a3fda1f4c4a90792243218fc5d1086a124423540fb8f2a0c7a020c06903c62dbc0f381d701f61a0c0208ef3025e1b22020c5d100810f5e24c849b0cf503ee2bb8069008203ec0f18b6f03ce075c2ef80b305da36c48c4827d01ba10d4857920b097a0acc2348f248757108471643a9992a1e2465d42bf88d24414143802c82e31f7c09e40fb82e201042e880690aee078c5b780fb0c6615cc2ba856d09061b6c1eb83e30b6103ee0f18b6f03ce075c09e87df01f60e84472909d07d103ee0f18b6f03ae079c09e87df0ba20ea42d882bf07561ca407d8885086a474215fc1e303ae0afc0f387df0ba20fa421b84351daa16fc3fa8367015e06ac03e83e30d9e109423943e98ba2425c143871d041e11ac4a683e88753075c2e883a9208618dc8d083650e3a16fc8e843e984e6020c238846b084e01121ebc5750ae619042e883630ef6170423843cb887247ea09ec5d1220a170c142813c840f10e48fb87091152081a0b8c04102e201a42e886870e6a492427086370c1606842d782fb03c623dc2868d5f1a9a09a413082711a4634cc64a815101ce32ec37c80a91a821b2c14287cb06c90d0626a8d7c859b2c944078ac2822f4804365404180d2045c020837f1fe60af60f381d701a304bc91e4041822e034432c87a1057a3c0c3d4877700d20b3455781eb1e062ab441a868306fe010416984b10bc219dc35d8aaa859b034408b82bd0cb21e847918f030f521ddc55f82cd248a2ae2166cf231e061f5455b42bd81a2045c32c87a90eee1a0c034817108da2404922886d06fe010416984b10bc20af433d404183ce3b040eb812f0081045e08b86590f421df40349157089109be13786da857f48640ab831306c9089e2bb85b081a301a4068817105f60afa0b8c1eb00d1034603480d103d616bc03481e30a1a1764343844904d2) (ReplayFast.packedGroup 6 0x287c777923b0136327447f86a1079e32f42808008841711e4245800104262c4c446822b150208fc83782750416126c27591fb0931126e540848b08f200041098b1300a6013c4b284998ca6287c3d0809b239508fe216848b16762c845899089001216b423c422b8ace4994115823f242e1104016448b88f22c845a5848309130f24350448380863ad223cc483167611e45998b411642194c3d0875d22ce081c589448388f22ccc5a08b210ca61e843ae91671626151403b447996662d0459086530f421d748b38b130f521ddc27783c908f22cec6f2854e88f32d0459086530f421d746da8009143e45e44db8b3322ce2c4c0028501126a2d2a236c4dd19711126812865906da4ae43d44437936e11243268391086e1f5c0374437886e11264dc80050b5626ca21bc61f05a619fc36387491372269c1b684a28867149c2a44431872248fc2eb83930af510be52e83f51479108e01180930022025412185d30b910a4e10991828257000c58d8c1b02562ae41498c171bd20142149c29318360104211429382562ae40e68c1c82570a4c5c281c318360a4c5c28c1d0d06000c58d8041201e305c1098647208604aa149cc1b00062c6c2178c1905ae4a94149880f182d0a4e60d880304ea302c19b800104260a4c18b442f80062c6c1cb84230b56305a211cc0b183a3bc455c81cd18360fc403444038bc610062968299059e18b2120c6830d9105de41482408277169c6724047808e05dc001813a878b127406e415d878a0572096d0cb02590fc60cb828308010ec631991f686bb08cc000433b98522e9c5a48dd114e50c9e33887530a850c1e6cb8b4885c319cc17040c980062d1c0648c27060e454217ac26d1961032619380c9188a160c0cb833b15ba0fc462b83b118be086c17a836d0fb217d449690d71a2d0cee19d835c819303241418c45032e100696f875e87e30cec1f8835d17fd0fc61d88c5f0ce62b740648ba50676314c14ec4a922261cb4361413184760c140c98e33053a04c21d8cc610cfe0ec48b48c56876319fc2e68661000617bc31987e9218e005c8f78c668677311413b8c6085eb0c540648ba515ba47bc892425189561c1a064c33b0192094417a826910a5043e8628283247a006c08783210c7a0d9c87d84970e423ee428843798ba60a0c91e801b021e334424b80c71f720a92064c0c9067609446308683097d032619d8251019209ec1b381971889032619d82510192063c141836681930cec12880c90ba6431414186411311032619d825112f61da406480d086770dfc630425b833a096a128c327184e0de4538830709e23e043ae877315ba0c548f78c570b5a2f5419d8c5f04a2314c257854e84a30de41d88bff04a231821d8c00306aa315c8f78b4706f2111418385f50afd0de60f5837918ae191c2e78fd118c10de656e8003168e0d748f785f50b3d0d7603b8c448677086c2d58c56864f000c5a342f995ea2cec16b8a7c84cf427c32a42218a1a39f20e1c3b106163cd40af884303860d3440a90ed050a0a1c5db8379044249c413382f9064e0cec2e1825d24b90cee1938213069a1d3400184030caa1e84388833b062e2c5a19dccc5088d0be61bc834d04422edc93882670e9a0c2c79a815f0801099e0e1834d06163cd40af8815108643b41428bb704ce170c1f885b508de03bc21742678806031c2174221869a0d746b28bb704ce0be41858f3502be070c1a690ed050a0884294842f0845099e17c81c306163cd40af90ed050a2edc19d82210a5210bc1338326885f17443a0433b869a3b4c1bc826704be007c19d842f1bdd0d76133851f1da60de4218801f06ba10be0e1834d06163cd40af8815108610ba218c30b0a3e070c1a68f3502be20544218bb71896108c217c3f104a5108e3e68401996229d4570809b18050fc631f86390a2a206a0e1c3b103863b4c1858f3502be43b414283c503da1f2c21a843f064e312a0e1c1c30763078c1e241c386f2070c12e8e1883870ec434490ed06163cd40af82851da637bc289843f038607b43e543b187620d341bc83ad03c6097c4e443b186f20d3476983ad06163cd40e08729087e0d766f7825f1c310d0e3238683209d0c961c58f771ee6064c196828706490cb61f291e2864b176c39590410db50b862b38d9f0c8e0dc414190c724ca0cb437b86ab213a24fc1ae8a1d05c23eb404c40518bba159c339828323c60c9493180508673073410e432b86720d6a0ecc2b11b45027e32e84728093186c7ef40178b5e16ac00b835f085d005e0ec80490c3a16ac1f3832b04d609a400b84b5137901262d580490656014c0278964809316ac195804f00ae01242e681a10416000c2d582670b4e09ac12e826903020cac00b802f08620fc420090a508ea3bdc90481610012373c71b84471b3637040b98343013e1ad435886a90e66108c6ef83b11bb510c6134826b137a16ac195801703b21734314848b0b8618cc87141d98b9a16ac1958057009e0164238892d050a1bca024c5ab012607a40ec878d0656012402b80170d0a17342d3826909fe42942af8972885f24b4195c20b0006090a129c5d10656094a1e5c93f0c82499213bc68104ed081e2e8843907961c2445486350c7e155c10344298bb636b210ec64706e2159c95e82831b3e0c8437b86ab059e24fc50e821d1f5a470a213c6890f8d)) (q (ReplayFast.packedGroup 6 0x14141f3848d0012011449e40499e160df41bd804909be1ae2024c161108607cc0f585ab0a8a0bec34383970c1616bc02485d70bb2185c05d8e37027e02fc1f38e6f1cf63a0464e8e75126e11f422684b8809316ac317813f017e0122110c13f017e0882022c5af04d6098c28280450f390cee2eb90208673024c04a80cd019e41e2108c38d04f61bdc108836684ff09fc01640eb812a03aa199c1a914e50cc6665866085f3071c1e242e188560ffa168c6cb06c9034e2f080d285730ae4573829916210ae68d78fe50eba0b445ac41bb857206ec198903704910b3e13084a0858709a400f42c180060772157c26923c503f6340853301f90aae2fb80dd0cee0b04317429989521dc2102ceaf0b1a3b620fac1930642410c08085d10dee1e942e24131826206b422541ef80060d6a0e0cde9000104e617083950271037e8d880de826307042434021804204c2072c0e5222104ce2ba813283bb08fc5a441d98bfa49520d1d22b034506ae31c85b282f715b428e406d806a01b40ec416d822a4a6a07dcb3d01f605b40208b390712005a087c10f06f105b607d8bb7002d04a6417828081f72cfc00b8b3d025619543d0877d01f62c3c8b5835d167103ee59e86550f421df407d8b3b002e176443f816d240e02cc59c82f105560014109812882db2bd459e80fb167621fc32a87ab0e6205b47cb8b3882db01a4326814587223a84786806e82530e44326857d079217bc750806f08620e4c21a82e481f703ec581801702522ce40a28b0f002e21fc1b88b2c828b129c1e8919512561e0c3be85e10ea21e4c30a85d305060b4c2e392d1085a025c2284129828a2c3c0948b3c828b005c43f8139a40e0ce207dc0fb0b5a2ce2094c017088a0d7207dc017167a19547d887a104261df41878b0f22d604aa00bcb3d167e005c0948b3900d2193453e8139167603ec32a803d1f622bd417c83c9042623043608b2d003e197424f8fd882732cfc00b81291672493c0344129802e286459f8a7d165a04a458780011dde026c1348cb0825304a424141238caa1e843d386fd0d3e03d67d581231ea1005e09c8b3b01ea2cfc1f0801723c604a61e486a1025503d609c8b3b167200f407a800502522c3a09cca7d0caa1eac3988139167212ec3618af48273159c3238b3f165a010c0008b3f10fe2cb42c181970d7604e4106892d0289027e04b809e82af17ec234401d9d4a007207dc4bb167903d659f88171659037e115805080cf000c19d4047808e14b4340806680bf191c2d840478fca14b4340805f008e07a40d589590a3218ec20080fb0805011e02f80030a5a396c02386811e2a03d431d851512b2037c09f8565107a05e4379838d0cf60b0c76a862b04e5037e02f800301bd03d602f800306e6037e0bd813e80bf14b43408e6300bd01fe4d28a83024a2b02024cccb0091017e1ed852d00be01fa05fc99b00d2265202fc1dd03ea14b434081c502da037c0f781e9107a03e407a80ef1d1a055c1b68205053218ec4ac835f0a5a0a6431d8515080e017c3ea800306b6151415780bf059d0abe255899b010e39ec7368e6f1cae39fc73b8e8108fa0aba102c7d500060d6c1b6852d0a8a02fc2848421083a017c10285bf059e12ac4cd80871cf639b47378e571cfe39dc23d82af855e06f419942cf80d2007c81289951ba62bda102c35b088e0814034902516f508164cd8ccc82db07140ee87d50fca14b41028775059e05b2102c1c503ba0e3414c863b12b21f543f2868101ba2544102843683eb1f543f2868101ee0b0c0e285eb058212d414c863b0d76254410281f4896b07143ea87e50a5a05b633784970f7e05b40fa42c381ee14b4340862d0cf618ec1618515092e12d20eec52d0d02077428c85150c7619e41af906e83bb14b434081dd053219ec31d895906be200a243c1ad11d910de0cb844a83bb125c24381dd096a1a042968437107912d63f2852d0f961dd4483895883bb07bc0ee8164890f16fc20082cf0f1510de2d68508854f04bc243425b888a00720c8c4c11366064412d84b68323269c4dc86590f561cc41cf89bb096e10dc4d389b9097a26cc15389ad0cb21e843ae84b505ae478c4cf8417032112de25b89b3098312f44dc44b7937226ac4d686530f421d7485684b683230f240c844bd897626bc4dd84bd136e10dc4d5913f0b5e26a225ec9a70982267c25e82d7135600f46fe86c0898326ec0e68005135612f64dc803d07aa26b225dc1c3008112de2d689a8896b0b5c119899e854f19643d3869f054e178419b89ae854f481c4cf8f51134e096e1a189ba824315a42c440a582420a9c34280770cfe175c21c80a511521362052c2a70d0a19fc90f85d70872096c97388a9050e1884052878c840f081c03b42a7854e096a181c6610c6e0d8a12dc5d708720c0c77e8f3d0b8e096c0cd85f30f1a216c01c42a78872175c33080930bae18d431b8631114a145415384b508dd0a9e31a8515114a18c431b8093054e12d6267885b09a23e3a153c63523f604842eb80ef0e810486090916925160a9c1b841218cfe1a1409044b383ca01da084c1f303be042430280dc895b1f7c25b44ab9336222224dc5131f5912663ad854e8917481c1ae44798466014213bc9e5000108fe599820b969611e4245800104662a0424584790b9e082c296856716422c4c00082771d1a) (ReplayFast.packedGroup 6 0x146753801e802f0214028808d002e23bc1b8890b002f014404686e10112021c045801701e6000c43d90d30506204c059918904da38aa00bc0890dc2005c1cb808711ea000c43590d307e22022079c08506e1023604680f3041604b40448087002e1bf404589190426000c38886e10472087443588f521a60c740b68808843b08a411c80890dc2021404385ab1286222c21c84eb21a647ec40f420b811a1bf400b8087011620ec48c82fa811b1bf4043808b011a087404686fd002e069c043808b025a1ef448c800310d621ec052820a825b20cc1ad8089108a1b8404390d3040e1ff2079c6e1034e02240438001000609dc37e8017010e022c48c837705f5023637e8017010e022c42688fb123224ec052896880a31d2c37e81a7002e0234043808b088a0144079812d0002213448c829512d2114c169849f057625c2096c7110dfa084c0968003062e20aa079c4450456084c079422b802e0e5c0d38001003e0fc449d40f3888a1c440018317010a220c115887a80a31d2c0d3835d01e6014404f421d90761ef412840f38e960d740d382511252203c0e6883a80a324a4023890a802f069c32a821d0f42005c028829705a2000c370830301e50d76046808721790c0e25d81a681e7022404388831226434c40c86d101e50b460d3893b1086010214bc1a7097625a2028c0030f421c4437085ab034e0224043888b062e084c0008427123a434c4a18077103d005e10e81a705a2010400b80510d060a243bf837f05060c0a028c1a7008225c40018897002e1e843888ea700a104b6043808b052d005e0d38041002e04b44264277905620ec86987fd040e2112096c8450f421d2c096883321862124023885c825b191c821868310b9005e0968003002d04b60d380410f421bf4043808b052e084c09682770dfa022c04382970426069c020874b003e000447d90c303d6254a13bc7a10dfa022c04382970426069c02086e1011209dc103881921a6244a13bc4390ba21e9c34f8089011a159c2c4833707ca1784307849f08de467c681412d834e24ec2e785670b1212244854017834e01043d086fd010e022c44189270ace182c3d3869f034e00042d2827710ce21ec19b85e10c1e12bc00b8689008e04b2168c1c3043b0b4410e882d034e0224043808b06b9087610e81cd1199087616881a70112021c045821d105a0d7637888bf1d9a1b8c37f8297042600047fa88b3024a434c3ee8805096622ea10ec08506ba22fc339821d01be22ea1aec1a700d20fc445d435b800620aa128c00310e1069e0d388c906ba260c1ad8823010e022c1b7885712321c0c373825086df25241ae8983010a0234043836f0dca1d3c4c58371008e240c85d895c86df0d6c41182518112021c128435d92920d6c41190b7014a0d744b685d512061b943a7870106b6208c04680870116037c2b38857052e37b4774435d86b6208c85b80a512061b943a7808d010e11541e885af11cd094649090d304a10d6e4a4835b1156205c4c54347868e04da1adc949034e0cbc0428089011a022c0cb8d0319fa33fc21f82850daa07ba17dc5ab12390ba649f828306260d9c1c782a685a3000c431417b82f6499208bc5d30506045a0d3c949034e262a079c197010a0224046808701161a1c38f8ed70c6e33ec6808ca3092a0b442df80f101e6154a128c0031121069e341800306fe143c0d38823032e47ec35d83670b7e19da0d3c8910112021c0d38920844f0a0c2e9801b07961e942e3409f800a027c095803f175e00f204fc03f00124aac002804904a2089c1748213201e027a174c8531551089e0248251007e00145d582e90b16089a174c0050cae1e9c34f8aa917ca17b45f384af0706183a128d13f001200fe020803f000a01241288a9125422a4a128c00500d2010412883f116f10946034804125420fc45c1414f80062bc208ec049158d027e0018b0a807f01a40208049007e00f47d8911f07aa084c09586550f3e1ea438d8777013e2a2441b883b156a053c812924509ce153c1cf836f0a42094204fc3f104c6305201fc003013e001432c87ab0e621ea43bb87a10eba1c44204804905d22ab44198aa914ee458447e8499062e13bc4d0803f023a08641e6808111be117c64442e9800a01a402083f1161a09ae0348de904c70a0c2e983f3250e047c1ba82d301e202b418984a3054e0db4902409f800a01a4020804915660fc45fa40498006203c04f804914462c9432987a10eba2cdc8b38077162d027e407809e8443183c8b1854682df17442358473015e03aa04fc6590f421e9c34f86fd0976000c01e83c902de2bcc1108b0d000a19349278f7303ba09d416288c11232127c04f4221800605fe7388b1882df000c0bf84bb040e05bc5778e7115e105be0b7865900061eac39887a90eee1b0c11f84db2122147c29b85350a8e127c17482ba82ff19643d3869f0006012450b803d1f620f2410980bb003d05be001880f01f501260d08069101e3ec4109801f007a0f240248003223e19543d3869f0176493c0e181dd0d862bca05dc0a507360772024c003034200f41e4801f164a0f4c00485a9166e02940bf404582c201242d7850b0b5e058402485ab108608842d788f9017616ac17d8687072e0684821804507ce25f205dcf0b06fa0dec17d8687072e03e40fb81a11cf213142d5816f10b6)))) (q (q (q (ReplayFast.packedGroup 6 0x11607486830006020c0848025008a16c4204814b02ca0dfc78287c30d760c020b2c0e90212020c0018025008a046c2d8414b808e00fa084c083021216bc07481ed03b607c40a581650bc21804301812f0bce02544c2890512de257c1f4844683571a0c0d5416581060424204868306fe0eb433d8ff305ce04b401f414b8b5e07c434184e306fe052a084c1f10d0616c42f785cd1dee0dfc0a58798810703a42d581c30b5a032404181f1069213740e988030fc23de410784071a5616347b440838b5a16ac074808303e60a3a041c0e90b5a070c2d5868301060a3c02381df02ca200c08487e1041e161c1db827307461672084c56702123b02147c50b09ba074c7ba40838ace020c0af424d8cf61e542e540e9851e03a20afc5cf075104262e78f8a81d304240eb80e9049a057c01f83c704a310247dd40e9849a057c07441ab8cee19ec87a843d035509360f5810982be042408dc409007d043e1dd829a8213042408d864b02be043a084d2ad0212046e2d8824d04d2007c08d83c6849b0f742d8416d8d06174c8a38ef3025e0e1433b415f86fe45940af8041051e011c3418003049a0a5c33b867b04a21aec28f8535003e0a54109900f02da03ec58e8b29057212da14bc37f22ca057c14780470006180414a829706fe459430082ad0e5204bc0f38ec10a1e433416142ad8a6e066c74142959e0a0a5214bc0410ca61e84388851f09ce03ec4f6913102550a561ac87291d810a3e1ab85db0b0a0002146c1c523b109de13b814f039a2e3a0a7c28d170e2a4c5c6880f029d0a368838b8d051e000c57885e1051a2e1c6f48001066e2e0a147cb8d051a2e1c2d68b6d1e262e02146cb8f00062bc413b8b8d101e07345494277971a046608c8277170d046614a8b6d0caa1e843be8005023215e213bc479029e2e3c14b8005170e09dc5c58567051a12c42f091f717050a3614b8005170e09dc14a8b6d17160a3c5c4900f0426478c54986550f4e1a7c14882ad095e0a3409542ad8ace17442cd860f0bc21f8440190df08b2083c711858d1c950a5e14a8b6d0caa1e843be8b77232a2e1c00180011bd22bc2147c5a5051d0a562d6828f971e2e345c3809f051b011c5c142778b562e1c5c18b8d0caa1e843be85af16da46540528b7682b30564000425584aa3bd41a2426b8a06258a00bc01724b5098e00b872284b7005c3bc42518762410a111c2d720d23d2412242199746226c5c7421587a20ab201fc20b007e034c0708c468423026c6ec40d381c2034a08fc0310e15034e08f8211008230fc1a180d2842325140af4143981a457c52f411d823a30ea08fc9110286047c00485af04ee30fa08fc11f028700242d6814281a70004109800301a5050e00185af026f2ccc566880f187d047e08f8003039a04dc5998c3f1732447c135411f8002084c001813701a7403c599403f922200fa058c681239100fe105821501a6047c0bf8009007e050c6f480030d0202c40f28b6f0ba64a1c1f9800f1de603c431980fd044502c6340801f00d202c442a8f771cc6084446788e082872e54807911f04260c3c131801e807f05fc01f8c3b02862fbc17f8f6c828737a4187403f8012073401f411f8c160dfc7f980b2821f0dfc341814281a7085410580d31296182c059c37f01660a7c08740d384162f1c10a817f1736086410985ad18820a0c1f982d304a21e143be87310f26047c308864101a509461878bf322d6304a10cc3170b5a45646204215841608545e385ad043109163778faa84332b3c0bf8ef118810856105821502fe0864004821f901e16b47b28b9484332a8410c85ad159108661058215152a371410c800504a22aaa10cc6550f4e1e04326830b0716086434087490bc2087c8178ec8843f091412a8591159508661c5830b0c9a2a8432a87a90eee1e9c34f817f201e086410f8213158e16a4565803d079204cc12d8365032641b4942860f1556127c0b7425b802e2b1c32a87a90eee1e9c3c087a10e2221040bf8a0704b645dc8af906d07b20ebc2c742519ce22ada10ac20b02fe00242d6820b037709446208ac9201e195410a87a1041606ec4f38955181906ee1ac8d6106fe3b040b9825f1aa2338c0dd8d2a84a30ff4020822b9de22b3a0bfc003166a2c040bf85ad09762cba0bfc003166a2c04579822b05ae29ec2d68b2f039a05fa115c003166a19543d0875d160212c42d68b2f045629ec1288b0d04ef073400242518006459c58c422b8caa1eac39885e100062bcc02483990d020db43a4817f800a05fc586421da38e1e82105cc4b00062cdc32c87ab0e6208745ce820b188616ac60a8c4922be299424586c315a1087610e81e300062cdc532915f18290876625800313d62cdc8b08c14841730540018c4b166e082c407900f15a2084c01e911f07aa124c5fa420b982a299459b81271fea312a0d3c1a7051e0a4469d41a79a160a346864191936a0c8c830416d8006403c0ee412d8a6a1a32079cc5d008e3132012c025138a27ec079833f13e503ce01289c5000606442bb89fb0d0603cc1bf84bf07de266c8ad40f393f600944e28577000606443fb80b307de460a059c37f0579009601289e8811b0d2c649402593f6011c1cb850703f227ec1cb88170049022e58a8a2101362a0a00bc1a7002e221a044c30f01b5021e08381b2810b174421a831f0b85) (ReplayFast.packedGroup 6 0x2adc8568db515561f1c56440b385ee2bca058c0b100a2493434080470bde42442e680fd0cea059c29981e9064d02c6058924f016502c60288681016603a4058838b0cee178432a87a70d3e011c06a8277156e3d4460840d581aa16b405986810162000c731851f0b4a19543cf8767008e052c0a6915f007e29647f78a60829b195400180e90d02011c02881dd11822bca0a5ca7b22be28345028fef13fd0356001804701aa050c59740d5816202cc32a8681008e03542f0838b0e91035607480030f4e1a7c8cd803f026e0f4c30890e104ed02ce06a80b281fb174434085ef099e0cec07e82fd0555035606a80030ace16ac2e88047029608fc32987a102ca30420a5c0b10d02011c0748051000619543d08711029605344608a7b22be281a0a6c21715e5052e02380b10d0203a4091c0510232230455b40d5803e084c00180e90162011c0e580d5024601a40018b2e81ab072c00f80b10296215402380d48297084c02380e90006048e2d5812303b9035600183ed033e3dda011c023002246c412140b1839a02c2069c4ef04ed02c605880b380d2000c0238b2f00d2011c0a140518106034c0748051008e035400180b3029a16ac000814b03b9048e0918af2829b034c028804701aa000c059814d03ba19543d08b0d02fe46d4597414d8b9a0e7402840b381aa0144059804700062cd2059c05101aa011c32680030166001459740b3800603a40288681016603542d581dd008e06bc8e4814b95e6084c091c12314f5035631880510d02410c02886810c62003c06a80d301660144023900f0ca61e843ae814b17de42b401f414b843639c455540d58382034e02880d30b9e0e72069c0510d0218e406985ef0b9a170c06a84cf086a44542d783090771035606985af0c96034c2e686390bde170c20380d50192002422183e707ea35ba069c0d31f7503560288047185d02ce02880471826035405985ab000619340748119029a0004109814a829b014444780b2829719543d087a70dfa1a7c070d00f14f203d40ee40d580a202c4059c051008e304c0288047181a194c3d080b300a21a04318800301a6003c004845b1e06085401e40d380a2011c08d40b380a2011c32680051819014632680b3013e014406a80d302963032069c0b300a2194c3d087110c9a034c04f80d5062e084c00f86bb1819035605980d3038202cc2d580510256052c60886530f521ddc2a784af007d034e05980e900a2194c32681190256027c31c8003163a16ac0ee80d31616052c58c40d38f4e1a7c2548235058a0f249348a7880a31934059809f0006035406986530f521ddc0a6805101f6491458840518166053406986530f421c4430580d500a21aec070414d816603a406986530f4203540a6891b0002084c00186530f4e1a7c3d086fd0c722bbc35080f5079249a453b40d38c9a02cc04f80d301d2000c11f80fb0b562bdc32987a90f561ddc398802a81a702cc326809f01aa194c3d087110eba053406986bb00a1034e5f790ad01a5053605986530f4218e42e7816481ab1934059809f01aa174431c8003029a16ac0ee888702cb1c443ae84ef1bda0c5a0a6c14b0c62453c61f40d58296182c06a80e184a200fa06ac0b30ca61e843ae90e70ba2052c31c85890c9618e401f84090a061c3c061c15f04d224f2059c14d029603540958bf901664a8462640b381aa02cc62a8bf9186604ac32580c90b5a104c5e640b381aa02cc2d58c4c816703545fc812b0166030c8b387610ede47842928ad681ab03542d580e101aa192c06486390bde17342e184070b5e140c1f38009088605a206ac0b3029a05940b580830d7605b45fd8ab101aa291a0b6d2a11b4a29b20b5c0b31842020c7788ac0810718e431e808282cb16b428184dd03a63612070c14d18122fb407083cf02ca0022070cbed0c7205ac61b85ab0bde173461a85c3085a253c070416b89de2fb431d87610eba1d3c3b9878710d21ce20b2cbed07aa16b461a414d982630bc0a68c410c9603242d685030e1e247c01f414d80e600fa059c003164602cc5a192a1162a2cd40a5c6390c7647dc33690cc8167000c32585ad16560324281870f123e2c1a041d0c50cde431a022c0450c961a0c2fd86c8808b03a4341804524860e8404180b303ae04bc33b814b0d7630ba0a5c045069a03a41ac8025016607ac1d086830106490c0eb812f0cf6147c0b2814b029a2dac5b38b5b248a1dcc3ae91af16c10536022834d01d20d6401280b303d60e8434180832486075c097867b0a3e05940a5814d1fca2fa20a6c04501660e8434180832486075c09786770d7601140748359004a05341a680c9016607ac1d086830106490c0eb812f0cee19ec28f8165029618e48228fc1035622047e183d70b9e174c126820f02d649cc62384a91de231320b5c2051dc5052e074800316562bac0a58b1482cb17341d281aa8297000c07d829903b902ce041804506b20d3482280e9004a0e9c1d092430d06000c059804703be04bc33b867b0c6214c42ac853d09c205b43a685cf03762cac0ee8aeb0116053470b8e130c1a3822084c22b188102ce041804506b23c140fb4083808a0d641a6904501d200941d3800303e603e415d80831656077407d8aeb162a12a40a685071dc1020e02283a701f20aec07781e706b2490c05980e90006009477c816b0955)) (q (ReplayFast.packedGroup 6 0x280411083c91bca00fa006c0230caa1eac39881cd249e03a4009800d0006010c01d8a33031a29aa021c05903b900ee8af827700aa307a011c013001a02c4001803b002601a4021800301d2003432987a10e22008c18782310506084c19086f706da0c5c8128af680470034074801300d2000c32987ab0e621e9c34f87a10eba010c02592b30046017c02b8a4f141613bc10f83c90735017e0348059848e2bda02bd15f023201563618aba80470034011404b8162014484891b90b5e01bc28182368087000c006801300a2007c021867f0bde173433a80ed09fd010e03481cb03ba0b7c588403b80d203ec095915f14cd00be01d803e8047008c2d8400d805e010c32a87a10eba012c00684ef07920aba025c0430caa1e843ae84ef079209748f140438ace173c015802f2362191c00980510086084c00f8589061a0f7c322838b026600b408682cf0755010e0748277005e19543d3869f0f421bf42d58003039a0382017c02f050e004c02885670ad6498c114801e805f16b405880e9004619543d0875d008641bc20388030b9e159c323801300a2140c0158009005e0f2436983130332191424d80d306d613bc33484490255010e2d6800901d201440588013004616ac14185ad0a06194c021811902561e9c34f85670b9e00ac38791b10c8e00bc2c3801f07be1aac3e480fc80871c3c0048489005f159c06191e2805708e40ac40238b4a16a400480230caa1e8401791910162012432a87ab0e621ea43bb80e9025609dc01d802b039a2afa01dc0b10caa1ea43bb87a70d3e1e841c580d4805f19543d587310f521ddc05885a90012004c0748003008600bc07d803b15ed010e07480b10026000c0958277007700ac2a784af256500be01180130bf646a42d4800911fa049c01781cd141500be00980e9146602c453386550f561cc43d3869f0f421d7402880031f5e42b495981451485008e011801300d2403c109801f045a050a011c00301d2004c03480b101f62bdc812806309cd004e0098043004600fa014c92d0485008e00985d1007602cc0588051081240fc011802f0b4a00a2017c409002600ec05980b1005e055c03d815703b215b42e8903f006e409c0b884e5071e1dec239403786224b82017c40900460144059803b00261744058903f005317447c685b10c8e16243e3832d07be09bc33487e1057e118404340238026174401d80b10166029c001820d125a090c0118029087a0f7c6f5816e8047004c01d820d016202cc0538003125a090c3e385670c8e174481f80e900a21b6c437838f0cd2041c09e81e11f49004e009802f0b0e00bc2b380b10166173c01185ad087a057c2d28009080a09aa011c0510006029c0098023007600bc3238567047221bc08380b8805f00ec009820d014e000c3e7818112ca03aa009c03b010a02c404f80a70006000432987a10eba004c05c81151fea13c458e401381620214059803b03420044009802f21ae1a640258d5519fe358464486230a0e05cc6ae8ce3056e00da025c0e903de09b41308183209a05840f081d5029234d46828d4f192e33c406e82b101ce06d423a8262807700ec02580550472000202ac04b032e03aa025c03b010a02c405980a701d2014402b832d00be0f8c004806500960a141c6805880970f8c02a804b1f7a16c40ec82d51bd607bc286825708fd017e02b832d015e17440c7810f00be180c2fd80a8821f17441af838d05b202a60d185b080bf17442388435031e065c29d867c80b33d1c8824057815e17440c7809100ae016423890270de604bc142838d1e8e04f201dc18f0326065c0488085016603a4028810100760afc2fd812f0152043c08d805e807700ec04881930202065c05980b100a203ac32385ad10de1374004811d02be09a40918361083641ba091c0b3016201441df826a823b191c1dd8361039d00ee0cb808501d2047401d80eb810a02c404f803f181a230c5f7403b81d202c4042809f0166047404881930202063c02882bf0bf604bc054810f01d608040d2825f015211141308d45195e00ec68840eb81521744075846f099a16c2087c5d1032602440fa828706c2043c016411d8122064c08086470b9e00042c481f507be0a1c1af86da814f0a0c2e980a705524b441778231023a0f2c04a82e8823b0a0c2e980a7055208c496882ef01220472053c08f014e02b4174811d8326063c15340fd982200fc7d78ab68167014433f85ef0cea42448dc80b3025a16d415d40b381d2021405980e90162027c2d580510cfe17bc33a851f1d420db432a87a90eee04742a3849f05760b4c2518b9481670fc41a34085a49e0e2c0e68817010a02c432a87a90eee1e9c34f80510006047409b80b3007d02167b98285010a000412e8269001902162e785670c8e3dcc1438f7703260c2c8de8f2f00a20c941fd8085204e037206ac051232204ac059c4af044102c6023803f08121a0405991c901620a7c2d840b3808e03a4028803f01fa19543d080d5016649f409191911591048e07480470caa1a0440788c1172902ce3408047000602ca06ac0e9008e035407e86550d02048a07ec0b10006011c93e813681ab0e2c1858f770d02398c28f80470caa1e843ae80d501fa02c4001803f026e304485687c717e103f602886810caa1e7c3b3804701d2230401f8b911fde09545cb40d5807e) (ReplayFast.packedGroup 6 0x240018043002e289c573915f16bd010e32b87a10eba003461190ad17fa081c6214041801a0cd201ec03d00d6010402180e906523fd2021c043008203a40f580771885010e02080e900122ff44618c22807f002c901403d80d601040748b44806b46c41b880de8047008c01e8035014e312a01ec003166a042401e8673006900f601e820b008a2b3c2d58c4717360b5c105803d17e600fc253840924fa30f426e92af04da352a01ecc13007e102401a803d240e093c620403d807e304c01e8073188100f601e8567041600fc0018c3d0086311c01d868317362b3c16b85d1095e304c59a861502ca1e4a021c00b229e082a01ec20b0d0200ee0059042806b008c53180351b4a304a01ac00300462cd2019c265199100c62f08612804f01443e14023801a082a00bc003065e01a400b8a3315ee457c08c401f8aea009c1438311006e498c71a4017801a0cbc0348017003e084c001900f1689005e0018887065e01a45a280170e220c5c10980da802f082c197806915b602942e88c5b05ae195436084b10f42127c2f086fd041610e42e3820908dd004e0018b44801731bc1388035002e004c011800b0076196c32f90f90c5d008e02180138012008c28f864700620f9c1a080130822103449c8d790aa23f5c11740138012191c1f38012806300240118031068200cc208840d08ee35e2019c00900270d040118477002500c60188d7d0a06155401140318012008c20780310aaa002420785030063008c00586351b06123c267845902ee002c30e84d30046123c31886370cb6189c33b40238016191c318865b0c6a008c0188035001200f4019804b06820f9c22c8465088a133c28a8d7d1b0232ec24283b30c3a19d46218c4b009212043aa404b804600d4021c13b001500ce0118033006a421201ec0350066008c8428d86806b16bc0054033804600f401880230016191c0048d5f0a06133c26383e71aa610346ab85a7214500c664a8c99006231ec0de802300164a640b080430812106420f8c8d191613e424283f90e7a1b3490a817d18ed00c6011800b00624a6464a4031990e05d464a4023801600ec32d865f0c5e16bc00490f90062008c6dc908c8063002c2d78017992a36e464340139ada35c42078c8a8017002c637818318e9002e6378c6500aa01ec03280570c92002c698801719aa04fc00981a10362347c0a88cb6802f01ec02b8065001634c4637803b18ca352402a86470c9200cc03a86a504d2401c68f806d065e07bc05f83a103ae359c2f4815d19d5004e01d8d490c8e192409f8191034206c4144806f196d002e02a80090b5201ec01a860d18de00ec02b8c651a92017402a806504d200c403a86a5200e002c69c8d27056201b419781ef074235ac00b85e91b1a33cc0e3815c801700ec6a480750d4e1acc35286d90c92004c684804b0016330c81181a1027d012e68487d1009606848118ca701de06b467c80ff00b20b2417c8d3703720622025c6491336099c4cb40138076352403a86ad0e1a1a9402e86470c920ac4025801300a63294660805f01de023c80386d9034206b467b80ff00c6342c16485bf05f2347469281b92271018e7fd9081065e344c1d081ee80a70ac4803803b1a920174036832f03de3e241cb83a105b60a24145805303ce075c0318d3f002e17a46a181d119bd018e164875301ba11d412d8c71002e06dc65f81ad1a0d014e323865f0c9202fc64e8cc701de1d342df82a280270ac403a86ad0e1a1a9c359805300da004c197839703dd014e32386491982014c0d0805f932a3ec44cd4053812e0274072805300bd012e03a86a70d661a94803803b0c9204fc0d0804b02a202740d380e500a716fc68e404b8c9204fc0d88ca5040601b419781ef0742192409f90050362327c1248cb280171924653800b198500d60298c6500aa01ec032807900c600c43858c68806319240198031006a33040258ca480c7018c32481dd0c8e00344078c5a80f309a4029406f8062442c67740638c8e31643248ef103b9014e32481dd0076015c6328d4900aa01ec032864704e6084c69582b100a6058403c86ad0e1a0b748078ef118b1014e32481dd0cb6197c029833113ee003403140538c8e19240298141027e0fb40d88289023e32ba031c9f9024a30aa02acc6500ae31cc204807b00ca191c208840f00aa34b469783e70f663c6c80d8445194e342469c82b50c1a237202ac40f082201541348d531e36355a02ac07b05621044204806500ae00ec32382730b6201bc0318d151a460ed43d9901b082a01547018ca51a4e349466d8cc108fa06f439b406f8b16103c208803b1a92102412590070d4a1e3c0b0806f0a1235d2037c16100de14246be406f8c8e0f9c32f806e80f700ec636406f8f6609e2032c26118dd018e68c8d1e80bf00ec0d38cab194a0a2c654405989ee34a202bcc75084a010c63a405582ea1422025c1790015010e2af8502807b10946af403b84da31ba017c0f703f5008e6ad840f1aad004e071829105b500360588003004619540e687a10f4e1a7c0068049002629e47919191007a29dc01f83c90175004e01d80b1001a012401186550f4e1a7c92781cd0026457c55f803d1f6200bc1e482130736007a01dc0b1001a012401186550f521ddc3d3869f0f421df492781cd0716004c0288a031412283c738857900e6))) (q (q (ReplayFast.packedGroup 6 0x4c03d81dd05ae04d4072808b095200be0178d4b0d1e32b209ac091025904ce36181dc8047145c011412d8a32008a094c51b004503c60cd802281af10ec01140d18a56008a063c5370045026629a802281070674011407d832e008a034c4e90045019691684ac80c70e8c1464047a36204e201ac0fd002601ec0ee8023008e0dc401a405989520392017c07b01ae00ba01ac5d3050601641f9928706ea03c401a806301a204bc1c6833d01b9018e1c78068806b016494385d306ea02641f982d300060a0c01a92d900fa015400980871ba2027a01ac12905a600d401d82830ba6190486284f3087e171c2f086110f263c8c043405980c6182c2e9833901320162031c0350006020c032842324ca018c22083bc80cb0a0c32085731e6a04b202cc1330ba6182c19c8283218e49942208059054a1ec405180c70d56166403241338ba6182c19c82830c8215cc096c369033a089202cc5d306720a0c96c807d00b1043607d810d12124042071c0e501c6024c18c807b0e22449c07041298252037c6d280e88257000c00941298006039203fc0b900fe324a092c43f004501d614185d91d7a01d4292800306da049410980130e26027a092c5d90d0e017a000c0011eb500ee000803a81170004045402580020092091c001066501fe000807e80cf00040334121800210ba08fc001060d032600080c8823b00040c5411b8002117208cc00103f90456000823c822700048e7410f8002365a086c00120b5042600081d2820f00041f541038002266a07fc00113f903f6000889281eb000441240f38002248a077c001165503b60008b9e81d700045d340e980022fa2073c001156103960008b1481c700045be40e18002300206fc001148d036e0008a6881ab000453940d380022842061c00115f102fe0008aea8177000459140b980022b02059c00115bd02c60008ad6815f000454b40a980022b82052c00110b1027e0008ba8812700046014087800230b203bc001146901560008a7480830004541403d80022882015c0011851004e0008b4c801b176c1ef81208013065401140058882008a000c0090002001402a82130012174c1ba8092800b00ac0048005000308cc0008417004500160028040801300f432a87a10e22004c7538009035e003456186550f561cc400481c3029e1b0c2d58c2a807b002401e821300ab403c009403d8b5a00f2004c005001201060068c22801300240158013000a0794020400991fa004c092800d00aa002401581e300ee003400281d509ce147c62190d50c8622c203bc005001a313a004c6550f561cc400680050056002403b820b0d422b6c62d901d0d86086203bc00d005601dc1054055800a27d2004c5af0caa1e843ae800d0012015400290ad17f90156025802b91fa003400180050651004e00680050026000c01585ab03b900ae001800d00562c9451180050026021c0e186530f421d2c02a8a851c9e008c1e485ad1d6a002422b8b16810f0034002801300062bec32a80a90f422a143ae92d70792113a02ac5ad00a900ae0068003010e08fc04f80a506aa00ac57d40a98ace19543d087a700461bf434f80f51ea2084c2f091f7000100ae2e785670056000c2458a851132195c3d587311f460db4137858300450296001800d164a027c24585cf0ace00ac011865300ee087494d409f801a000c0028b44810f003400285ab002501f617982e30d9601a60cd836680bb017496c92650786018e932828300c900760318086800b00740348005013e01d400685d30672024a00ec4bb0caa1eac398801d061600141758fb0803b003400e807d1ce22dfa00ec00d00fa2fac00e800520fe024e04c8022803b01f400e40918872008a040c08106a205540c28501190603643f381c9022501f603e809101263bf4011408f8642089203ec00506e2008a024c5150045001625d8005013e0124052802303f2205c7338de715310016054800d0032001401181971cce4afc1c385e2800b02a40068019014a15dc0028023032e023c2c192bf0a5e42d432186ab23f601f486b903d11c624c421540a980860294001899d11fa02a2052c0a5000602a600682cc814b029409a80a500d21954011835123360f4c00483531ac102960f2800d013e012432a87ab0e62008c4288a98811f065c95f875f050a178a01dcc5d0076023c536403b9842000c5a181270086313401d8bfb196a1d140d4844d078102763a282108077008c052896f06e200ea039c0730089023e0478c5c807700ec0478a6c807730840018b43024e316456c803b17420fdc50d86c28133065c14183f106ce079c2a086ca80771a0c01d408f814e2b640078ba10046011c03b80f317f601ec14e8c58801f1a0c01d80448017002c007408780160262042c00b103901ee00584fc80f3002c0df40758016118a039c00b069d01be0058f9080db002c30c406b80164142032c00b08cd018e00590fc80bf002c330405d8016191202cc00b0d16198202bc5d320fe0a0414181290a9a0b2a02ac2330079014e081870e807b0014000803d0097081c011403d800a000401e8567001a008c2d28252807b16ac0024017801614e2002c003002e012c002803d001a01a432c87a100aa2c944078053158501563888f2313b244c458b404b8096005a029c3f10045012e0a3809e8087011c0114017807a) (ReplayFast.packedGroup 6 0xec10d8764800f00140098007039a174c04f80010122089c02f4005801a0014010801d062a005c00a83ed0c56003400c80a905ae00cc6664015803e003400a801d002e173c02a80a9196a0b5c1e4802d0012024a010c00d002a005c00e83150042005c00e800d062a00ec00c8134803f003400e801f004600ec10d80a88047005c00e8015001a084c18a8021a3c60f240998c92803f0014006c0010ba2005400b801d0026007c006831723061c5c01d8763008e439c004400d8002174404892b70192010c109830f01a63bc401d800d0b5a140c0ad81211afd007e00e8da5002b007400a801f0426021c000830f0172086c01d856708521694387811b1a8e09b46ac401f802a00746e68316802b007416982d701720fcc23c8014803b01ac0018017006a00e4020851f05ae03f421980fa802b0a4c01d401380f6000c0098023002a01ec0438cb500a9005600a807b010d00562d581530075002604885670b1200a4238800904f9004602185070006005c081813f19b100060228043002e000403d8003002201040ee80c30116005416b802e8023007c02180170002004401080ed01b602c416b809b005a086c01d80bd05ea0072016c05b062d00860008011003e010c00b807b095200840698077005a3bc401d402d85ae00b41098317048a1c5413a869f0062200a016d1e30b5a169420584dd019204846bd4021803e000400884a900420f0405c40218002004400f8017004200ec10d803700590046021807b002100de04d82d7224100b601b803a8043007c04d8043002e000403d80bd004203ac2548137197100860218017000202f400f809b00f6004465884a905ae09b406c84e31a95007e00b80010006039c07280450042038a00ec0bd1959000623c80430ba600240018073006a00ec8c1821307e607fc169812f000209b46664001800203fc03080208037234c002400b810e00642784005800e01d47f9800b050648f4862831300360014062808f0bb20bc41524005a47a17c47f9878d05ca0014968401b850601b482a4007800e4b449438265000e4b44141801b1e7e4a1c18585d30672007407b84a504b21a8a00ec007250e006c185893f0016042c118801e800f006c18582831e7e0a042e98339000e028c4178057094a049431f8048800f002c00d8007061624fc1418f3f0502174c19c8479003e044400e89890c7213ec055882f086a171c24881310102021200fc30b127e0a0c79f8e410ba60ce4080817b1312126c00e4007861624fc1418f3f0ba60ce40828007009a00b4080801f1312193c02e401b8096006c8f9800b0506174c19c805907e60a94027801f06421aac0168083127d0166025800b08f200ec00182a1006a022402a80871d16024a025c01b00c64b4200dc00b00e20a0c1b385d3067200140788283247a006c24b85d300ca3ee404882a4800b0a0c1b1801b014600143554037862a02bc07f8dd504ed00a6048846a804303a409380de803304cc04340118042004405980e100320352010c021002e0352010c0e10166068404d80bd0b5a0424236401983420c54015811f0139005e00885cf0011005602c80fa80230024001800b0042173400b8011002a00dc00c804b00fa3ddc014811500a23ef403480c701321b542f381ef0a0e486a034c65d18d604b2025c00b002e00540258019007601f401490d70026086c08c8d16802f008c01b80030076006403480eb002e0772034c00b006e0084025803b003201a406180e505ae0432034c21b00fa42ac8ad4037809600ec00c803704360c5c02287170ec600ec0499167010d016602c81dc806f012c01d800301764a8407240238b9a0022010c07d0012008479a836506d20b1c2dc812d01a2178a010c07d006e01a4004806f0016190c1828313004604a401480d1012a16e401683670d3207ac0f285e311ca0082035c0030185006600580a9001601ac2e880e70b9e00ec00180410cba029405c805107aa058c03f86d50c02026433a401784360c5c38a807d00121dbc11185d10b9a041c2be400980fa01ac00480950182032c06680cf003204b400b853e8013017c00480a1014e190c1b28369058e178a053c55b0045028606881250259002602f806b01420024092812d0252127405a40a1850a0da41b3864121710026053868b001240ec09640098daa01a401b80a101f202b4355802d016e0022056d0d70d3216bc3e28380814303743ca81c50142008a053c1d70ed101ae03d806b015a01f401b805f00d2035c0488125080e045404a80a721ae1a6427186d50a0e0b8208ac285254d035e03e812d025219ac050406980d2001409440ad80d601ec2d292b701220452053c26f005a19ac004400b814e01f40054021865647c2005c00b007e006401080ad0366079406b8009221e4a1a056c00b007e006405680d70012008c034827e81af002c01f92de80430c1411d802106d209fc13d80690252035c2f141158b520452005c07d05060f2c0058367012a049403a81170d1504de2d684dc825b01f40964135a25a02a2099c013024e015202dd04700b504be16982f105da019a01cc03901fb010c0094039826e04cc07e8013026a02442e8808301e2012431f8069212e170c1648287025e0acc01c802c826700f401a804101ca3d14373872f002601ec099413781f60e5c01a8041030e)) (q (ReplayFast.packedGroup 3 0xc5400080730032006c109831b0e2e1d8c0024007800e0034004821b007616b428185a500a604746bf400980160022006c00f000100260798001010e014400480108017005c18a80011f0203d43b2805502060144004c2410c020a52003c001007e010c054800700021a240438f810436017c2e7803a800f005c02a4005802e0c540054001802600041608005002e004c000810f0e8a019c09182d3012e4b42002c01300020b04002803b062a004c0008113002e043c3b2802a800b005c0008013021e00ac3b280170002004c087808d005500060028007003a0c5400b80ff00ee09dc04f80010ba202bc65a83c90012) (ReplayFast.packedGroup 1 0x140008003000e005c03c80bf01de00140018017007a001c02880bb0002009c7cc83590a3e454c0124007825600160008007000a003c0544005802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29597 : (runProg 6 (evenMask 217) (s29597,get4 s29597 0) p29597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h80 h84 h93 h94 h106 h107 h110 h116 h117 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s29597 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4060,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4926,Z811,Z811⟩,⟨Z1814,(R Z5750 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2865 117),Z6895,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u84 Z187 84),Z4290,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u117 Z1056 117),Z5205,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R u61 Z5975 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3293 126),(R Z7136 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4546 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5355 u45 45),Z1232,Z1232⟩,⟨Z2286,Z6270,Z2286,Z2286⟩,⟨Z3531,(R Z7518 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z590 80),(R Z4722 u124 124),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1586,(R (R Z5608 u106 106) u107 107),Z1586,Z1586⟩,⟨(R u116 Z2589 116),(R Z6658 u44 44),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3780,(R Z7787 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4114 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z4950 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 Z1858 116),(R (R Z5777 u106 106) u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2912,Z6964,Z2912,Z2912⟩⟩,⟨⟨Z270,(R Z4338 u45 45),Z270,Z270⟩,⟨Z1114,(R Z5250 u45 45),Z1114,Z1114⟩,⟨Z2031,(R u61 Z6035 61),Z2031,Z2031⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩,⟨⟨Z453,(R (R Z4583 u106 106) u124 124),Z453,Z453⟩,⟨Z1322,(R Z5379 u106 106),Z1322,Z1322⟩,⟨Z2406,(R u61 Z6383 61),Z2406,Z2406⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z652,Z4773,Z652,Z652⟩,⟨(R u80 Z1638 80),(R Z5641 u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2665,Z6743,Z2665,Z2665⟩,⟨Z3859,(R Z7837 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4221 u45 45),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R Z5002 u106 106),Z910,Z910⟩,⟨(R u117 Z1914 117),(R (R Z5826 u45 45) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),(R Z6994 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4450,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5275 u106 106) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z6114,Z2059,Z2059⟩,⟨Z3388,(R Z7244 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z490 u106 106),(R Z4638 u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1391,Z5405,Z1391,Z1391⟩,⟨(R Z2452 u107 107),(R Z6478 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3653,(R Z7692 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4828 u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5678 u107 107) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2764 117),Z6810,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4262,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5031 u45 45),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1957,(R (R Z5868 u63 63) u124 124),Z1957,Z1957⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7097 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4495,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),(R (R Z5312 u63 63) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2079,(R Z6194 u28 28),Z2079,Z2079⟩,⟨Z3452,(R Z7283 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z546,(R Z4670 u63 63),Z546,Z546⟩,⟨(R u93 Z1490 93),(R (R Z5471 u106 106) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2499 80),(R u61 (R (R Z6555 u28 28) u44 44) 61),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3712,(R Z7743 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u80 Z795 80),(R Z4865 u106 106),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4079,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1818,Z1818⟩,⟨Z2876,Z6906,Z2876,Z2876⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4302,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5212 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R u61 (R Z5991 u28 28) 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),(R Z7154 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4558 u45 45) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5362 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6350,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3546,Z7532,Z3546,Z3546⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4730 u63 63) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u93 Z1591 93),(R Z5612 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2611,(R u61 (R Z6691 u44 44) 61),Z2611,Z2611⟩,⟨Z3789,Z7809,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4963,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u116 Z1864 116),(R (R Z5786 u106 106) u124 124),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2921 116),Z6971,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z288,(R Z4362 u124 124),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5258 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨Z3353,(R Z7211 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z460,(R (R Z4587 u63 63) u106 106),Z460,Z460⟩,⟨Z1338,(R Z5384 u107 107),Z1338,Z1338⟩,⟨(R (R Z2427 u45 45) u63 63),Z6402,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3615,Z7613,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4787,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1651 80),(R (R Z5652 u63 63) u124 124),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6753,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4227,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R Z5011 u63 63),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R (R Z5836 u45 45) u63 63),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7012 u44 44),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4463 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5286 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R u61 Z6127 61),Z2067,Z2067⟩,⟨Z3424,(R Z7256 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z497,(R (R Z4643 u45 45) u124 124),Z497,Z497⟩,⟨(R u84 Z1422 84),(R Z5415 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6514,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3668,Z7713,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z4841 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5686 u45 45) u63 63),Z1712,Z1712⟩,⟨(R (R u117 Z2770 117) u125 125),Z6815,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4270,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5040 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1969,(R u61 Z5903 61),Z1969,Z1969⟩,⟨Z3246,(R Z7103 u44 44),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z341 7),(R Z4510 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1215 84),Z5324,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2126 121),(R u61 Z6203 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,Z7326,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4683,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5500,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R u61 (R Z6587 u44 44) 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3753,(R Z7749 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4881 u45 45) u124 124),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1760 u106 106),(R (R Z5715 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2850 u63 63),(R Z6852 u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4018 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4086 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z4935 u124 124),Z859,Z859⟩,⟨Z1831,(R (R Z5765 u45 45) u106 106),Z1831,Z1831⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6911,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5236,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R u61 Z6007 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,(R Z7167 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5367,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,(R Z6362 u28 28),Z2336,Z2336⟩,⟨Z3564,(R Z7557 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z629,Z4740,Z629,Z629⟩,⟨Z1597,(R (R Z5617 u45 45) u107 107),Z1597,Z1597⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6721 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3824,(R Z7819 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z4983 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5799 u107 107),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z2949 121),Z6977,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R Z4430 u106 106),Z292,Z292⟩,⟨(R u7 Z1135 7),(R Z5266 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R u61 (R Z6063 u28 28) 61),Z2048,Z2048⟩,⟨Z3372,(R Z7223 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z472,(R Z4602 u107 107),Z472,Z472⟩,⟨Z1358,(R Z5392 u45 45),Z1358,Z1358⟩,⟨Z2435,Z6430,Z2435,Z2435⟩,⟨Z3619,Z7624,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z689 80),Z4792,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R Z5661 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u116 Z2713 116) u124 124),Z6759,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4242,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z5016 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1947 u54 54),Z5844,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z3069 u107 107) u124 124),(R Z7027 u44 44),(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R Z5291 u45 45) u63 63),Z1177,Z1177⟩,⟨Z2071,Z6142,Z2071,Z2071⟩,⟨Z3430,Z7266,Z3430,Z3430⟩⟩,⟨⟨Z514,Z4650,Z514,Z514⟩,⟨(R u84 Z1428 84),(R Z5433 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2485,(R u61 (R Z6535 u28 28) 61),Z2485,Z2485⟩,⟨Z3677,(R Z7727 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z749 71),(R Z4851 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5696 u124 124),Z1724,Z1724⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6831,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3976⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4275 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5049 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1975 u110 110),(R u61 Z5919 61),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3256,Z7120,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z363 71),(R Z4516 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R Z5342 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R u61 (R Z6219 u44 44) 61),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3500,(R Z7355 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z578 80),(R Z4691 u63 63),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1559,(R Z5590 u45 45),Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6610,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3758,(R Z7754 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u80 Z803 80),Z4891,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1764 u106 106),(R Z5729 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2854 117),(R Z6859 u44 44),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,Z4945,Z873,Z873⟩,⟨Z1849,(R Z5771 u106 106),Z1849,Z1849⟩,⟨Z2908,Z6926,Z2908,Z2908⟩⟩,⟨⟨Z262,(R Z4312 u63 63),Z262,Z262⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5246 u63 63),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6018,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z7181,Z3326,Z3326⟩⟩,⟨⟨Z446,(R Z4571 u106 106),Z446,Z446⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5374 u45 45) u106 106),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6374,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z637 93),Z4748,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5629 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R Z6727 u44 44),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3830,Z7826,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4214 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z4995,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1905 117),(R (R (R Z5816 u63 63) u107 107) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),Z6987,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R Z4438 u45 45),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5270 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R u61 Z6083 61),Z2054,Z2054⟩,⟨Z3382,Z7237,Z3382,Z3382⟩⟩,⟨⟨Z483,(R Z4622 u45 45),Z483,Z483⟩,⟨Z1368,Z5397,Z1368,Z1368⟩,⟨(R Z2448 u107 107),Z6446,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3642,Z7673,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R Z4797 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5666 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2755 117),Z6798,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3907⟩⟩,⟨⟨⟨Z87,(R Z4248 u124 124),Z87,Z87⟩,⟨(R u84 Z997 84),(R (R Z5021 u45 45) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1951,(R Z5860 u124 124),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7048,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4486,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1202,(R Z5301 u124 124),Z1202,Z1202⟩,⟨Z2075,(R u61 (R Z6155 u44 44) 61),Z2075,Z2075⟩,⟨Z3441,Z7273,Z3441,Z3441⟩⟩,⟨⟨(R Z541 u107 107),Z4662,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1437 84),Z5458,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u80 Z2489 80),(R u61 (R Z6543 u28 28) 61),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3696,(R (R Z7737 u28 28) u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u80 Z788 80),(R Z4858 u63 63),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1734,(R Z5706 u63 63),Z1734,Z1734⟩,⟨(R u126 Z2813 126),(R Z6839 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3990⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4282 u45 45),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z5198 u106 106),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R u7 Z1984 7),(R u61 Z5959 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3260 u125 125),(R Z7131 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4530,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1225 84),(R Z5350 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2207,Z6242,Z2207,Z2207⟩,⟨Z3519,Z7387,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z584 80),(R Z4703 u124 124),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u93 Z1580 93),(R Z5600 u45 45),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6634,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3763,(R Z7762 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u80 Z807 80),(R Z4902 u63 63),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1787,(R Z5736 u124 124),Z1787,Z1787⟩,⟨Z2860,(R Z6874 u44 44),Z2860,Z2860⟩,(R Z4046 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4070,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4927 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R (R Z5752 u63 63) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2866 117),Z6903,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z189,Z4291,Z189,Z189⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5206 u124 124),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u7 Z1993 7),Z5978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3294 126),Z7140,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4547 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R u61 Z6271 61),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨Z3533,(R Z7522 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z591 80),(R Z4723 u124 124),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1588,(R (R Z5609 u45 45) u106 106),Z1588,Z1588⟩,⟨(R u116 Z2598 116),(R Z6674 u44 44),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3782,(R Z7799 u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4115 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z4951 u63 63),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 Z1860 116),(R (R Z5778 u63 63) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2913,Z6966,Z2913,Z2913⟩⟩,⟨⟨Z285,Z4342,Z285,Z285⟩,⟨Z1121,Z5255,Z1121,Z1121⟩,⟨Z2036,Z6038,Z2036,Z2036⟩,⟨Z3339,(R Z7205 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z454,(R (R Z4584 u106 106) u124 124),Z454,Z454⟩,⟨Z1328,(R (R Z5380 u106 106) u124 124),Z1328,Z1328⟩,⟨Z2408,(R Z6386 u44 44),Z2408,Z2408⟩,⟨Z3610,Z7598,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4774 u106 106),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1640 80),(R Z5642 u63 63),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2695 116),(R Z6744 u44 44),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3860,(R Z7843 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4222 u45 45),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z5006,Z915,Z915⟩,⟨Z1919,(R (R Z5827 u45 45) u63 63),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z6995 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4451,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5276 u63 63) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,Z6118,Z2061,Z2061⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z491 u106 106),(R Z4639 u45 45),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1392,(R Z5406 u124 124),Z1392,Z1392⟩,⟨(R Z2453 u107 107),Z6482,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3656,(R (R Z7693 u28 28) u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4832,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5680 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6811,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4263,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5034 u45 45) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1962,(R (R Z5872 u63 63) u124 124),Z1962,Z1962⟩,⟨Z3242,Z7099,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z337 7),Z4502,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5319 u45 45),Z1210,Z1210⟩,⟨Z2080,(R u61 (R Z6195 u28 28) 61),Z2080,Z2080⟩,⟨Z3454,Z7286,Z3454,Z3454⟩⟩,⟨⟨Z548,Z4674,Z548,Z548⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5486 u45 45) u124 124),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u80 Z2500 80),(R Z6558 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3713,(R (R Z7744 u28 28) u44 44),Z3713,Z3713⟩⟩,⟨⟨(R u80 Z796 80),(R (R Z4866 u106 106) u124 124),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1751,(R Z5711 u106 106),Z1751,Z1751⟩,⟨Z2831,(R (R Z6844 u28 28) u44 44),Z2831,Z2831⟩,(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4082 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R (R Z5761 u45 45) u106 106),Z1819,Z1819⟩,⟨Z2878,(R Z6907 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4303,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5214 u45 45),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5998,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3315 u124 124),Z7155,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4559 u45 45) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5363 u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6354,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3547,(R Z7542 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z4731 u63 63) u124 124),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨(R u93 Z1592 93),(R Z5614 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2613,(R u61 (R Z6699 u44 44) 61),Z2613,Z2613⟩,⟨Z3818,(R Z7812 u44 44),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4191,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4979,Z897,Z897⟩,⟨Z1866,(R (R Z5787 u63 63) u106 106),Z1866,Z1866⟩,⟨(R u116 Z2922 116),(R Z6972 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z289,(R Z4363 u124 124),Z289,Z289⟩,⟨(R Z1128 u94 94),(R Z5260 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨Z3355,(R Z7217 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z461,(R (R Z4590 u45 45) u107 107),Z461,Z461⟩,⟨(R Z1339 u94 94),(R (R Z5388 u107 107) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2429,(R u61 (R Z6411 u28 28) 61),Z2429,Z2429⟩,⟨Z3616,(R Z7614 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z679 80),Z4788,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1652 80),(R Z5653 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4230,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R Z5013 u45 45) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R (R (R Z5837 u45 45) u63 63) u124 124),Z1931,Z1931⟩,⟨(R u121 Z3055 121),Z7017,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4466 u63 63),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5287 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2068,(R Z6130 u28 28),Z2068,Z2068⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩,⟨⟨Z500,(R (R Z4644 u45 45) u124 124),Z500,Z500⟩,⟨Z1423,(R Z5416 u63 63),Z1423,Z1423⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R u61 Z6515 61),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3672,(R Z7714 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z745 71),(R Z4847 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,Z5690,Z1718,Z1718⟩,⟨(R (R u117 Z2771 117) u125 125),Z6821,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4271,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5044,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1971 u110 110),(R u61 Z5907 61),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3247,Z7104,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z344 7),(R Z4512 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1217,(R Z5325 u124 124),Z1217,Z1217⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,Z7329,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z573 80),(R Z4686 u124 124),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5506 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2542 121),Z6598,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3755,(R (R Z7750 u28 28) u44 44),Z3755,Z3755⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4882 u45 45) u63 63),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1761,(R (R Z5716 u63 63) u106 106),Z1761,Z1761⟩,⟨(R (R Z2851 u53 53) u63 63),Z6856,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4936 u63 63),Z864,Z864⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5766 u45 45) u106 106) u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6912,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5237 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R u61 Z6011 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z7175,Z3321,Z3321⟩⟩,⟨⟨Z436,(R Z4567 u106 106),Z436,Z436⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5370,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,Z6366,Z2339,Z2339⟩,⟨Z3566,(R Z7561 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z631 93),(R Z4743 u45 45),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1598,(R (R Z5623 u107 107) u124 124),Z1598,Z1598⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6723,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨Z3827,Z7820,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z4985,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,(R (R Z5800 u107 107) u124 124),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z6978 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z4431 u106 106),Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z5267 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2050,Z6066,Z2050,Z2050⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩,⟨⟨Z477,(R Z4610 u107 107),Z477,Z477⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5394 u45 45),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2437,(R Z6434 u44 44),Z2437,Z2437⟩,⟨Z3620,(R Z7627 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4793,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5662 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2746 117),(R Z6760 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4243,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z5018 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5845 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z7031 u44 44),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4478 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨Z2072,(R u61 Z6143 61),Z2072,Z2072⟩,⟨Z3433,Z7267,Z3433,Z3433⟩⟩,⟨⟨Z515,Z4651,Z515,Z515⟩,⟨(R u84 Z1431 84),(R Z5441 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2486,(R Z6538 u28 28),Z2486,Z2486⟩,⟨Z3679,(R Z7729 u44 44),Z3679,Z3679⟩⟩,⟨⟨(R u71 Z751 71),Z4852,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5697 u63 63),Z1726,Z1726⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6832,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3982⟩⟩,⟨⟨⟨Z163,(R Z4276 u106 106),Z163,Z163⟩,⟨(R u84 Z1017 84),(R Z5054 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u110 110),(R u61 Z5935 61),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3257,Z7125,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z364 71),(R Z4518 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5344 u45 45),Z1222,Z1222⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6230,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3501,Z7367,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z579 80),Z4698,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1576 u29 29) u63 63),Z5592,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R u61 Z6611 61),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3759,(R (R Z7755 u28 28) u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u80 Z804 80),(R Z4892 u124 124),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1771,(R (R Z5730 u45 45) u124 124),Z1771,Z1771⟩,⟨(R u117 Z2855 117),Z6864,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4946,Z882,Z882⟩,⟨(R u116 Z1850 116),(R (R Z5772 u106 106) u124 124),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2909 116),(R Z6955 u44 44),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1105,Z5247,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R u61 Z6019 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z7182,Z3328,Z3328⟩⟩,⟨⟨Z447,(R Z4578 u106 106),Z447,Z447⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5375 u106 106),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R u61 Z6375 61),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3572,(R Z7590 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z641 93),(R Z4749 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5630 u45 45) u124 124),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z6738 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3832,(R Z7827 u44 44),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4215 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4996,Z907,Z907⟩,⟨Z1908,(R Z5817 u45 45),Z1908,Z1908⟩,⟨(R u121 Z2956 121),(R Z6988 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R Z4439 u45 45),Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5271 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z6086 u44 44),Z2055,Z2055⟩,⟨Z3384,(R Z7238 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z487,(R Z4627 u45 45),Z487,Z487⟩,⟨Z1388,Z5400,Z1388,Z1388⟩,⟨(R Z2449 u107 107),Z6450,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3645,(R Z7678 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),(R Z4798 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5669 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2757 117),Z6801,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3911⟩⟩,⟨⟨⟨Z88,(R Z4250 u63 63),Z88,Z88⟩,⟨(R u84 Z998 84),(R Z5026 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1953,(R Z5861 u63 63),Z1953,Z1953⟩,⟨(R u126 Z3200 126),(R Z7049 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4490,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5302 u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,Z6178,Z2076,Z2076⟩,⟨Z3445,(R Z7274 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z543 u107 107),(R Z4666 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1443 u124 124),(R Z5462 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u80 Z2490 80),(R Z6550 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3707,(R Z7740 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4860 u45 45) u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1735,(R (R Z5707 u63 63) u124 124),Z1735,Z1735⟩,⟨(R u126 Z2815 126),(R Z6840 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3998⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4283 u45 45),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1051 93),(R Z5200 u45 45),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),Z5962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3261 u125 125),(R Z7132 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4531,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),(R Z5351 u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),Z6246,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3524,(R Z7491 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z585 80),(R Z4704 u124 124),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u93 Z1581 93),Z5602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6635 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3764,(R (R Z7763 u28 28) u44 44),Z3764,Z3764⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4903 u63 63) u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1788,(R Z5741 u124 124),Z1788,Z1788⟩,⟨(R u117 Z2862 117),(R Z6878 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4071,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4928 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5753 u45 45) u106 106) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,Z6904,Z2868,Z2868⟩⟩,⟨⟨Z194,Z4294,Z194,Z194⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5207 u63 63),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u7 Z1995 7),(R u61 Z5983 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3304 126),Z7145,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4548 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5357,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2290 u106 106) u107 107),(R u61 (R Z6279 u44 44) 61),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3534,(R Z7526 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z596,(R Z4724 u124 124),Z596,Z596⟩,⟨Z1589,(R Z5610 u106 106),Z1589,Z1589⟩,⟨(R u116 Z2599 116),(R u61 (R Z6675 u44 44) 61),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3783,Z7800,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4116 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z4956 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 Z1861 116),(R Z5780 u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2916 116),(R Z6967 u44 44),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨(R Z1124 u94 94),(R Z5256 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨Z3351,Z7208,Z3351,Z3351⟩⟩,⟨⟨Z456,(R (R Z4585 u63 63) u106 106),Z456,Z456⟩,⟨(R Z1336 u94 94),(R (R Z5381 u63 63) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u45 45),Z6390,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3611,(R Z7608 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4782 u124 124),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1642 80),(R Z5645 u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6750,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3861,(R Z7845 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4223 u45 45),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5009,Z917,Z917⟩,⟨Z1924,(R (R Z5830 u45 45) u124 124),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6996 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4458,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,(R u61 Z6119 61),Z2062,Z2062⟩,⟨Z3413,(R Z7252 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z492 u106 106),(R Z4640 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1393,(R Z5407 u63 63),Z1393,Z1393⟩,⟨Z2454,(R Z6494 u28 28),Z2454,Z2454⟩,⟨Z3661,Z7698,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4836 u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5684 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6813,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5035 u45 45) u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1963,(R u61 Z5875 61),Z1963,Z1963⟩,⟨Z3244,Z7100,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5320,Z1212,Z1212⟩,⟨Z2081,(R u61 Z6199 61),Z2081,Z2081⟩,⟨Z3455,(R Z7289 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4675,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5489,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2501 u110 110),(R u61 (R Z6559 u28 28) 61),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3715,(R Z7747 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4867 u63 63) u106 106),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1757,(R Z5712 u106 106),Z1757,Z1757⟩,⟨Z2832,(R Z6845 u28 28),Z2832,Z2832⟩,(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4083 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5762 u45 45) u106 106),Z1822,Z1822⟩,⟨Z2888,Z6909,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4304,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6002,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,(R Z7163 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4562 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5365 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6358,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3550,Z7547,Z3550,Z3550⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4734,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u93 Z1594 93),(R (R Z5615 u106 106) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,Z6706,Z2632,Z2632⟩,⟨Z3821,(R Z7814 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z4980,Z899,Z899⟩,⟨Z1871,(R (R (R Z5788 u63 63) u106 106) u124 124),Z1871,Z1871⟩,⟨(R u116 Z2923 116),Z6975,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z290,Z4422,Z290,Z290⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z2046,(R u61 Z6059 61),Z2046,Z2046⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨Z467,(R Z4594 u107 107),Z467,Z467⟩,⟨(R Z1340 u94 94),(R Z5390 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2430,Z6418,Z2430,Z2430⟩,⟨Z3617,Z7615,Z3617,Z3617⟩⟩,⟨⟨(R u80 Z680 80),(R Z4789 u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1654 u94 94),(R Z5655 u45 45),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6756,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4231,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z5014 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,(R Z5841 u124 124),Z1937,Z1937⟩,⟨(R u121 Z3057 121),(R Z7018 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4467 u63 63),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5289 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R u61 (R Z6131 u28 28) 61),Z2069,Z2069⟩,⟨Z3427,Z7262,Z3427,Z3427⟩⟩,⟨⟨Z503,(R (R Z4646 u45 45) u63 63),Z503,Z503⟩,⟨(R u84 Z1425 84),(R (R Z5417 u63 63) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6518 u44 44),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3674,Z7715,Z3674,Z3674⟩⟩,⟨⟨(R u71 Z746 71),(R Z4848 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5691 u124 124),Z1720,Z1720⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6822,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3974⟩⟩,⟨⟨⟨Z156,Z4272,Z156,Z156⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5045 u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1972 u110 110),(R u61 Z5911 61),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3254,(R Z7108 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z361 71),(R Z4514 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R u61 Z6215 61),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩,⟨⟨Z575,(R Z4687 u124 124),Z575,Z575⟩,⟨Z1553,(R Z5588 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3756,(R Z7751 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z801 80),Z4883,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1762 u106 106),(R (R Z5723 u107 107) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2852 117),Z6857,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,Z4941,Z869,Z869⟩,⟨Z1846,(R (R (R Z5767 u45 45) u63 63) u106 106),Z1846,Z1846⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6913 u44 44),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4310 u63 63),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5239 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6014 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z7178 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z4568 u106 106),Z440,Z440⟩,⟨Z1288,(R Z5371 u124 124),Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),Z6370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3568,Z7581,Z3568,Z3568⟩⟩,⟨⟨Z632,Z4745,Z632,Z632⟩,⟨Z1604,(R Z5626 u45 45),Z1604,Z1604⟩,⟨(R u116 Z2640 116),Z6724,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3828,(R Z7823 u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z4989 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1900 117),(R (R Z5805 u107 107) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2952 121),Z6981,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4432 u106 106),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,(R u61 Z6079 61),Z2052,Z2052⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩,⟨⟨Z478,(R (R Z4614 u107 107) u124 124),Z478,Z478⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5395 u45 45) u124 124),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2441,(R u61 (R Z6435 u44 44) 61),Z2441,Z2441⟩,⟨Z3632,(R Z7639 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),Z4794,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5664 u45 45) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2748 117),(R Z6775 u44 44),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R (R Z5019 u106 106) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5850 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z7033 u44 44),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4482 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,Z5295,Z1191,Z1191⟩,⟨Z2073,Z6150,Z2073,Z2073⟩,⟨Z3437,(R Z7268 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z522,Z4654,Z522,Z522⟩,⟨Z1432,(R Z5445 u107 107),Z1432,Z1432⟩,⟨(R u80 Z2487 80),(R u61 (R Z6539 u28 28) 61),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3689,(R Z7734 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z785 80),Z4853,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1729,(R Z5700 u124 124),Z1729,Z1729⟩,⟨(R u126 Z2809 126),Z6834,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3986⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4278 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z5056 u63 63) u124 124),Z1023,Z1023⟩,⟨Z1977,(R u61 (R Z5939 u44 44) 61),Z1977,Z1977⟩,⟨(R Z3258 u125 125),(R Z7129 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4523 u45 45),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1223,Z5345,Z1223,Z1223⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 Z6231 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨Z582,Z4699,Z582,Z582⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5596 u124 124),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6614 u44 44),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3760,(R (R Z7759 u28 28) u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u80 Z805 80),(R Z4893 u63 63),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1773,(R (R Z5731 u45 45) u63 63),Z1773,Z1773⟩,⟨Z2856,(R Z6865 u44 44),Z2856,Z2856⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4947,Z883,Z883⟩,⟨(R u116 Z1852 116),(R (R Z5773 u63 63) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2910 116),Z6959,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z268,(R Z4330 u106 106),Z268,Z268⟩,⟨Z1108,(R Z5248 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R u61 Z6031 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨Z450,(R Z4579 u106 106),Z450,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5376 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6378,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7592 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z644 93),(R Z4750 u63 63),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5631 u45 45) u63 63),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u116 Z2647 116),Z6740,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3854,(R Z7829 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4216 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5000 u124 124),Z908,Z908⟩,⟨(R u117 Z1909 117),(R (R Z5821 u45 45) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2957 121),(R Z6992 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,Z4446,Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5272 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R u61 (R Z6087 u44 44) 61),Z2057,Z2057⟩,⟨Z3385,Z7241,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u106 106),(R Z4630 u45 45),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1389,(R Z5401 u124 124),Z1389,Z1389⟩,⟨(R Z2450 u107 107),(R u61 Z6451 61),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3647,(R Z7689 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z4826,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5670 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2758 117),(R Z6802 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4251 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5027 u107 107) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1954,(R (R Z5862 u63 63) u124 124),Z1954,Z1954⟩,⟨(R u126 Z3201 126),Z7088,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4491,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z5305 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2077,(R u61 Z6183 61),Z2077,Z2077⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨(R Z544 u107 107),(R Z4667 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u93 Z1485 93),(R Z5466 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2497,(R u61 (R Z6551 u28 28) 61),Z2497,Z2497⟩,⟨Z3708,(R Z7741 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u80 Z791 80),(R Z4862 u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1739,(R (R Z5708 u106 106) u107 107),Z1739,Z1739⟩,⟨(R u126 Z2816 126),(R Z6841 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3999⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4286,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1053 117),Z5201,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R u61 Z5963 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3263 u125 125),(R (R Z7133 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4535,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1227 84),Z5352,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R u61 Z6247 61),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩,⟨⟨Z588,(R Z4706 u63 63),Z588,Z588⟩,⟨(R u93 Z1582 93),(R Z5606 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z6638 u44 44),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3776,(R (R Z7765 u28 28) u44 44),Z3776,Z3776⟩⟩,⟨⟨(R u80 Z809 80),Z4921,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1792,(R Z5742 u63 63),Z1792,Z1792⟩,⟨(R u117 Z2863 117),(R Z6880 u44 44),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4074,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4929 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R Z5758 u106 106) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2869,Z6905,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4295,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5210,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3305 126),Z7153,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4554 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5361 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z6282,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨Z3545,(R (R Z7527 u28 28) u44 44),Z3545,Z3545⟩⟩,⟨⟨Z599,(R Z4726 u63 63),Z599,Z599⟩,⟨(R u93 Z1590 93),(R Z5611 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2602 116),(R Z6690 u44 44),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3784,(R Z7808 u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4118 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4960,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1863 116),(R (R Z5781 u106 106) u124 124),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2917 116),Z6968,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z287,Z4358,Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5257 u63 63),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z6050,Z2042,Z2042⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩,⟨⟨Z459,(R (R Z4586 u63 63) u106 106),Z459,Z459⟩,⟨(R Z1337 u94 94),(R (R Z5382 u45 45) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2426 u63 63),Z6398,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3613,Z7612,Z3613,Z3613⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4786,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u80 Z1649 80),(R Z5650 u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6751,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4226,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5010 u124 124),Z935,Z935⟩,⟨Z1925,(R (R Z5835 u45 45) u124 124),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6997 u28 28) u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4462 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5285 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z6122,Z2064,Z2064⟩,⟨Z3422,(R (R Z7253 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z4642 u45 45) u124 124),Z493,Z493⟩,⟨Z1421,(R Z5410 u124 124),Z1421,Z1421⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R u61 Z6507 61),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3665,(R Z7708 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4839 u106 106),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1706,(R (R Z5685 u45 45) u124 124),Z1706,Z1706⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6814 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4267,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5036,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1966,(R u61 Z5899 61),Z1966,Z1966⟩,⟨Z3245,Z7102,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z340 7),(R Z4507 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1213 84),Z5321,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2082,Z6202,Z2082,Z2082⟩,⟨Z3456,Z7325,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4682,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5492 u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6582,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3716,(R Z7748 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u80 Z798 80),(R Z4877 u45 45),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1759 u106 106),(R Z5714 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2848 u53 53),(R Z6847 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4084 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5763 u45 45) u106 106),Z1825,Z1825⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6910,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4306 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5235,Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R u61 Z6003 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,Z7164,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4563 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5366,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R u61 Z6359 61),Z2334,Z2334⟩,⟨Z3551,(R Z7548 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R u93 Z628 93),Z4738,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),(R (R Z5616 u63 63) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6714,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3823,Z7818,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4206,Z35,Z35⟩,⟨(R u84 Z901 84),(R Z4981 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1893 u45 45),(R (R (R Z5794 u45 45) u107 107) u124 124),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2928,Z6976,Z2928,Z2928⟩⟩,⟨⟨Z291,Z4426,Z291,Z291⟩,⟨(R u7 Z1132 7),Z5265,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R Z6062 u28 28),Z2047,Z2047⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩,⟨⟨Z469,(R Z4598 u107 107),Z469,Z469⟩,⟨Z1341,(R Z5391 u45 45),Z1341,Z1341⟩,⟨Z2431,Z6422,Z2431,Z2431⟩,⟨Z3618,(R Z7623 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z683,(R Z4791 u45 45),Z683,Z683⟩,⟨(R u1 Z1663 1),Z5656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6757,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z944 84),(R Z5015 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5842 u63 63),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R Z7023 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4470,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5290 u45 45) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z6138,Z2070,Z2070⟩,⟨Z3428,Z7265,Z3428,Z3428⟩⟩,⟨⟨Z512,(R (R Z4647 u45 45) u63 63),Z512,Z512⟩,⟨Z1426,Z5431,Z1426,Z1426⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R u61 (R Z6519 u44 44) 61),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3675,(R Z7723 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z748 71),(R Z4849 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z5692 u63 63),Z1723,Z1723⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6829 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3975⟩⟩,⟨⟨⟨Z159,(R Z4274 u106 106),Z159,Z159⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5046 u63 63),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1974 u110 110),(R u61 (R Z5915 u28 28) 61),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3255,(R Z7118 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4515 u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1220 84),Z5341,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R Z6218 u44 44),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3498,Z7347,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z577 80),(R Z4688 u124 124),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1558,(R Z5589 u107 107),Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R u61 Z6603 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3757,(R Z7753 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u80 Z802 80),Z4886,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1763 u106 106),(R Z5726 u45 45),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2853 117),Z6858,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,(R Z4944 u45 45),Z871,Z871⟩,⟨(R u116 Z1847 116),(R Z5768 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2905 116),Z6916,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z247,(R Z4311 u63 63),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5245 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R u61 (R Z6015 u44 44) 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨Z444,(R Z4570 u106 106),Z444,Z444⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5372 u63 63),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 Z6371 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3569,(R Z7584 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z635 93),Z4746,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1606,(R Z5627 u45 45),Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z6726,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3829,Z7824,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4213 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),(R Z4994 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1903 117),(R (R Z5814 u107 107) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),(R Z6982 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R Z4434 u107 107),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5269 u45 45) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z6082,Z2053,Z2053⟩,⟨Z3378,(R Z7234 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z480,(R (R Z4618 u63 63) u107 107),Z480,Z480⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5396 u45 45) u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2443,Z6438,Z2443,Z2443⟩,⟨Z3633,(R Z7645 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),Z4796,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5665 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2749 117),(R Z6796 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4247 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R Z5020 u63 63) u106 106),Z969,Z969⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5855 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z7043 u28 28),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4484 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5296 u124 124),Z1197,Z1197⟩,⟨Z2074,(R u61 Z6151 61),Z2074,Z2074⟩,⟨Z3439,Z7272,Z3439,Z3439⟩⟩,⟨⟨Z540,Z4655,Z540,Z540⟩,⟨(R u84 Z1434 84),(R Z5452 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2488,(R Z6542 u28 28),Z2488,Z2488⟩,⟨Z3691,(R Z7736 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z787 80),Z4856,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1731,(R Z5705 u124 124),Z1731,Z1731⟩,⟨(R u126 Z2812 126),(R Z6835 u44 44),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3988⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4281 u45 45),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1044 u29 29),Z5197,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z5958,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3259 u125 125),(R Z7130 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4526,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1224,Z5346,Z1224,Z1224⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6238,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3517,Z7383,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z583 80),(R Z4702 u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5598 u106 106),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2560,(R u61 (R Z6615 u44 44) 61),Z2560,Z2560⟩,⟨Z3762,(R Z7760 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u80 Z806 80),(R Z4901 u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1779,Z5732,Z1779,Z1779⟩,⟨Z2859,Z6868,Z2859,Z2859⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z4949,Z884,Z884⟩,⟨Z1855,(R Z5776 u106 106),Z1855,Z1855⟩,⟨(R u116 Z2911 116),(R Z6961 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z269,(R Z4334 u107 107),Z269,Z269⟩,⟨Z1109,(R Z5249 u107 107),Z1109,Z1109⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨Z3335,Z7203,Z3335,Z3335⟩⟩,⟨⟨Z452,(R (R Z4582 u106 106) u124 124),Z452,Z452⟩,⟨Z1317,(R Z5377 u106 106),Z1317,Z1317⟩,⟨Z2401,Z6382,Z2401,Z2401⟩,⟨Z3579,(R (R Z7593 u28 28) u44 44),Z3579,Z3579⟩⟩,⟨⟨Z647,Z4768,Z647,Z647⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5636 u124 124),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6741,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3858,Z7834,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4218 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,(R Z5001 u63 63),Z909,Z909⟩,⟨(R u117 Z1911 117),(R Z5825 u45 45),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2961 121),(R Z6993 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5274 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6090,Z2058,Z2058⟩,⟨Z3386,Z7243,Z3386,Z3386⟩⟩,⟨⟨(R Z489 u106 106),(R Z4631 u45 45),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1390,(R Z5402 u63 63),Z1390,Z1390⟩,⟨Z2451,Z6458,Z2451,Z2451⟩,⟨Z3649,(R Z7690 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z4827,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R Z5671 u63 63) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2761 117),(R Z6808 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4254,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5030 u45 45),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1956,(R Z5866 u124 124),Z1956,Z1956⟩,⟨(R u126 Z3204 126),Z7092,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5310 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2078,Z6186,Z2078,Z2078⟩,⟨Z3447,Z7278,Z3447,Z3447⟩⟩,⟨⟨(R Z545 u107 107),(R Z4668 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1487 93),(R Z5467 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2498 80),(R (R Z6554 u28 28) u44 44),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3710,(R Z7742 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u80 Z794 80),(R Z4863 u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1744,(R (R Z5709 u45 45) u106 106),Z1744,Z1744⟩,⟨(R u126 Z2818 126),(R Z6842 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4002⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4288,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1054 93),Z5202,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),(R u61 Z5967 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3292 126),(R Z7134 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4542,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,(R Z5353 u106 106),Z1228,Z1228⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R u61 (R Z6255 u28 28) 61),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3530,(R Z7508 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u80 Z589 80),(R Z4707 u63 63),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u93 Z1583 93),(R Z5607 u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 (R Z6639 u44 44) 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7778 u44 44),Z3778,Z3778⟩⟩,⟨⟨(R u80 Z810 80),Z4925,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1813 u107 107),(R Z5745 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2864 117),Z6889,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29597 ok29597)
