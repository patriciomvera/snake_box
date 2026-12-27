import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 6494001592850987663380) (lf 90117)) (node (lf 2617548835) (lf 1008926169741606923) (lf 108864000081990) (lf 2617548835)) (node (lf 106115691389105) (lf 9371981916323250487348) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258211) (lf 1103509466014089296) (lf 7047258211) (lf 7047258211))) (node (node (lf 1663115) (lf 3408249) (lf 8191102048734865047574) (lf 1663115)) (node (lf 15637815461) (lf 819740898920677404) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 5771952186) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740299874350) (lf 1044923081459761160) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801122309) (lf 1035922479140667403) (lf 6125057710773940551712) (lf 46732801122309)) (node (lf 11879702701) (lf 8486313016404165951532) (lf 11879702701) (lf 11879702701)) (node (lf 1843409) (lf 9150611986836148224064) (lf 1843409) (lf 1843409)) (node (lf 2007261) (lf 999913472794427400) (lf 2007261) (lf 2007261))) (node (node (lf 103914654638235) (lf 136347495383051) (lf 909828290939273254) (lf 103914654638235)) (node (lf 12416639157) (lf 9150611975841031946284) (lf 12416639157) (lf 12416639157)) (node (lf 1810651) (lf 8412724223781565628506) (lf 1810651) (lf 1810651)) (node (lf 3227927) (lf 7305676342096147333132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3211601) (lf 891813891221798932) (lf 1597573)) (node (lf 1351717) (lf 1035951068658057312) (lf 891817187206545470) (lf 1351717)) (node (lf 4765294659) (lf 8265006136212335362102) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 76973196017672) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 105562176487435) (lf 7453367393773962166294) (lf 385055)) (node (lf 1417261) (lf 1144000075715264540) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 126450683002938) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 936839987327189000) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 981883680853491723) (lf 7231916398394055458848) (lf 117108525670533)) (node (lf 3691405347) (lf 954857684640153644) (lf 3691405347) (lf 3691405347)) (node (lf 981901281160872082) (lf 139646433149000) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105599) (lf 7453151215494289850380) (lf 2105599) (lf 2105599))) (node (node (lf 2214846491) (lf 1116998268757737483) (lf 7674737338654227218470) (lf 2214846491)) (node (lf 2039993) (lf 954862082686664756) (lf 2039993) (lf 2039993)) (node (lf 69825498701903) (lf 9150621013826612281444) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 7305766414088694906892) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 891794097462362132) (lf 1409392645)) (node (lf 15369347237) (lf 1117019159478976523) (lf 1044943972583931974) (lf 15369347237)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 1108013067185963174) (lf 693636807732150280) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1695903) (lf 85767678558219) (lf 828750302701420570) (lf 1695903)) (node (lf 103915460059277) (lf 9150539909450900865052) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832672909) (lf 1144050653250650170) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 1044931877552914440) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 864791188308672523) (lf 882793495277371424) (lf 1237141)) (node (lf 103915996881045) (lf 9371810775139363586092) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 1008922871206690900) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 136347495497739) (lf 7305766430581369323562) (lf 14966579355)) (node (lf 35738356244511) (lf 9371810779537410097204) (lf 35738356244511) (lf 35738356244511)) (node (lf 9371954918371161129118) (lf 134705073340424) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 1044912086746726412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3342697) (lf 6125039690877872898070) (lf 581639)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 8486529194683838267446) (lf 56629748359235) (lf 56629748359235)) (node (lf 1908967) (lf 882790193923571720) (lf 1908967) (lf 1908967))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 8560054946807259938842) (lf 10134659219)) (node (lf 7449468971) (lf 9371954881531346681884) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 981890277923536960) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 104460987121672) (lf 16577781943) (lf 16577781943))) (node (node (lf 711654513434574986) (lf 4832313355) (lf 936849888569327652) (lf 711654513434574986)) (node (lf 105015777091751) (lf 981879282807259180) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 9371981933915436531796) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 7453205258689818394636) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910173) (lf 1117009263874179083) (lf 7674755358550294872112) (lf 106113677910173)) (node (lf 140200551833759) (lf 1035926877187522612) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101206689) (lf 1103496268921569316) (lf 15101206689) (lf 15101206689)) (node (lf 3408183) (lf 8191048004439824875540) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 7453232284685629177876) (lf 548871)) (node (lf 2886000675) (lf 1026940571136852058) (lf 999913478834339920) (lf 2886000675)) (node (lf 141300197744801) (lf 954863182198292534) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258149) (lf 693631310173929480) (lf 7047258149) (lf 7047258149))) (node (node (lf 1206988890263601156) (lf 3506553) (lf 7231916392896497319958) (lf 1206988890263601156)) (node (lf 1044936280432230564) (lf 8412535038512355262492) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259986953) (lf 126450682888250) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638077617) (lf 855774093314916360) (lf 15638077617) (lf 15638077617))) (node (node (lf 10537312403) (lf 1144008871808172039) (lf 7305649331493499338784) (lf 10537312403)) (node (lf 1450157) (lf 7084369473998944649260) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 9372062987713613070400) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 127550731649032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230797) (lf 954868679756480519) (lf 101166210727974) (lf 121506572230797)) (node (lf 1515703) (lf 9372062976718496792620) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 8486529214475047567450) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 7010555458514021908492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3391829) (lf 101165002768404) (lf 1204363)) (node (lf 55528894341157) (lf 1144037459715145824) (lf 999903578263633982) (lf 55528894341157)) (node (lf 5570617411) (lf 9371810780636921724982) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365607) (lf 738671705165299720) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187979) (lf 774704900767711239) (lf 882787997719232534) (lf 1187979)) (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794251) (lf 1026940568519524410) (lf 1794251) (lf 1794251)) (node (lf 2007251) (lf 101166478606344) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1008905281906409524) (lf 882806692772347936) (lf 1237015)) (node (lf 12148170915) (lf 1026915279751823404) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647124) (lf 1117012562409111624) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 666609718046916620) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 5771952135) (lf 7674755353052736733222) (lf 2080595991)) (node (lf 1414164371814563866) (lf 1026919677798334516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418591) (lf 134699569741832) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326241) (lf 7305793435686459179020) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 909808495971876884) (lf 4630683653)) (node (lf 99517413499013) (lf 1144050653250650123) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530236715013) (lf 1035927976699150390) (lf 55530236715013) (lf 55530236715013)) (node (lf 1108012517094375590) (lf 765694402843820040) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879456909) (lf 981870490002604060) (lf 8560009910810986151962) (lf 11879456909)) (node (lf 846773498580123812) (lf 1026906483659030556) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120959836651660) (lf 1008911876090298432) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147447) (lf 108863999754248) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515669) (lf 1008906381149601846) (lf 8560181050895361425440) (lf 1515669)) (node (lf 9002857884217955877012) (lf 1008900880974020652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1144030862041071700) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 7231817308207136849932) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 116557292945492) (lf 8560226092389193351210) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 1026919677798449204) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332689952801) (lf 1103490769752735756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 6493929535256949604372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145136138895364) (lf 3244399) (lf 7305631311597431685142) (lf 145136138895364)) (node (lf 12282355879) (lf 7084360458003596869660) (lf 12282355879) (lf 12282355879)) (node (lf 56630687883331) (lf 9371981917422762115126) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016101) (lf 999883785980035080) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403111059) (lf 864785690750451719) (lf 855785094605422618) (lf 10403111059)) (node (lf 11879702699) (lf 9150620974244193681436) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1116998268757917760) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 999906875724562440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981871590588432522) (lf 5771837451) (lf 8191210142822503530532) (lf 981871590588432522)) (node (lf 105015642841255) (lf 1116987273641639980) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 1035947767908483158) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454623) (lf 119856096297046) (lf 936853188446388286) (lf 123708011454623)) (node (lf 1144019871287591070) (lf 8412697181293080428596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913040483) (lf 1103496269055787046) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7231844334202947633172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 7231889370199221420052) (lf 286739)) (node (lf 11208532131) (lf 1117012563684425818) (lf 127555697754216) (lf 11208532131)) (node (lf 141300197630113) (lf 1026920777309962294) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425541) (lf 792710503452475400) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95118293049477) (lf 3416479) (lf 891813891356016662) (lf 95118293049477)) (node (lf 127555698294948) (lf 864776894657544220) (lf 127555698294948) (lf 127555698294948)) (node (lf 57729796874249) (lf 1008922871206674490) (lf 57729796874249) (lf 57729796874249)) (node (lf 15570960560) (lf 936838887815544840) (lf 15570960560) (lf 15570960560))) (node (node (lf 117108525670547) (lf 864790088797028363) (lf 828753601639006240) (lf 117108525670547)) (node (lf 1450129) (lf 8043600165833586163756) (lf 1450129) (lf 1450129)) (node (lf 5839151171) (lf 1026937269984591944) (lf 5839151171) (lf 5839151171)) (node (lf 141304358756543) (lf 6051198665889813790732) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 121506572181645) (lf 105562445103168) (lf 8560145025396877279270) (lf 121506572181645)) (node (lf 12953526453) (lf 819754093999734836) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 9371981937213971415130) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 8191147079233580695564) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3539285) (lf 7674728321559367811092) (lf 1597587)) (node (lf 11611185315) (lf 1035953267949748324) (lf 891820485741428804) (lf 11611185315)) (node (lf 13624713411) (lf 1008906378532159542) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 855765297221763080) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695889) (lf 85765799510027) (lf 7674755344256643710998) (lf 1695889)) (node (lf 3288703013) (lf 954848888547246108) (lf 3288703013) (lf 3288703013)) (node (lf 14832771275) (lf 1035951066443415610) (lf 14832771275) (lf 14832771275)) (node (lf 1859795) (lf 936842186350477320) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238822162438) (lf 1035926879402246196) (lf 1044936279357980704) (lf 10256777044238822162438)) (node (lf 819754100241744018) (lf 864785691287486508) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916741) (lf 1117015860944044104) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 6493929530858903093260) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 123154362794056) (lf 8560226090190170095654) (lf 6375596055)) (node (lf 12953559197) (lf 864790089333997620) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 134700912082952) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 8560181039900245147660) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 8560289130689348747284) (lf 11074183301)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 8412697182392592056374) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 891795194289242120) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027202705) (lf 1026906486007955484) (lf 7231871359099246788634) (lf 14027202705)) (node (lf 846773498580074636) (lf 8265123215508996046876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1144019866924679232) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 127555697704968) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 1035927978913873974) (lf 7305658340891777351716) (lf 32437539397651)) (node (lf 34638307581975) (lf 1144008871808401452) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843413) (lf 9371927890719907987540) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 693631315811188748) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 1008922871206674439) (lf 999900284157935664) (lf 53330676293663)) (node (lf 69823216705567) (lf 8043735278220454035508) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556703776) (lf 1103489670777962516) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309873) (lf 7453160227091591118868) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3482023) (lf 6125057705276382412822) (lf 1138699)) (node (lf 8486322024707295297670) (lf 8043591149838238384156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 105558888153146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1851562) (lf 792721498568917000) (lf 1851562) (lf 1851562))) (node (node (lf 14161240211) (lf 94567060275244) (lf 999900282681540634) (lf 14161240211)) (node (lf 12819226795) (lf 810742494819418156) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 8486484164185122619456) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130745) (lf 936857579513495560) (lf 16712130745) (lf 16712130745))) (node (node (lf 15944730714125) (lf 123151745237003) (lf 7305676356389798494246) (lf 15944730714125)) (node (lf 135802505322647) (lf 8486484153190006341676) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1035951066443415638) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7305658327697637818380) (lf 3293455) (lf 3293455))) (node (node (lf 106113677893777) (lf 126450683002887) (lf 936856486981271620) (lf 106113677893777)) (node (lf 35738356162593) (lf 8412724202890844700724) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 8191075026037589147668) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 7453277320681902964756) (lf 1106053)) (node (lf 11476983971) (lf 1026943867054456839) (lf 8560172060188781084734) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 864791188845625398) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099005867797004484) (lf 909804095508938760) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 101165136986134) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 981870486714007580) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1144030862041055290) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 855775192826560520) (lf 974931) (lf 974931))) (node (node (lf 14295474325) (lf 954862082686615563) (lf 8560036935707285307424) (lf 14295474325)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 123151745466440) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708849987774) (lf 828743704692031500) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117414157133615939724) (lf 1026926274868150279) (lf 8191237165519779430438) (lf 8117414157133615939724)) (node (lf 16711622837) (lf 9150404814656219037748) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 9371972933313251541088) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 936849886958714892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490135) (lf 7453376399873705295892) (lf 872488965)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 1044942873072304196) (lf 125905692565667)) (node (lf 14161600707) (lf 8043735279319965663286) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 936830091722391560) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 85771235688476) (lf 1044917584304865302) (lf 1302663)) (node (lf 103915728511147) (lf 1026906483658915868) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832722061) (lf 1117018059967332410) (lf 14832722061) (lf 14832722061)) (node (lf 2040053) (lf 891809487940616200) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 1116991672963498036) (lf 7305793446681575456800) (lf 12282159251)) (node (lf 169328347856916) (lf 8265006130714777223212) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470535) (lf 1117019159478976584) (lf 52232641470535) (lf 52232641470535)) (node (lf 3219847) (lf 7674521151578461880332) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 125353654517832) (lf 891813892698193962) (lf 12819112095)) (node (lf 864795044384964764) (lf 8265006135112823734324) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140202699612319) (lf 134703328296968) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 8560226075896518934540) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3359079) (lf 7305604289999667413014) (lf 1105927)) (node (lf 10846928735012479320070) (lf 8043555121041219354652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369543813) (lf 8412724203990356328502) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 1044917583901540360) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 1035913683047514123) (lf 7305676349792728727578) (lf 1812111379)) (node (lf 4228259887) (lf 9371927859933582409756) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 909831583300042760) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1144014369366392843) (lf 7231916400593078714404) (lf 87421711769747)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 9371954912317672259668) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 828750301761896460) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207516225564) (lf 1026937269984591879) (lf 8191237171017337569328) (lf 10625756967207516225564)) (node (lf 140200686117047) (lf 9371900851529957670964) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321377) (lf 1103490770423824406) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 6493947549655459119124) (lf 3473717) (lf 3473717)))) (node (node (node (lf 614411) (lf 3506547) (lf 828753600967917590) (lf 614411)) (node (lf 12416589991) (lf 9150395794262824747036) (lf 12416589991) (lf 12416589991)) (node (lf 126457193447558) (lf 1035933474257109050) (lf 126457193447558) (lf 126457193447558)) (node (lf 24428445740) (lf 891800691847462920) (lf 24428445740) (lf 24428445740))) (node (node (lf 46732801122323) (lf 981879286095626284) (lf 7453376403172240179226) (lf 46732801122323)) (node (lf 1369129474381430828) (lf 810742496698466348) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 8486511185782886891584) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9445854497302812360888) (lf 936859778536783880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279038238836817932) (lf 125353654517818) (lf 7674638259462424887334) (lf 1279038238836817932)) (node (lf 9076626847213796245654) (lf 8486511174787770613804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 1144039658134208598) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 8560036924712169029644) (lf 3227925) (lf 3227925))) (node (node (lf 15101075617) (lf 136347495612427) (lf 909835988728627270) (lf 15101075617)) (node (lf 175926222913568) (lf 8486529193584326639668) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 6493992585651732906004) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 828753600833699860) (lf 155653)) (node (lf 2885984291) (lf 1008926172627337306) (lf 936859785516154954) (lf 2885984291)) (node (lf 141300197744825) (lf 9372062981116543303732) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806341) (lf 134704133947472) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155085) (lf 3424633) (lf 8560036930209727168534) (lf 1155085)) (node (lf 15637880997) (lf 819740899860201500) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 119852807815226) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 87968312459272) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836931262867980292) (lf 1116987274648551468) (lf 6493992592248802672672) (lf 10182836931262867980292)) (node (lf 1450159) (lf 9150395803058917769260) (lf 1450159) (lf 1450159)) (node (lf 15101206673) (lf 9371972915721065496640) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 1044949469739221000) (lf 1810621) (lf 1810621))) (node (node (lf 86322065875085) (lf 139646432919563) (lf 936849888703545382) (lf 86322065875085)) (node (lf 12416639157) (lf 9371972904725949218860) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 8486511200076538052698) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 7453250294686092181516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3244369) (lf 909828289731313684) (lf 1204359)) (node (lf 29140078338083) (lf 1035951066443415563) (lf 8191291221909447508030) (lf 29140078338083)) (node (lf 5033730115) (lf 8412580088802280210486) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 675621309442588680) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 9060401163) (lf 7674728322658879438870) (lf 647199)) (node (lf 26941055131685) (lf 864776895194464284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 136347495612474) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 999890383049900040) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136348821) (lf 1008905279020367879) (lf 7305703374689027883040) (lf 117110136348821)) (node (lf 3959840803) (lf 94563771826220) (lf 3959840803) (lf 3959840803)) (node (lf 1744981) (lf 1008926169741606984) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 7674512144379207122956) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214846487) (lf 1144019866924613643) (lf 8191246172719034187814) (lf 2214846487)) (node (lf 32439015923739) (lf 98961818337332) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 9371981942711529554020) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 7453340366678639755276) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 7674755343157132083220) (lf 2483134469)) (node (lf 12148056197) (lf 1117019160754192486) (lf 8560226109981379395658) (lf 12148056197)) (node (lf 46734143692867) (lf 981884780365398070) (lf 46734143692867) (lf 46734143692867)) (node (lf 1044962122311188646) (lf 720658405899026440) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695919) (lf 981870486713761799) (lf 7010483408616565243930) (lf 1695919)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960239354052) (lf 954868679756546112) (lf 120960239354052) (lf 120960239354052)) (node (lf 8523817079) (lf 96764405612552) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319063) (lf 100064618414134) (lf 7453376406470775062560) (lf 1319063)) (node (lf 9002857885867424759972) (lf 954857684640268332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907479) (lf 1026937269984608340) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 6272586616372495335436) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 136348770959432) (lf 7305793452179133595690) (lf 12819095703)) (node (lf 69823350956091) (lf 98961818452020) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621381278) (lf 134705744510984) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309867) (lf 5903633724897170210836) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3342701) (lf 6493974572352735019030) (lf 1237127)) (node (lf 11745419427) (lf 9371720694350722990108) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 9150611981338590085174) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 891797393312530440) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403094675) (lf 819749693805658123) (lf 765696606430642202) (lf 10403094675)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1008911876090413120) (lf 14027448523) (lf 14027448523)) (node (lf 1144050661371723958) (lf 891820483057057800) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8043492070650799079562) (lf 9328721978) (lf 999900283352629284) (lf 8043492070650799079562)) (node (lf 135802505339063) (lf 1008900880974135340) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 9372062998708729348180) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))) (node (node (lf 123705863954589) (lf 1144030862041055243) (lf 8560226095687728234544) (lf 123705863954589)) (node (lf 864796144030826654) (lf 1116991671688151092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821409) (lf 134702523793446) (lf 17248821409) (lf 17248821409)) (node (lf 3424567) (lf 8559982885914686996500) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 7674593213570546450452) (lf 155659)) (node (lf 3422871587) (lf 1035947767908483083) (lf 1044949475108126800) (lf 3422871587)) (node (lf 106115557171377) (lf 100061329965110) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 720652908340805640) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95118293082253) (lf 3539321) (lf 7305703369191469744150) (lf 95118293082253)) (node (lf 127555161342116) (lf 8486322014807327686684) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874309) (lf 136347495497786) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248690353) (lf 882795691481792520) (lf 17248690353) (lf 17248690353))) (node (node (lf 12147925139) (lf 1144008871808172043) (lf 7674584212968361459744) (lf 12147925139)) (node (lf 12953460909) (lf 819749695013699628) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 116554004594760) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 5534689831825006821388) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 103914654638221) (lf 954868679756480523) (lf 7231979452087373643814) (lf 103914654638221)) (node (lf 16711622839) (lf 819754092120686644) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 9150612001129799385178) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 7231916387398939181068) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3424597) (lf 7305766418486741418004) (lf 1335435)) (node (lf 55528894275589) (lf 1144037459110920203) (lf 1044939574537420862) (lf 55528894275589)) (node (lf 6644359235) (lf 954863182198407222) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 747678904554258440) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 774704900767711243) (lf 7674737329858134196246) (lf 1187975)) (node (lf 3020251173) (lf 8412580074508629049372) (lf 3020251173) (lf 3020251173)) (node (lf 14698537163) (lf 1117012562409111610) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 882798990016725000) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 1026919677798285319) (lf 891813892027105312) (lf 47832447049751)) (node (lf 12148170899) (lf 1035922479140782124) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1144034160575987784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 5903633720499123699724) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 9060401224) (lf 8560199068592405823526) (lf 4228112411)) (node (lf 1414162721943142426) (lf 1035926877187293236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 134700106678280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 8560172032700990390284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8191291198819703324692) (lf 10000375941)) (node (lf 125905692565637) (lf 6641602571436743295004) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868501719538221060) (lf 1116992771199778870) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 792716001010696200) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 1008892087498440732) (lf 7305649328194964455450) (lf 14026940557)) (node (lf 792728653582860428) (lf 1035913683047989276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960239304844) (lf 1026926274868215872) (lf 120960239304844) (lf 120960239304844)) (node (lf 8523800679) (lf 111063023042568) (lf 8523800679) (lf 8523800679))) (node (node (lf 1515681) (lf 1008906378532012043) (lf 7674755349754201849888) (lf 1515681)) (node (lf 9002857885867424645268) (lf 1026915279751938092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 8265123246295321624660) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 116554004594699) (lf 882806693846089776) (lf 1318945)) (node (lf 34638576148527) (lf 1116991671688036404) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818512) (lf 1103492968776024076) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178801) (lf 828744804740546580) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 7674566193072293806102) (lf 1188989884648439812)) (node (lf 15503581351) (lf 810733699665920028) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9372062982216054931510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040041) (lf 1044919782924828680) (lf 2040041) (lf 2040041))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 891813891624452122) (lf 12013723795)) (node (lf 11879702695) (lf 9371981903129110954012) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1144019866924793920) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 1044942872669356040) (lf 25233924214) (lf 25233924214))) (node (node (lf 1286173) (lf 119852807700491) (lf 7674728330355460833316) (lf 1286173)) (node (lf 105015642841239) (lf 1144008871808516140) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 1117012562409111638) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 6494001588452941152268) (lf 3211535) (lf 3211535))) (node (node (lf 10805813393) (lf 123154362794070) (lf 999903583229689918) (lf 10805813393)) (node (lf 9371810785588483047582) (lf 8486484157588052852788) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778806339) (lf 134702523875376) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7305631310497920057364) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 828759098391920660) (lf 548883)) (node (lf 11476967587) (lf 1144034160575987719) (lf 7305793463174249873470) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 1035927976698921014) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474425509) (lf 101164465094664) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10537246853) (lf 3359103) (lf 936849887629803542) (lf 10537246853)) (node (lf 1400875) (lf 85766739279900) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 1026937269984591930) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17181573296) (lf 1044925280483049480) (lf 17181573296) (lf 17181573296))) (node (node (lf 117110136283283) (lf 98965106786356) (lf 7231871362397781671968) (lf 117110136283283)) (node (lf 12953460881) (lf 8264961094718503436332) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 1117009263874179144) (lf 5839151123) (lf 5839151123)) (node (lf 140204310257855) (lf 6124985642184786214924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6936696433977169445004) (lf 981890277923356679) (lf 7305793449980110340134) (lf 6936696433977169445004)) (node (lf 136902151184565) (lf 8043600170231632674868) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 9372063002007264231514) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 882806691430170636) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3359063) (lf 8191237155624174780436) (lf 1597603)) (node (lf 12148056227) (lf 1117018059967332359) (lf 8560199085085080240196) (lf 12148056227)) (node (lf 14161584323) (lf 1026920777310076982) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 882786895388639240) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302667) (lf 864776894657298443) (lf 8191291199919214952470) (lf 1302667)) (node (lf 3288702989) (lf 85767678918684) (lf 3288702989) (lf 3288702989)) (node (lf 14027415693) (lf 1117015860944044090) (lf 14027415693) (lf 14027415693)) (node (lf 1859763) (lf 101166881308680) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965446) (lf 1035926877187244043) (lf 7674701306558673305632) (lf 10256777044239291965446)) (node (lf 1482805) (lf 7822284272944942678060) (lf 1482805) (lf 1482805)) (node (lf 14832804037) (lf 1144037459110920264) (lf 14832804037) (lf 14832804037)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 125351037042695) (lf 936839989340799014) (lf 6375858207)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 140202833862863) (lf 134701314785288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 891789699415851020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1044916484793237524) (lf 13221666949)) (node (lf 30239724199971) (lf 774704902646890524) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182403) (lf 8486484158687564480566) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 909809593067159560) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 936845490254913676) (lf 1026906483658555403) (lf 7305658335394219212826) (lf 936845490254913676)) (node (lf 1433647) (lf 8412697168098940895260) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 954868679890862144) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 12348932104) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 1035927976698888203) (lf 828755800930730020) (lf 50031738724379)) (node (lf 65424633159703) (lf 954857684774584364) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040021) (lf 8412724220483030745172) (lf 2040021) (lf 2040021)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 1008922873824018516) (lf 7305793455477668479024) (lf 53330676293661)) (node (lf 69823216672799) (lf 8265096207105371308084) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321437) (lf 1103490770289606676) (lf 15101321437) (lf 15101321437)) (node (lf 3375413) (lf 7674521155976508391444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3359091) (lf 7231862349700968775702) (lf 106507)) (node (lf 11879637157) (lf 8264952078723155656732) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 981890277923356730) (lf 127007486173379) (lf 127007486173379)) (node (lf 1654954) (lf 101165807435784) (lf 1654954) (lf 1654954))) (node (node (lf 7748434236364146507923) (lf 954857684640038919) (lf 7453340374375221149722) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 7084360466799689891884) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791076936) (lf 9150566950839874437184) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17249018089) (lf 999907975236206600) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143888187405) (lf 123154631229498) (lf 828759099599880230) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 1117015860944044118) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 7453232280287582666764) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 126452897726550) (lf 999906881764573252) (lf 123705863938193)) (node (lf 175926223028272) (lf 8486511179185817124916) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 134703463465030) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 8560009907512451268628) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7674638249566820237332) (lf 1138821)) (node (lf 12013887651) (lf 1026943869403299936) (lf 7674737351848366751806) (lf 12013887651)) (node (lf 9445602264933327044768) (lf 7822284278442500816950) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004452) (lf 936825693675814920) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 253963) (lf 3506559) (lf 7674701301061115166742) (lf 253963)) (node (lf 11611234467) (lf 1008892084880883740) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 119852807929914) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 882796790993436680) (lf 974899) (lf 974899))) (node (node (lf 12147925125) (lf 98965106901044) (lf 747685506456010784) (lf 12147925125)) (node (lf 3557187619) (lf 9371765739143089799212) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 125351037157448) (lf 14295916691) (lf 14295916691)) (node (lf 140754602934462) (lf 7010429357724455305228) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 8117414155484147122316) (lf 1026926274868150283) (lf 8560172046994641551398) (lf 8117414155484147122316)) (node (lf 1581241) (lf 9371765743541136310324) (lf 1581241) (lf 1581241)) (node (lf 53332690001999) (lf 9150621011627589025888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 999900281742016524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 7674737328758622568468) (lf 1409359877)) (node (lf 125906229436579) (lf 1144039658134208523) (lf 8560199086184591867974) (lf 125906229436579)) (node (lf 15235342531) (lf 8265096208204882935862) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 999880487445102600) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 954848891969896476) (lf 6051252716781923729434) (lf 1433735)) (node (lf 97318390292621) (lf 1035913683047874588) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832771269) (lf 1144039658134208570) (lf 14832771269) (lf 14832771269)) (node (lf 2007269) (lf 909823886718533640) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 1144013269854748679) (lf 7453367399271520305184) (lf 12282224791)) (node (lf 1387137825643986964) (lf 8412580083304722071596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470487) (lf 1144040757645852744) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 8191029985643268849676) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 126452897726536) (lf 936849888971980842) (lf 14966595743)) (node (lf 1564735) (lf 8412580087702768582708) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 134703462531080) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162411) (lf 936825695689637900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3457383) (lf 7674539171474529533974) (lf 73735)) (node (lf 10847144907794593103878) (lf 8264916049926136627228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 8486511180285328752694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 82470754238472) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570207763) (lf 1116978478555529244) (lf 7453250302382673575962) (lf 5570207763)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8486457142587358347328) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 936853181466918920) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 105557411708935) (lf 7305703376888051138596) (lf 120407194837147)) (node (lf 11437512780695877238806) (lf 8486457131592242069548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 9150611997831264501844) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 7010483400919983849484) (lf 3326217) (lf 3326217))) (node (node (lf 1297089473536073758) (lf 1026937269984591883) (lf 8560172052492199690288) (lf 1297089473536073758)) (node (lf 140200686117039) (lf 981883680853770292) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025113761) (lf 1103490770692259866) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155211) (lf 3539315) (lf 7231871356900223533078) (lf 1155211)) (node (lf 15637815463) (lf 9371756723147742019612) (lf 15637815463) (lf 15637815463)) (node (lf 126457663250566) (lf 1116998268757737530) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291535) (lf 909815090625380360) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 29139004465157) (lf 1008900883591462956) (lf 7674737332057157451802) (lf 29139004465157)) (node (lf 167129056133164) (lf 8043591158634331406380) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101206735) (lf 9150593972437638709312) (lf 15101206735) (lf 15101206735)) (node (lf 2105589) (lf 999910174259494920) (lf 2105589) (lf 2105589))) (node (node (lf 1279039888305586188) (lf 126452897726522) (lf 855785095410728998) (lf 1279039888305586188)) (node (lf 9076653869361651826838) (lf 9150593961442522431532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 1117019159478976598) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 747674511339733004) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 139647037456470) (lf 936857586492899398) (lf 123708011454609)) (node (lf 106115691421881) (lf 9150611980239078457396) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 1103509465208782916) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 7305649324896429572116) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 7231871355800711905300) (lf 286725)) (node (lf 3422855203) (lf 1026940570868416602) (lf 1044946176573243466) (lf 3422855203)) (node (lf 106115691323553) (lf 864791188308705334) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806309) (lf 666609712007053320) (lf 6778806309) (lf 6778806309))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 7231889371298733047830) (lf 9887652997285959254020)) (node (lf 15637881009) (lf 8043600157037493141532) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 123151745351738) (lf 57729796874311) (lf 57729796874311)) (node (lf 17248886993) (lf 792723697592205320) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182981046450943836164) (lf 1116987273641295883) (lf 7010501426313609642016) (lf 10182981046450943836164)) (node (lf 12953460911) (lf 9371756731943835041836) (lf 12953460911) (lf 12953460911)) (node (lf 1712273) (lf 9150620994035402981440) (lf 1712273) (lf 1712273)) (node (lf 140753864720572) (lf 1044957166320730120) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 103914386186389) (lf 105557948628999) (lf 999900283486847014) (lf 103914386186389)) (node (lf 12953526455) (lf 9150620983040286703660) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 8191120057635816423436) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3342673) (lf 936849887495585812) (lf 1335431)) (node (lf 55528894275619) (lf 1117015861950873696) (lf 8560226103384309628990) (lf 55528894275619)) (node (lf 6644342851) (lf 8486367065097252634678) (lf 6644342851) (lf 6644342851)) (node (lf 61029942616103) (lf 693635708220506120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 123154362793995) (lf 8191237156723686408214) (lf 647215)) (node (lf 26941055131661) (lf 864776896133988380) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 139646433148986) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 1044926379994693640) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 1008905281637974068) (lf 7674638256163890004000) (lf 117110136283269)) (node (lf 3959840787) (lf 981879282807029804) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 1026940568519524424) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249067201) (lf 8191020978444014092300) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228128799) (lf 116553870278663) (lf 8560181054193896308774) (lf 4228128799)) (node (lf 1414164371814629418) (lf 981883680853540916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 9372063007504822370404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 8191210129628363997196) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8191264177221939052564) (lf 4630618117)) (node (lf 15369412773) (lf 1144040758250029158) (lf 8560289163674697580624) (lf 15369412773)) (node (lf 55530236715075) (lf 1008906378532274230) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076843046387410583718) (lf 738672804676943880) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581133446) (lf 981870489734168604) (lf 7231844337501482516506) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 981870486714236956) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362766885004) (lf 105558888218688) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147495) (lf 104465953177608) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515671) (lf 954863185621057590) (lf 7674737335355692335136) (lf 1515671)) (node (lf 9002857885867424759956) (lf 94563771940908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1035944469373567060) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 139646433034247) (lf 8560181056392919564330) (lf 14966579351)) (node (lf 35738356211743) (lf 981883680853655604) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144036915530023070) (lf 1103463281961631756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326251) (lf 6051207677487115059220) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1368199) (lf 3162479) (lf 7010483406417541988374) (lf 1368199)) (node (lf 12282290339) (lf 6715425576528734748700) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 9371972910223507357750) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016101) (lf 909811792090447880) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013707411) (lf 94561892663307) (lf 7231916395095520575514) (lf 12013707411)) (node (lf 7449468967) (lf 9150611967044938924060) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1026926274868330560) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 909834881834975240) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615114) (lf 116553870163975) (lf 1044936279626416164) (lf 981871590655615114)) (node (lf 101717107859607) (lf 1026915279752052780) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 1008926169741606998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 8560009903114404757516) (lf 3293453) (lf 3293453))) (node (node (lf 12953329823) (lf 119855827861590) (lf 882809992917844030) (lf 12953329823)) (node (lf 1144019871287656622) (lf 1144013269855027252) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9445746397716005126304) (lf 1103489671985922086) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522871) (lf 6493974571253223391252) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3424585) (lf 8560036929110215540756) (lf 286731)) (node (lf 6644097059) (lf 1117012563415990362) (lf 114361558220880) (lf 6644097059)) (node (lf 106115557105825) (lf 981884780365168694) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 747674506507681800) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537279629) (lf 3187075) (lf 7674638250666331865110) (lf 10537279629)) (node (lf 127555698213028) (lf 9150404801462079504412) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120437257) (lf 139646433034298) (lf 44535120437257) (lf 44535120437257)) (node (lf 17181769936) (lf 891802890870751240) (lf 17181769936) (lf 17181769936))) (node (node (lf 14295408787) (lf 819754091852234763) (lf 8560027928508030550048) (lf 14295408787)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 981901273039798344) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 5682263784414951669772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506840682637) (lf 954868683447631936) (lf 7305766428382346068006) (lf 121506840682637)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 9371972930014716657754) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 7305703363693911605260) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3473749) (lf 7305793440084505690132) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1035953267681312868) (lf 7453376426261984362564) (lf 10773348923200854310916)) (node (lf 6644392003) (lf 100061330079798) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798918) (lf 792714901499052040) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 810733698323546123) (lf 8191246163922941165590) (lf 1302673)) (node (lf 3020251149) (lf 9150449837458353291292) (lf 3020251149) (lf 3020251149)) (node (lf 14698504387) (lf 1144034160575987770) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 891806189405683720) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 1026919677798285323) (lf 936849888300892192) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1116987273641410604) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1026943867054456904) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105569) (lf 6051207673089068548108) (lf 2105569) (lf 2105569))) (node (node (lf 6375596059) (lf 5771952139) (lf 909818391576526886) (lf 6375596059)) (node (lf 12953559221) (lf 1116991671687921716) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 134700240912392) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 7453376395475658784780) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 8560226080294565445652) (lf 11074117765)) (node (lf 125906229436549) (lf 6715389547731715719196) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 1144014369366655030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 101165136265224) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 1008892084880637963) (lf 6272640667264605274138) (lf 11879587985)) (node (lf 846773498580123788) (lf 1116978477548617756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1035933474257174592) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 114361557975048) (lf 8523800663) (lf 8523800663))) (node (node (lf 101165808402580) (lf 1026920777309929483) (lf 8560226086891635212320) (lf 101165808402580)) (node (lf 1499191) (lf 1035922479140896812) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 8412697198885266473044) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 981901276059746388) (lf 891813893100847152) (lf 35736342749213)) (node (lf 69823216705591) (lf 1144013269854912564) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818464) (lf 1103496267310956556) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211569) (lf 7231799298206673846292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989884648439812) (lf 3309935) (lf 8191075027137100775446) (lf 1188989884648439812)) (node (lf 15503646887) (lf 7822230220953321111580) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 105557948629050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 738678302235164680) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161207443) (lf 864785695783780396) (lf 909828290133966874) (lf 14161207443)) (node (lf 12819243183) (lf 9372062967922403770396) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8265123235300205346880) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 107759522054152) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143888236565) (lf 123151745236999) (lf 8560226089090658467876) (lf 18143888236565)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1144034160575987798) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 12953329821) (lf 123151745466379) (lf 1044939579503476798) (lf 12953329821)) (node (lf 1144019320927797406) (lf 9150566944242804670516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 1103489672657010736) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 7453205263087864905748) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 7231916391796985692180) (lf 548899)) (node (lf 12013838499) (lf 1144034160575987723) (lf 7674728344649111994430) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 1116992771199549494) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 882782497342062600) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11610988677) (lf 3383707) (lf 999900282413105174) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 954848888547131420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532526851584983048) (lf 1035944469373550650) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 140753059315888) (lf 792724797103849480) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10537312389) (lf 98960878764043) (lf 7305658338692754096160) (lf 10537312389)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1144030862041055304) (lf 6107586627) (lf 6107586627)) (node (lf 140754603131102) (lf 6272559594774731063308) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 8117288054694580748428) (lf 1008911878707740736) (lf 7453367402570055188518) (lf 8117288054694580748428)) (node (lf 1515701) (lf 8264961099116549947444) (lf 1515701) (lf 1515701)) (node (lf 53332690034767) (lf 8486529217773582450784) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 891813890684928012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 1117018060974129252) (lf 8560226106682844512324) (lf 15369281699)) (node (lf 15235326147) (lf 1116992771199664182) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 891794094777597960) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433739) (lf 85766739034119) (lf 8560226081394077073430) (lf 1433739)) (node (lf 11068262641749675245580) (lf 981870486714122268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832722117) (lf 1144037459110920250) (lf 14832722117) (lf 14832722117)) (node (lf 1728691) (lf 855780690384781320) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1116991672695062580) (lf 8191210140623480274976) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 864785692227010604) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295802005) (lf 1117018059967332424) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 7305586270103599759372) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 125353386082376) (lf 8560289140584953397286) (lf 10805829787)) (node (lf 12685058205) (lf 864790090273521716) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862815) (lf 134701985955848) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 8560199054298754662412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 7010456384819777716246) (lf 13221798021)) (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369674949) (lf 9150566945342316298294) (lf 15369674949) (lf 15369674949)) (node (lf 1621353597059760200) (lf 936831191234035720) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 1026906486276390940) (lf 7674593216869081333786) (lf 1204243)) (node (lf 3288719403) (lf 8486484144393913319452) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8043735284817523802176) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 882809985133166600) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 1116992772206690358) (lf 7305676355290286866468) (lf 85231410240267290920763402)) (node (lf 11437260579116744491030) (lf 8043735273822407524396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2040033) (lf 8486511196778003169364) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 1297071879269629980) (lf 1008922871206674443) (lf 7453367408067613327408) (lf 1297071879269629980)) (node (lf 106115691372719) (lf 8412670159695316156468) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 1103492969312894996) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 8559964871516177481748) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3391859) (lf 7674584207470803320854) (lf 221195)) (node (lf 12416508069) (lf 8412526031313100505116) (lf 12416508069) (lf 12416508069)) (node (lf 113263053914246) (lf 1008911876090232890) (lf 113263053914246) (lf 113263053914246)) (node (lf 15168258218) (lf 855771894291628040) (lf 15168258218) (lf 15168258218))) (node (node (lf 1220629) (lf 954857684640038923) (lf 8191210137324945391642) (lf 1220629)) (node (lf 1450033) (lf 810742495758942252) (lf 1450033) (lf 1450033)) (node (lf 184723389923400) (lf 9371927879724791709760) (lf 184723389923400) (lf 184723389923400)) (node (lf 17249018041) (lf 1044943972181000200) (lf 17249018041) (lf 17249018041))) (node (node (lf 1279039888305635348) (lf 125351036928007) (lf 7231916401692590342182) (lf 1279039888305635348)) (node (lf 9076653869361651925158) (lf 9371927868729675431980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 1035953265466703958) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 7674593209172499939340) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454621) (lf 126450683002891) (lf 1044942878038360132) (lf 123708011454621)) (node (lf 175926223028256) (lf 9150593965840568942644) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892579) (lf 134704134553680) (lf 1892579) (lf 1892579)) (node (lf 3408193) (lf 720657311621971988) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 792714905660030996) (lf 1204357)) (node (lf 15235113123) (lf 1026943867054456843) (lf 8191246185913173721150) (lf 15235113123)) (node (lf 9445602263833815416992) (lf 864791189785149494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099004218327990436) (lf 999876089398525960) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 3539327) (lf 8191210135125922136086) (lf 385035)) (node (lf 11745452195) (lf 1026906483658801180) (lf 11745452195) (lf 11745452195)) (node (lf 1486230763019452426) (lf 123151745466426) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811091) (lf 891803990382395400) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 98961818288139) (lf 7305676353091263610912) (lf 14295408773)) (node (lf 3557187603) (lf 864785690750566444) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 126450683002952) (lf 14698569923) (lf 14698569923)) (node (lf 140204243140798) (lf 7231790286609372577804) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8117414157133615890572) (lf 1035933476472012864) (lf 882796793812254758) (lf 8117414157133615890572)) (node (lf 16711688377) (lf 864790088797077556) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 9371981940512506298464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 1044936278015803404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 8191246162823429537812) (lf 2483101701)) (node (lf 12148121765) (lf 1144039659006836836) (lf 8191291226307494019142) (lf 12148121765)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1044916484389896200) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 954848888546885643) (lf 6125039693076896153626) (lf 1695879)) (node (lf 103915460059301) (lf 1116978477548503068) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027366541) (lf 1117019159478976570) (lf 14027366541) (lf 14027366541)) (node (lf 2007253) (lf 936845484885409800) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 1144013269854748683) (lf 7674728328156437577760) (lf 819742003734659206)) (node (lf 169328347742228) (lf 8486367059599694495788) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 1144050653250650184) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 8559964867118130970636) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 126450682888203) (lf 999900283755282474) (lf 10671579287)) (node (lf 35738356244535) (lf 8486367063997741006900) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 134703730999304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8560289126291302236172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3228009) (lf 8191048005539336503318) (lf 188423)) (node (lf 10847144912192639614982) (lf 8412490002516081475612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 720660604922314760) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 1116978477548142603) (lf 7674611231267590848538) (lf 1812127763)) (node (lf 3154468903) (lf 8486511165991677591580) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 999903577189629960) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407060603027) (lf 105557411708939) (lf 7674638258362913259556) (lf 120407060603027)) (node (lf 11437512784544503480342) (lf 9150539918246993887276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 9371972926716181774420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7231844329804901122060) (lf 3178765) (lf 3178765))) (node (node (lf 1297089473536073756) (lf 1035944471588290644) (lf 882802291370393648) (lf 1297089473536073756)) (node (lf 140200686117023) (lf 1008905279020646452) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305041) (lf 1103489671583268896) (lf 15101305041) (lf 15101305041)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1269899) (lf 3252619) (lf 7305658333195195957270) (lf 1269899)) (node (lf 15637880999) (lf 819740897981153308) (lf 15637880999) (lf 15637880999)) (node (lf 1035941177349128326) (lf 1144019866924613690) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 936836688792256520) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509573) (lf 1008900880973791243) (lf 8191246166121964421146) (lf 46731190509573)) (node (lf 1369129474381430828) (lf 8264952087519248678956) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1712335) (lf 9371954901322555981888) (lf 1712335) (lf 1712335)) (node (lf 2105565) (lf 1044946171204288520) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397525) (lf 126450682773515) (lf 882806693175001126) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1144040757645852758) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 8265006124671624773776) (lf 139646433148939) (lf 999907981276201030) (lf 8265006124671624773776)) (node (lf 106115691421873) (lf 9371972909123995729972) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 1103496271203270726) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 7305658332095684329492) (lf 548869)) (node (lf 6644080675) (lf 1026940568519524363) (lf 111063023337546) (lf 6644080675)) (node (lf 141300197744817) (lf 100060390441014) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 675616911396012040) (lf 7047258181) (lf 7047258181))) (node (node (lf 1206980094170578948) (lf 3473785) (lf 828759098526138390) (lf 1206980094170578948)) (node (lf 101166882275492) (lf 8264961085922410414108) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 125351037042746) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248886961) (lf 101166075904008) (lf 17248886961) (lf 17248886961))) (node (node (lf 10182981059645083369476) (lf 1116987274916986924) (lf 7231862355198526914592) (lf 10182981059645083369476)) (node (lf 12953460909) (lf 819749694074175532) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 9371981922920320254016) (lf 15101206673) (lf 15101206673)) (node (lf 2089087) (lf 122053173428232) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186381) (lf 105562176553024) (lf 1044936279760633894) (lf 103914386186381)) (node (lf 12953526455) (lf 9371981911925203976236) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 9371954915616207143002) (lf 1843421) (lf 1843421)) (node (lf 3326231) (lf 765688909849247756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1044936278552674324) (lf 1597575)) (node (lf 29140078338053) (lf 1117015860944044043) (lf 8560289153779092930622) (lf 29140078338053)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 720657306387382280) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961593105864873558022) (lf 126452897726475) (lf 8560172038198548529174) (lf 9961593105864873558022)) (node (lf 3288703019) (lf 8043645193033766928412) (lf 3288703019) (lf 3288703019)) (node (lf 1663171) (lf 1008926169741606970) (lf 1663171) (lf 1663171)) (node (lf 2007267) (lf 91266847391752) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 1008905279020367883) (lf 8560081971703559094304) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1008900880973905964) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647172) (lf 1035947767908483144) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105593) (lf 8559955859918876213260) (lf 2105593) (lf 2105593))) (node (node (lf 6375612447) (lf 116557292929096) (lf 891803993067012134) (lf 6375612447)) (node (lf 1414164371814629402) (lf 1008905279020417076) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418639) (lf 9372063008604333998182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293473) (lf 8560145011103226118156) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 8560199058696801173524) (lf 2483200005)) (node (lf 15369281669) (lf 1144040757645852683) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 1026920777310191670) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108013067185733798) (lf 747680004065902600) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10805715085) (lf 981870486713761803) (lf 7305631313796454940698) (lf 10805715085)) (node (lf 103915460010125) (lf 1008892084881113116) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960239353996) (lf 981890277923422272) (lf 120960239353996) (lf 120960239353996)) (node (lf 8121147479) (lf 107764488110088) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319061) (lf 100064618528822) (lf 8191246169420499304480) (lf 1319061)) (node (lf 9002839869819446395028) (lf 981879282807144492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1117009263874195540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 7010456379322219577356) (lf 3326211) (lf 3326211))) (node (node (lf 14966841503) (lf 139647037456456) (lf 891806192090267690) (lf 14966841503)) (node (lf 69823350956087) (lf 1008905279020531764) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 134702523580428) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 6124994653782087483412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3211631) (lf 7231844335302459260950) (lf 1630343)) (node (lf 15503515811) (lf 810733698726395932) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908965) (lf 936833390257324040) (lf 1908965) (lf 1908965))) (node (node (lf 14161191059) (lf 94567328596012) (lf 7305703371390492999706) (lf 14161191059)) (node (lf 7449600047) (lf 9371972895929856196636) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1035933474257289280) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 936856480001851400) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981870491076804746) (lf 116553870163979) (lf 7674701308757696561188) (lf 981870491076804746)) (node (lf 135802102669479) (lf 1035922479141011500) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 1026940568519524438) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 6125057699778824273932) (lf 3326221) (lf 3326221))) (node (node (lf 15100813471) (lf 119852807929867) (lf 891817192172601406) (lf 15100813471)) (node (lf 1144019871287656606) (lf 8265123228703135580212) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7010483405318030360596) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 747678909386244116) (lf 548875)) (node (lf 3422904355) (lf 1117012562409111563) (lf 1044957171689521246) (lf 3422904355)) (node (lf 141300197695665) (lf 1008906378532044854) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134550210374361710628) (lf 765688905285599240) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11611021453) (lf 3219847) (lf 882806692101259286) (lf 11611021453)) (node (lf 127555698294950) (lf 9371765730346996776988) (lf 127555698294950) (lf 127555698294950)) (node (lf 57729259970569) (lf 981901273039798330) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181769904) (lf 909817289648668680) (lf 17181769904) (lf 17181769904))) (node (node (lf 99516339626131) (lf 98959939239947) (lf 6494001599448057430048) (lf 99516339626131)) (node (lf 1581233) (lf 819749695953223724) (lf 1581233) (lf 1581233)) (node (lf 6107619411) (lf 1008922871206674504) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 5903624713299868942348) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 103914386137229) (lf 105558888153099) (lf 8191210143922015158310) (lf 103914386137229)) (node (lf 12953526453) (lf 819754093060210740) (lf 12953526453) (lf 12953526453)) (node (lf 1810589) (lf 9150621008329054142554) (lf 1810589) (lf 1810589)) (node (lf 3277083) (lf 7674638245168773726220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7453367392674450538516) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1035953265466703883) (lf 8191246189211708604484) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 981884780365283382) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 101165002031112) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433745) (lf 819740897712504843) (lf 8560181045397803286550) (lf 1433745)) (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415749) (lf 1026943867054456890) (lf 14027415749) (lf 14027415749)) (node (lf 2023603) (lf 909820588183601160) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 1026919680415924276) (lf 999900283084193824) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1144008871808286764) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 1035951066443415624) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105537) (lf 6124994649384040972300) (lf 2105537) (lf 2105537))) (node (node (lf 4228112407) (lf 119852807815179) (lf 8191291208715307974694) (lf 4228112407)) (node (lf 12953559213) (lf 1144013269854797876) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 134700509380616) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 8191246158425383026700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 936830093736149012) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 774704901707366428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295802051) (lf 8265123229802647207990) (lf 14295802051) (lf 14295802051)) (node (lf 57731273498697) (lf 882787994900283400) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027071633) (lf 1026906483658555399) (lf 828753601236353050) (lf 14027071633)) (node (lf 846771849111306380) (lf 1144000075715493916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 1116998268757803072) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 122058139484168) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1026920779927552054) (lf 828753601907441700) (lf 1269787)) (node (lf 30239992635415) (lf 1116987273641525292) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950549) (lf 9150566961834990714964) (lf 16711950549) (lf 16711950549)) (node (lf 3383707) (lf 8559982881516640485388) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793629) (lf 981901273039798283) (lf 936849889374634032) (lf 53328528793629)) (node (lf 69823216705583) (lf 954862082821095476) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457250336) (lf 1103509461450686476) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 7305586274501646270484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145140366778374) (lf 3342703) (lf 8560009908611962896406) (lf 145140366778374)) (node (lf 127005875298467) (lf 810733700605444124) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 954868679756480570) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1851594) (lf 747685501624123400) (lf 1851594) (lf 1851594))) (node (node (lf 12013756563) (lf 94562832187399) (lf 936849887898239002) (lf 12013756563)) (node (lf 11745452199) (lf 6715425585324827770924) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 8412697187890150195264) (lf 1712209) (lf 1712209)) (node (lf 16712130793) (lf 909835981346619400) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888236557) (lf 123154362794042) (lf 828755801064947750) (lf 18143888236557)) (node (lf 135802505322663) (lf 8412697176895033917484) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1026943867054456918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7231871351402665394188) (lf 3260687) (lf 3260687))) (node (node (lf 15100813469) (lf 125353654517846) (lf 891820490707484740) (lf 15100813469)) (node (lf 1581121) (lf 9371927873127721943092) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 134702926594110) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 7305703368091958116372) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1144034161448697946) (lf 8191237178713918963774) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 1144014369366425654) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474179749) (lf 891789696731021320) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11611119757) (lf 3408255) (lf 1044936278686892054) (lf 11611119757)) (node (lf 10994520702000933650442) (lf 85767678803996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12101532530700077023240) (lf 1117009263874179130) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 974947) (lf 101166210138120) (lf 974947) (lf 974947))) (node (node (lf 12147990677) (lf 954862086109429812) (lf 7674593220167616217120) (lf 12147990677)) (node (lf 3691421747) (lf 8486322023603420708908) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 119852807929928) (lf 14698586323) (lf 14698586323)) (node (lf 140754603131070) (lf 6493920523659648335884) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 8117414157133615939732) (lf 1008911876090232843) (lf 7674728331454972461094) (lf 8117414157133615939732)) (node (lf 16711622837) (lf 8412535051706494795828) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 909828289194442764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3424599) (lf 882786898207604756) (lf 1089541)) (node (lf 99517413499043) (lf 1117018059967332363) (lf 8560289157077627813956) (lf 99517413499043)) (node (lf 13624729795) (lf 1144014369366540342) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 909808493555515400) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695883) (lf 85770967253020) (lf 8560289131788860375062) (lf 1695883)) (node (lf 97318390292645) (lf 1008892084880998428) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624713357) (lf 1035953265466703930) (lf 13624713357) (lf 13624713357)) (node (lf 1108019663920054450) (lf 882802288551657480) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671546515) (lf 1116991671687872523) (lf 8560145022098342395936) (lf 10671546515)) (node (lf 169328347856932) (lf 8043645201829859950636) (lf 169328347856932) (lf 169328347856932)) (node (lf 9003002017000365523092) (lf 1144039658134208584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 125351037042699) (lf 828759099868315690) (lf 10805829783)) (node (lf 12684992669) (lf 8043645206227906461748) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612367) (lf 16443179016) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 909804097925365772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696851353733) (lf 3391845) (lf 7231817313704694988822) (lf 882795696851353733)) (node (lf 56628540203047) (lf 774704903586414620) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295801989) (lf 9371927874227233570870) (lf 14295801989) (lf 14295801989)) (node (lf 1621361843598295112) (lf 999881586956746760) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1543675923) (lf 1035913685262712860) (lf 828755800259641370) (lf 1543675923)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 891817184522125320) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516683) (lf 828759099465662500) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833492) (lf 9150593983432754987092) (lf 16644833492) (lf 16644833492)) (node (lf 3260681) (lf 6493974566855176880140) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455674396) (lf 1008922874092453972) (lf 7674728336952530599984) (lf 1297089471455674396)) (node (lf 106115691372703) (lf 9150539922645040398388) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821471) (lf 1103489670912180246) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 675621315348185108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 352267) (lf 3424627) (lf 8191093041535610290198) (lf 352267)) (node (lf 15637733541) (lf 8486313007608072929308) (lf 15637733541) (lf 15637733541)) (node (lf 1035941177349128326) (lf 1026926274868150330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 827437) (lf 882793492458504200) (lf 827437) (lf 827437))) (node (node (lf 29139004465171) (lf 981879282806915079) (lf 7305793443383040573466) (lf 29139004465171)) (node (lf 35737416622125) (lf 7822230229749414133804) (lf 35737416622125) (lf 35737416622125)) (node (lf 184724396580942) (lf 8412724209487914467392) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712016057) (lf 108859033698312) (lf 16712016057) (lf 16712016057))) (node (node (lf 1279039888305635340) (lf 125351036928011) (lf 7305703377987562766374) (lf 1279039888305635340)) (node (lf 9076653869361651925142) (lf 8412724198492798189612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 1117018059967332438) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 8191102043237306908684) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 136348502523990) (lf 107764488454212) (lf 15100813457)) (node (lf 1441187619047604256) (lf 9371954894725486215220) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 16443179118) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 6125057704176870785044) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 882806691967041556) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1026943869671735392) (lf 8560181067388035842110) (lf 8338730055520019054755)) (node (lf 1597507) (lf 8043645207327418089526) (lf 1597507) (lf 1597507)) (node (lf 1099005867796758692) (lf 1044912086343319560) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 647179) (lf 100064618266635) (lf 7305793441184017317910) (lf 647179)) (node (lf 783720904639398026) (lf 1116978477548388380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175256455500754599946) (lf 125351037157434) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 909818389160312840) (lf 811059) (lf 811059))) (node (node (lf 14295670933) (lf 981883683873701940) (lf 8560054950105794822176) (lf 14295670933)) (node (lf 3959873587) (lf 94562832302124) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 136347495612488) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 7305577262904345001996) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 7453376409769309945894) (lf 1302559)) (node (lf 16711688377) (lf 98960878813236) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 9372063005305799114848) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 101164465897484) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 11611185285) (lf 1117019160485757030) (lf 8560289158177139441734) (lf 11611185285)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963206) (lf 81371242594312) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1433759) (lf 85770967367708) (lf 6272613645666841002010) (lf 1433759)) (node (lf 95119232770189) (lf 1144000075715379228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832771213) (lf 1144040757645852730) (lf 14832771213) (lf 14832771213)) (node (lf 2007221) (lf 999895880608120840) (lf 2007221) (lf 2007221))) (node (node (lf 10805764245) (lf 100059450884107) (lf 8560172043696106668064) (lf 10805764245)) (node (lf 103915996995733) (lf 9150449846254446313516) (lf 103915996995733) (lf 103915996995733)) (node (lf 65427317907527) (lf 981901273039814740) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 675616917301673996) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 136348502523976) (lf 1044936280029069354) (lf 12819095707)) (node (lf 35738356244527) (lf 9150449850652492824628) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621479582) (lf 134704133701640) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 999876090472939532) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3309929) (lf 6051252714582900473878) (lf 319495)) (node (lf 10847144912193109417990) (lf 8486276978811053899804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 9371954895824997842998) (lf 47833655337027) (lf 47833655337027)) (node (lf 16712016103) (lf 101165404733448) (lf 16712016103) (lf 16712016103))) (node (node (lf 5570224147) (lf 1116978478823964700) (lf 8191120065332397817882) (lf 5570224147)) (node (lf 4228243499) (lf 9150593952646429409308) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 9371900858127027437632) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 1044939574134423560) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194820755) (lf 9060286522) (lf 891813892295540772) (lf 120407194820755)) (node (lf 101717107957927) (lf 9371900847131911159852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 9150621005030519259220) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 10805829789) (lf 1035944469373550603) (lf 7453376415266868084784) (lf 10805829789)) (node (lf 140200551833775) (lf 1026919677798563892) (lf 140200551833775) (lf 140200551833775)) (node (lf 17248821457) (lf 134702523777060) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1400971) (lf 3375481) (lf 7674593214670058078230) (lf 1400971)) (node (lf 12416589989) (lf 7084369465202851627036) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 116553870278714) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 999887084514967560) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 46732801187861) (lf 1008900883859898412) (lf 8560181047596826542106) (lf 46732801187861)) (node (lf 167130062790702) (lf 8412526040109193527340) (lf 167130062790702) (lf 167130062790702)) (node (lf 15101206735) (lf 8486529200181396406336) (lf 15101206735) (lf 15101206735)) (node (lf 2105533) (lf 111058056986632) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397517) (lf 126453166161978) (lf 891813892429758502) (lf 88521223397517)) (node (lf 106115288719541) (lf 8486529189186280128556) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 1144050653250650198) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 7010528436916257636364) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 1008926172358901850) (lf 1044943977549987910) (lf 1335331)) (node (lf 106115691421857) (lf 9150620987438333214772) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1103509465343000646) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 8191093040436098662420) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc05353df80b604ba939c5c924e54f769c18822900b122402d8804a7b71da405353d985420bea9ebd32304b521d644888750d451d963b287b6a7a7016c9e953d5a7061f3a037c05b00dd4f4e01e8068a7a30b5c99953cf80b64cfa9ccc05b27314f361f882fea6af172427c533380b64d5c42287b704b200440029332a6af016c3ac878526ad4d269a4825ea7971e043c6449b802e029c24d87368f8721143e1480b8fe2202a9a2d345014d1dae3b580a6a4e7029c27c92730ed14f269db83f8a78f4e140ea53c5a7061d829e1c50f0b2615829e0c5931b314efe1e183f2a77b225c3f4c8910fd14eee02d81a303aa04b43c087a2a77321ac3e04765908a1d929b5c07b01920b0c9b553b791061fda9dac8450e854c76053931d00d51d2e3a5882ea7674a742e653b18d861ba29d7c897107b224441e52cf8f021efa3f3d2cf0fcd220e4428882a75b1dc405353ab9072214c44d4829912220a29d4c31906714e9e1c48374a74b0fcc96ed2dd0fcd4e8e97d8336a7431404349539f8d9a1674387539d86320cda9cdc1bf07d94e66247803f00d94e5e3ee87fd272b222c92b5393861e10529c8c337271f1f743fe888b0dd54e3618f83cd074d224e44a889325fd1dde3bb888f0ea54e2e18c83a70fce225443f86e8a63702b4059931aa6ff0c649bf47b580be1dbc3da80a70cf609823dec295014e126c3de5389911a1eea9c3c1c701891ece43e87b2a70b1e8c9c1c87d0ea94dce02f9372a7030174053934b02691cd605387690e6a1f2c17f537f866e4b141d3537d912a1f9a39ec7b30e7a4dee434867ea6f30a9c14a5377866e4d4e97d86e88ebf4d4c3af53758f7a4d4e9a982faa6e700ec034537186324bf697e86e8a6df223c3af536d8cd61a3a9b5c04d01314da63d8888f0f794d269a487b2a6cf07d420e535d80be4d729b2c1a102de4d8e0538087268b1da4446875c8f5f0abc17d47458f5e1edc39a87450ea220249a2476d8eda029a402c0a70ed21db439a873d0ea220149a2d34500d94d8643e8804a6bf13ac2e2535d8412096a9adc4270a8211c29acc0a70ed21cd43e582faa6af01a4001812ca6ab1d7c9a9c88f0f994d46040934f89c603129a6d34b014d4d1e9a380a68f0321f43c0534b8f024d2643e876ca68f1dbc945812c8fa31d143e85345800e11b29a1c2770d1d1df6446877ca66b017499a534180ba00f499fc069267b029c98ed31d0ea14cbe435878e90334cbc3d74801835204b23c5c88d0f5d1d06447878a8e732234400449b911e1daa004c1570f161e3c39c87410ed62064053800909354cee20283e8a6731e3c4358818a66f1e7c0eb5327a64e1dc20b2c07d02c94cd606e80a70ed21dac3b687350e721cf43cf878b0f02075c0ab8593025d1e0e3c1886b0f694cce096806926631df4997c88d0ea14cb63d0932b911e1dda994c30f08394c9e12c93258e8a1eda991c7b7014e1d143b8416980fa05a2990c20904b105a60748168a63f0be405387cb263b22343b4531b8096026298cc5910bc94c5e92f86e6a62b13bc261526380fa05a21f3c6c324c50f961f380bf07c91f9639087168e9b1d343f252c5a58a1f9a954c3b10b1e4aa2989c529262320bc375874b8e962222987c74f25a14c3636192ff0e9f1d3c449530b861e1cbc34a5309874e1a842b05307811a132a982c6c50ca21b9a981c15302e94c0641783190e961f6c19c52ff8d861c3a95bd2b70fcd4bf619c92fb91021f5644887d4a5f3220437552eb8d7e4baa3a4c8830e921fdc1f9474f8e9e21fc37552f785ea0fca97ac73525e7207c27a52f18a1614a2977c3b50e094bb636884670a8d4bae1938344a5d3071c1f480c30b854b9e07a8338a5cb1ae4393866b0df14b8e3508338a5c31b0c37552df83a6173296ec74f0fe54b6e2e6850b109a4b664158528a5af164496687f90e9621442e652d590a21d2c3fc83f4a5a714342b052d18d9e1c3a967c74f0fe60fd23efc8950fbd4b360e983f4a59704640cb52c98a1e15823ebc7d707ea1d243fb52c791264b1644a87d2a5870c5c19c52c18b021c1243bc8770d454afe282869290572214415483b907622543ca52bd8dae1c5a95dc8272573225441d52b7912a21fa95ac7490fc60d62959c5610d4620fc4428876a563151c957c8271067225441952ad910a1f5a955c313060a0312954c1f1011a0662935c6a724d54a9e1d88704a54b0bc414f52a38b0212a426152a18dce4a7e2e5929d9106221442646198d76186294dc71f0df14a6636783c706ad4a5e2858526a52b084c15e829ea5271afc1c783ad06854a4617d87af111a1f2a947c725251b0ebc382447580ce11d2945c86b0f054a2631886350d6d4a1e05b80bd00694a1610a82170d6d4a0e03384e908e94a0636b85baa4ff161c263527d89ce49ee0dd85bca4f3133c27b52778b0e132a93ac0ab017207f2939c88d103d49c635f82450c3d16fe272847780ce10bc23b45bb8b7e03042dd424d89ca11d211dc24d047600d2937c58f076e1c12936c6a924d70ec4934c58f0e09499e10c829e90af224442b52658b0e1c12931c6e924c31c3492fc87f24bb2254449525b8d8e1baa92cc0f102c5495e36486eaa4ab146428d8034a4a71bac34d8336a4a30c7c1de83a4a49f48a490e862b231d493610c82ef04e1492e2c992498a1e157a923c4670925) (ReplayFast.packedGroup 6 0x3412d50f580f2136c429505d80f6031c06250558b0215e23d0c42f08e906b60ea87a1010906ae0d581a9035906ae0d59055036243d20d5c1af035606cc82e545d819e51720d6c1ad03564272a52c4270912525a0f9c4ed036a52442b781f30b79502e0dd80cf2815528e3be875ca94305cc042549f8bea19baa4ec04526ad526e2c4819ca93300fc241949788da525697a806a9f6f3edc3158faca92706f40748160a92315bc92c548f8c4619faa46c0850f42075aa45c0ef02c101a61f881a500d152260d783510259521e0b0816501e215ca993c07500be0b8c0d59326a90b062c38247c98bfa1f22a41c58d0e0910ee21d84390d6d52061da8342a8ff161c26148199032096a208c35101ae4c843c1812c881b10442068704a8fb139423e547b8b6651e63918714a8ef14342af547584024f4c40c8258a8e70c9c1a1520789aa481aa38c4d310a5102e2058704a8df00e4246946d80d64f14043546b88020f8a99bc77d266d51a62f78618a8cf18ac39ec73d26b95196435867ea8570b74104807700be1db43d9942aa8c71d74043541380c6504aa30c68b0e09517e01c9400a8bb176c0fe545b838e0f8aa2cc58b0e09515e1db82cea81b0bb40e3940c8f5b080c14a87ad045951562fa8674a8a71084235545183ae513e04387a1a6de1e82a26d3db08b50dc61b8836b0d6d512e16b86250cfd5126276847aa88f1de43b05445a70a075aa21c319074951069ce92c5074950fe3ba879f02060754a1ec3370faa1fd41f9543b825e4a2c39f54398d0a1c12a1bc75126e550d61638704a5234a4412d54338a8204d2a18c853266d50be0b58126a79704bc9e58156a85b071c2de542b84b250a61a683e2a84f4a141275425a70601aaa11c853277150860c58098a6eb0b549ba541f8c2e116aa0ec83910c5506e06e81a10ec21d8c3c087a5025a07541a6941787de0f8aa07c08528134fbc3b053fda70601ba9f7d38328014fb630b93e7885e116a9f2d33128014f7e2c381fca7b710d421986b6a7af0a8404c53d1a8024cc440053cd89aa13d29e3c7df0fa54e2e16a82a304064dd69ba82948f5b1eb43df535b90a2172a1bdc0390ebe02121b9c3730d5e0dea99ac1ad2669002603c8008a6af01cca04534980be4f5a9a0c05f26912256364938a8f6b0b943da489180f24f9a3a2c0610e89223e0d19340911b134c9ab488585b24f3243ec07927f921ee17193ee90f313649ad48778346505a439c067281d21c60d193de90df068c9e8486d89a24f92432c07327d901ae02d806a82ab01d40aa425980be0962044c07301110a5603b829482af01d40ab446d80c211b2042c0730109127603c849c88d70184235447180c211c2237c06108dd097602f825c84c3017c130425f80be097a09ac05d026904be02e812e82630174098413380ba04ca096c05d0259021e0398086852f01dc14b449f80f2127a42ec88510ed20de4428836901b221440647e3910a1f8a3e3c8910f8d1e5e44887968e7721f439d485b90fa21723d6c87d0f591de643e877890a722349ed4733911a1cca409c88d10c91ff644688128ff71ff43fd47ef8ffa1fba3eec7fd0fb91e763fe879c90a3214c428484190a6210241cc853107120be429882e9023214c408479b90a61e6a42cc87110b5203e438880e8e8f22543a347f1912a216233cc7f10cf121ae3f8886e90c31fc443048478fe2211a412c7f110492116422886c90bf211442f47a590d61e9239bc88f0e6d1ffe44787fe8f57223c3d546a390f61a8a431c8790d451d1e43986a28cf3218c33c40178e8e005a3a1c743002d1cfe39f80168e771cec00b47378e6e005a399c733002d01a602d8068a643017c990480181ba017440047d983421f62952c07f25494a6e35c929aa52b01fc94a424d80ce093230dc6bb0c350d1e35f834686931afc1a4427180ca09c214fc07f053d499e03f9266827b018c09e409980f6026230fc6bb0c3d187635d861c8a6f1af429b43458d7e0d121a5c6bf06950d0e35f83428df31ae437c525980fa49620b1c07d02c5058603e816082cf01f40b3447980ce11e223dc06708f54a0e21b9282a49b019492647bb841201d416b87bb26e501a69e380688fb301d406c816d02a91f262fd80348eab1d5443e87cf05fd06563ec88710f91064e0ca870303254de61d982c8a4fb176c93e47bb8ea222343dd9378a773207c27b447d80ce11f23c7c7210e35106e9dc878e8827106c37f8412a83316745b0481d8fe220723c4c88d0f114c8e9918260a76b09643dbc017276a1edaa0bc0d70259505603e81c12819504e0db80c4a82304e4079425b80be096a3b7c4e70d25029e3b780a6a81f034427280c4a81b0344a05c4e7018950269a28088952329f41e38a908ef721ac3bd540786a24d1a97ac7390ea11da605392f50ed1501618180c4a807000ca00c05b00d14ffe1509358a7fb109c24f5349a692029a990c2dd264120564478814a7f701fc17480c480db016c0538769111a1d44036800527ad4fe618680c4a7c3016c9f0534b814e4d2c09753e1a7c211aa9fbc06505d603129fac48d09e54fbe0d5807527dd4fce2e384f8a7e30d4499953ef81ba0d449c053ed807202229f5c62b0d051dc6053877127d321144368682a7cf135c40253e580b6121c2365327a64e029a9f1c50501894f86003806a8ee7)) (q (ReplayFast.packedGroup 6 0x6ec062555385d20adcaa8c213053d553e0dc9536aa9b44ac8e691e72a9706e41769549880a0f8a929c3f50fea1fdc3ea888324a5551e6d086771709224e449887eaa8b0154a265543a9a6495aaa0d49508d554fe9d7856086bb033c0638f2286ab0d5434d835ca01f0b5c16d900eaa7b00e4043553b8aba127aa9cc86b0f8905560d480dd02a954de17683e2aa6b01aca99d3dd09e9517601c945d02d6021aa98c07f05e20312a97c0d701ba3c32a96c7370ea554ae01d9400a69701749a5552980aa00d2a93c5f70dc21adaa92c4230842477a101c2d504060a8c14a552389be188c236475f855e1d7c0445521837a03a409e54e589d253929a6c1a3269a04caa8fc327076a0d12a8ec1bf05e20f8aa8dd2ad0fed4c3e1e6930ea9ff163c04b819c93eb142c4fa54f98b3a291e9cf8a418b9a288e428889a93eb4e7c29489df905622624dec3070839267e11e83429267047c1c883449203161438248d98db619942b3c7270df1158e071816087270e4c4288839105e158c5208567148e53e45118553137a277a1c9d4ff13be226c2b18a41072615545114393920223642b18a410ace291c03a80732a3652dc0bc8177133e03fc0e5872b12660e4c1d6841713ea0eec9cf551b8ace291c3cc879d105620dc42a89bd93ea16742859297137a172aa7fc5630aa62902505c797109524064808a0b0ac62904a7c8a2329fe154c4ef54ff8ace291c2cb807900ea53ac41e884b0b9620fc41b882b0a1a149c4fa89bd8ace291c366854708fe26f2a7cc5630aaa2902480d4ff076e53e448054ff8b06158c52094ed8d7252c2a72c43708f9535604b82d0a98f19a430d54bf84823752a58c7270e09375633294c09b9720c418b87dd066d28be2cb85cc8ac7159c523856312fb22049704563907a159c523807500f2158ca5f858129da288a2b1c7e90ac628bc33b8901296220f4a6a807900e6531c50584a929ca277c4be87050d7e37546e58933012e03fc46c497d8fd2159c523807500ee1cbc4be899ea9cb158c517883d0fd219dc48094b1298e282c254879700f201cc35e87050e5a1cbc511899f137a52dc32988d9012e131ca1c8fb4a98f159c523807500f252aca7589df29fe288a4a9c50b1052149a2b1d4c714461cb4a728881107a531c51194bf0d761c14a7288810fd220f4a638a23297e1e5c03a807900e652c44a9890111b205dc0e585010bca16442b18a0b29f312a4a7c55198a2e14da4bec97d2a2f0f0c1d454c780f25394440883d00ea5354a6389df2956544c505551587220d2aa89c5ef2a2312a433754c78ace291c03a8079298e53ac505857f08aa14daa87c72f061e1a3aa86c30f0825542e2ce85ccaa130c5c1e38358aa0f0eb43825505864e0d1aa81c4550c3954063f592ad275153fe35e94faa9fb16442ba54fb8e5a1c12a7cc677145e53c62f7866e92a725f42b38a4700ea01dc1d5938d07520c644a983bb078624cc4cf837f076a1cc40fa8416a9ab03d4a7894d513bd53de2c084a90ae553d6414859d29e7212c2e554f181ea01d403994f111b205e43cc888329c953c607a8567148e1b0c09189330dd622043ea93a912f953be2f98034a9db282ca75c5970ac5531e03a80790a12145ca6354e980ea01e4a5594e78a1a4b6696c883ea9ab01d403b94e511021fa441485290d425352a72c56725c2291a994c72f2651538e17883e8a9c311343ff8820a9bf1cbc38245678e42159a090c1210a6d53762f985f10069536e27785caa9b314a429380f50882067426581cb09de1742a6bc5170ae552f635d8704a96301d403b83b32979159ea588a2329ae27d42d985b50a021a342b38692a7f30c049fc4567914e01c42b3883f110653645208665257a28bc1768677018a0c3448054d98c961b1c37454d78ace20fc44194d70e2953561d5897ca98f15945054567a962288c2b3871b0776535446c94b11446159c03a807712fa1c5435294c707515356a588a230a0252c451194bf0ace01d403985e5039605dca6a87990e32220ca6bc6df0dae254c92b8a40a9ab0eec03a807300ee05dc3ca897d26fa0ea2a69d3b707e953460e585e4a99f048c1a454cd9106495aa63c6d7148252c451194bf0e0a0ed449987e90fea1b7c4a980750776225432587050d1e0ec417a83f3133d159e03a80790b2216bc50589f50a1e159aa62c0ff02f152fe03a80790afa161450594ab13bd52c6a6294b100ea01e42c0858b1416277c38b94ab10861fbca5f54c5a96201d403c8077298a23644be94c7145e19dc48087150e2e16441dd83a90fda1e6c42094b70ac6267c505928f299712a4353866ea98f531c4be54c9a6fa1e52a63d4b100ea01e403b85ef0cde1c54a638716a98b25f4a58807500f201cc03b94c5145e19dc48083b7012e1c5438b87051b96531e2c883bb09520ea450587ed1082158aa62d4c513be01d403c80770d761c141da893306320eac3f685ef108219bca5584a914155316a5886bd0e0a0edc4808677145e11542f7861d0e2e19c4a61c2f1252953062f7861aa97f01d403b83bb075225f2a5ec97d126652ee18c83aaa9730c1c20a54b780ea01cca5ac1d302ed52c636b8a410dbe1b04a5854b3a78652b441f54b192a625f403a8077063e0eaca57c7eb295b220c37554ab8a1a15929cdc2f12735202602f880926c24c94a54c76d294f) (q (ReplayFast.packedGroup 6 0x19c03c80751dde398cb0bc5712c81581639792a69e0f025c2654ebf840257ea49ac9352c2e13bc05e80b90b8639a6390868c92a31b74b02493588fe121c278839d017a02e40318059126a1bf439787210d0e39a4b22964b0b863b3c7748e571d7e155c2988149029615cc71d8e7f01ae068cb2689511e0e0b6c9a34951817602e41a683eb12a1593603984b71c39592e2ac806500c6016474b8ea31c8e3a9c74a857105b63a7c03c8427093e20743b981a3029639bab24d3b30dd9591e1e192feac8b13c4243847f126a1bf43908e69073a02f405c85c31dd215d429885569cd302f405c806500c601642e08ea31cae3c1c172862b2c8239a403a81a928ca1dca49ac47f090e0e7405e80b9126a3b1c77485570b7a145c2bf81490a6d590e0d49560ac8302e401192628fb31434293882725724df42b0816d0fb207541df83a4ac7f009c00c9636ac7b160405c802320aa131cb1dc18702c124d60138019126a58de333845aa68b02ec05c83fb07d524d6b1b93449207240c49a8229146958e63ea8336ac6f13bcb1ac2850d255686ad086ecac6758c47138e0502de3892b18d6311c1605c472e563182e605b4704534588fe121c35e84f1017202ac032806300b2008c00c8e971c9a3b1c29a85331c5e58bcb18872f2c561c141d783b1013205847098e5f008205c404381a9268958c676780631c9a38bc06b86bd0a4602f405c85c3029a1c8493a816b290a384c0209447810e511c082562f80e601e470984b71d9558b60318e4d0352068c72f8e73030249d2b15c2e51da558a6b0d8ec8873b19ac1ce5627aa5a01aab0cc0671d921214768561580ce38f42428e34ac1725ecb055497802a0014a4b560f80ce018c72c84851ca14a6e0338e81090a39e21cec3a1073a1c9cb0a439d873a02f405d80b9074225ecb0583eb138e250c4c383c70b8647aa4bdc6d725350e761ce872b128a19ac37c86d912f6585c4dd960f00ca58648c25625807e01ac22687ff0ea5588e28592ecac43119c810561f8b02541ab0ec0672c3a121c246902cac3b019c71a847f1c65586e243848d23dd5866313920eac2f019cb09923f09223bcab0ac9450df225ecb079613890e12147825611890e47f2b06d3d30ea2095c4295499862e50f2522c421293125ee05e80b90dae170a09ac2610f0604d24a8c0631cae0d4476e49458cd60e842a989472c1658344bd894512a125ee4a3960d2c1602e405e85c30176583c4bd83eb23d62914b0986d308ce5842b09c9c7078e261a522c99d078e2912b06c6d90acd25ee05c8947017a170cb0795b50d821b64b0691eb2c22584c2338a45079a25eab09c0b9128e02f42e191eb138e0f344af5611817202f42e1806513f627ac4f985cb10924974385862b0c4646d2b06c3bb2c22584c23389fb2c1a27aab09ca452c1a2882b08c9c72c1a26c2b07c06723f95836360935b8e1e4d6c44d560b817602e4032806306e61b6cada83e8ac130f1c96883f32c0f1fec44e54ff876e53fab02c06700ca191a3bbc1050eee5002b01c3b524d14abe2a492af0a4d251e1d09604928b250c4a489472c062512b02c6d70cd64a6aa0ec6d1283a4bb2b01c50b25da172c4198848ac03019403183d906e54f863ab8807090e4f82affd331026557f616b8808abf70b5c9a447458e8a096aafcc6b10d6a087aafbc2012beb0b9412d55f389e657c6a128822abdf44542439116abdb1c8438a55eb819a10142ec81fcabd31b7c38b55e785b61db2af2c49d0cfe211440d55e380ba06c49d6443f887e1adaaf0c1830ac54f2e0d480dd02da4f2aaefd4d30dd957760c28562a9370edc0cc949b01c6498aaedc14f074d4ace18f8153256557662b095d7907605daaeac6dd0e29574e36286e6aba31cc4946558f8d321a6cac755cf8b121792a8fc3832a3d57360dc9530ab970e74ada55c989521322ae3c6fd0946131aae2c5970abd570e1db8097059957061e383f4ab7f020403f9454ab7b47dc7698483240156ee2ce91eaab733a5c8be848322fd56de36c95b58e561be2ad9c23d0695206640c806aab63020403f86ab0ce956be36e87e4ab5b19dc51c55ab855e3df22bdc0b70166020403e86ad0dae170c2bd55978b0e565aad4c1f90839569e431882f0a4d287e33b8a1eab4b20bc431559f8b1a0ec4acf55a38b1e131aacac57d2b29568644087d52751567e35e94dea72f4e5c19c559d89b61dc2acdc8812b331f549ce5597810201ec28084c6ab2b020403e85af0aed564e2868528ab0b020403e857f2b0956463ed882f25e1563e294958d8672562e3ee8830ab1301ec03f82ccab0b145c2bc4f5b875e3d6aa52c4d72949560e1ac95830dd13d6e03d807f1eb555ce04092b580fe19ca7adc30705993d1e7ad8f469fcf1b24ac24f5baae63f9c0b88f5aa1874ad444c4f479e8e430aac3d58306b156161ac86eb2b071d3444555078d7e541aac0c5970ac155fe01c806b2afb4f14432557b83da105aabcc029016604f2abbc85d113155d61d789bc9fb71c0c20e4f479fb605cc7a3557382da05bc78d5571a66204b234bc6970d3a151aab7c21b043a1adaab6c5932ad720f442585ccaad301dc16a93acaacf17642e1556580be0804399556389b6109c3158470aac303749a5555f80f21364429555d85c606cc3b6555b837e0582aacc0cd03720312aabc0cd2aab) (ReplayFast.packedGroup 6 0x191c7148e3b0f9a01943b29029200618ac3308a209c77121c7ec90249c5314ac24187cd090e191c0328063004e006471485d51fa6402c81885d90ba6175c7f781a30aa2507c22d8ffd1c631c142ff803d04024f4c3a987570f561e94117822d03ae076c19982a102d60fbc1dc4e29a09640cc2f085dd1fe212bc71490451fc2135c21396410ab215cc24f8531102e507c9c193d31ffd38a625e8f251b5705bc8a3442b80ca38ac16b82851c5910a6106820b0e8d0d4e31582e50eda4d842388013085610a49c08353069e27ce373874710fd14ae717852b0a7b052c713452b80ca38ac71d80631c4636ac717806700b2009c00c81a3201e174c2ea85d70aaa154471c961d2c2a1344242847f08b6507c3088e290e0a080471f862b05ca14ac32486dd0dc24d147188351113e4c8a295ca3f13ba27cc29e85450a56580e3a586e6a01f019471d8647017a02e403389eb0b86119c51086dd146b17d43244647817a02e4033806500c601642e3877b0c8e0e7451a8e391c6a38bc7118e3b0296389c0d185570b7a162c2ac85170a6e12bc22a8e3700f2135c2139603093e1a2440e8e2d201e1dcab32c0631c46068c0328e2b00ce38d402c86891c5a38fc80784df0c56595c238800f00264d2ab2bc80726c24a2c3b6800b025d580e0328e2b00ce38d471e90090c4e28b451f4a358b8e191c0338a3526c705247644f0989023b9a776cf0909023bb285ec2831d2128d61ce877b0c8e01940a48e97217a3b4451a8ed2a17b191c1ce848121fa3b1a827c5ed0c3528b63288653145941261108065050d40de35f9602946b18ac3308a3490232044444502f82923b32811c07526c9407e87a875090d30b8c9f846478c8e05244344a35acca28fa323c77b00ca28d43238483091241348069035095e411c26b84272cce414a808c7d50679402605e80b91339191e51a88690ef6019c81d903f091e40b425784bd20723c7c01c8647208126764a885c28c8f01e4033903f00c63f3c032900700b20b9431284db0c86543c0a5899d1fd6074c0d193628c87191c3558642946b21a43bd839d2012404432596650cce28d42e5884d101a1834249501d89663c7a808c0672cad4026434877b09061f343b28fd99fb23fd61418ffc9fb33f647e84fe5a7de1f3a7ecc06520160b5c10093d30ea21e2c12d862b209d3f46142901a9ba30e742ab47cd804e006435e86bb08b637423b2cfd100ca401481b862b05ca137c3b29023205d1d9603290050d12405481b82e50176009425884b328723c7403987cd053e4044152935d0eca21927e8c689095e12f425d94391fea052c7e847cd817202ac02c802305420edc1d7816103fa1f347f28f17203a3f6401c82e526c91f36031805905ae4d6417d87cd26de219478781a31e153fd605c80ab00ca018c02c802320023f1c8048f13201e135c01c8ff505420edc1d7935702c207f40d481a321793fd605d80251faf0a7c3394fd180c601647e88fd7203a3fd48248f2905ae068c03c84d71fdb00e499f4fd180c6016426f96691fda3f4480c8f21034601cc01c901ea047109caf2501fa8024e0caf348698ef6019c0328869204a40848018483203e12bc81190292cd3135c213966785ca18acaf24869828e21a2b32d29f0dd921a61ce80670aae14d443494a7a94e123c24191fea94f47bc24491f490d3019c3bd96612b7a02f434480b900ca018c02c966323de47cc8be908f2252137c31585c305ca068c383868310d221ac3d994a70ee5598e033806500c60164241803f22fe424489591cd05ca068ca0087510ea61d6487a936f0fa247e417f84b303a6021c7ca5661a3f6597e24191f0a83f009c00c941eacbb57f4b2dc00f08e157ae0c78098a45f50e4a30828ea18f02e4aee477b873a019c49a877b1d92586c863902121fb14d42ab50c78ef6019c49a8ec92c3647f4031909100ca45fc278839d017203d401d80d7218e1d443a987590efa4dbc99587d12912479c87e8f95245e0534af5816b2c8b04142918556a45f018c033909101ea01948bf80ab00b200648e682d705f60a8404c84b723f201e442981a9029a05fc87550fd80ce3b2401d80b9004a021c432816b02e60a8489592a52bd646e415291cca18f019ca958ec88ef724d403380630ef6431c856477b873a24d4b2281490aae052c24884f1017a02e4033877b2c3a40f481f8feb0a6216f42ac90fd245e004c00180dd1fbe15c481c849f2cb34fbc40b522f80ce3fac91793d32caf0a0c7fd522f8ab2068c0328067200e01643a8878902ae3f7c2b8904120720b9487a51478072502404350fd8172019c011816b21fa3c7c0b781611fbd43f605c8023096e058482a477b873a24d4b2285570a46052c24680b900ce008c01d80d7218e451c91785310a66511c7d7877b02d605b487e84b70ae6058a3bdc06500ce468c01d81050ef61d5c9b9544782e6511a863c39d0292155c35e84ef017a02e42de85c30afe431cb29563d82c23d2a863c5170afe14dc86384b72c79431e25484c69e973d2c86381711ebd3d2e0b9816d1e955956376874b252d594e3908704aca31c84a5e564f8d421a6c2a3564d8b025902b25c6c30e154d361a882e32699591649a80671de659140318e5109e202f405c8059029639e40d185c30e0e592c3b9886b0d023bdab25c06500ce3a741728ef6ac8b)))) (q (q (ReplayFast.packedGroup 6 0x57fa401c03900e6019402c902928023fdc3a982af26de02223b2c05920323fe443c92f527a514f64fd901a88cb018c7118fd3091212f42f08fd51e163f0c0d38465050a3f22232c0631c4600e42448fd500ca3f1c02c846505063f12207c42b06a604cc32384410a26018c20785411c463f4c24487651fa9103e215851306a61374099864708820194031853d0912200c3b28fd3201606c42078f23096e410c142901b1c4b01e402c9028881f191c220876513f63f42205c40f081527ee01c8065201601642328ff490071374032904d201a12bc82384271006558c82948039006273640a849c8a7b1374032806300b238e47118e2b0a7a12bc0d88e37084e273471e862710f2200c40a849f0ab21574b208e24939b019471580590d1238fc716956326c2579a29ec07300f2381425b8e3688570d4c2438133090a144c26e853d1c7a10ac0318e230362016427b881f2abe214c71b8073096e381229ec13306a6121c28985c90a790d4e099851300ce0d4c4e6903b13f617240a58fea93f7019c71a8491207e27fc0318fcf0362134c02c89fb2845283641284f6940b080412c49ff80ca019c80382d7050a405a4fdc06700e601e478f84b7207127360a48132923f1d2c37643538a02144c2c8813300ce05242579039045e12ec29885730aa61154277844106a6281450686530dda2044249435380ce1574b208fde845f0e842ab41338c8e1104289806700ca009c00c89ff026608bc22d84af06a6408448f90c7245d247e03391f90b22019487585770aba2734333828d04420914297891f10621f7419e4353826608bc4ff851306a638bc2578ecb0c8e27ec768941f0d12412474349fb884e018c72681b100ca3a5c26e80590c4e21e44018815093e157472f90c728c257f475943538a261374099806309120d4c84b81b10a8201948c38063212e12bc902805924220b94b2b956286a7009c00c9637045f04cc289806700ca018c29a8e2f20423f2c8018489204e1a2481790128267019c09985351c5e408424390248267144c032806300b208bc26e8353204a3b348499183091206c42a0920b283e051c8b0912d007a50043a887390efa04cc438800b0026583423843538a2608bc26e89ff0b2201940318487090a58647178e971c9a58bc0a381b10a8239cc2e490310bca1bcc3918059269a27dc1a989faa063018c726854113d508be2898067204247ec0a3912b0b92019c764822f225527fe28980670b0e12ec2c084b52c8240cc818902123f647e4875855d028e27fc2e4912aa0671604b2084b50976161c7668e2f1d96397c2ae814713fe172473950318b02590425a84bb0a26018c2439093240643bc2a0855d13c940be26e805903621504451902985ae214c9a5875128050d4e1a983e6a01f18acafb500984124d227ffc2dd26b93ff6033806522a23dc401e8ffb855e50244324ff1852649427f7c34d07d5224e44993b09fb305847314dab85063a32232c2d704020abc23249d381560064af54465a6ae022423287610f9b1ecc12d46978d924d4c9614647804e006435e86bb08b5144e34b85130c8e1f342ea89d28f9b191c28987cd13a7052476747cd8a261a5c32387cd13a6019403185d90ba6175c6d581490aa23a5c7268db71ce61c148638e5f01ba58ac23f8ec72c5e019474b8ed1283e3a1c10080631c9a068c268934b08ce4d226d5c5130c8e40ba4e9c485205d1f363e686478d2e144c3238483091a110403389d30baa36aa4e9c06702925982323c6970a26191c033806500c60164013801913a617542ec85d30bae3f640a485511fde116c35d8705218e08bc8fd909321de460c244807501ba482ca0f9161007a08049e987510efa1ccc22f8870845f009c00c845b0bfe019c03280630046121c248909123fe45fc0d1941f22be00f410093d30ea61d5c3d587a5045e075c199942e9fdf586c8f84fe1a71e4ea27ecc067029238ee8968487225538c689c84872279274e4e98149028e44ba4e9c06713a636ae0a491fc93a7121c4e985dd0bbe15446d54e29850a47626d5cdab029247ca6d5c0270032116c35d84bd0e0a052486390f11b563e6a4e9c14924111a5e323869713a6288423389ea93a7144c34b866113a60e7487e814914373b442408ec693a70e740338661029243f4a53499d80ce019451a46978d2e3742492c66714351a5e34b851300ce1f34492864b0292529a492c7cd0a261a5c323839d144a019c03280630292051c08f961b2cc2529c8bf9091225627ac49286890d8e4734373852b10dd23ee1db88fa8f9b144c03393628d2f0e742ab85350a2514ae44087d52585144e323852b00ce38d43e6903b092240fc81086f70d2e2894452848d2c3a01948038059133a11544f58513143526760338e35092240fcb1f961c8d2f14ac0338e350f9a40ec248903f2c3a374c81e80631f9e01948038647004e00642ec85d30bae3fac0d18551283e116c7188ffa8a271b1c373888110fe215c41986970a8e183c2888513007a0804a9693d28f9b019c295903d0baa191c29587cd0c9613bc3338661143628841ce8a250d8a1b9c443887f101e20cc2498441088e274c2c585370a124bb44f547cd80ce40f405e80b9207e17541ce8a250ca22674510452b8c8e0194295848709121f34826900d20a217548048a210c56414a3e6c52b0906) (q (ReplayFast.packedGroup 6 0x4694857923b238a035c6d547bb80ce02ec02c80250f760c24344829f1bb6374c70b90f5245a123c91d4e17a462123c9204dd385ca0b748e347bb8076019c03280591ba61eec8cf91a705b643d23ddc0bb0156006401282d705f60a8404c8187053e1eea6e9c06723be01e46e947bb87de019c1f882d705f6385c86587bb22a9385e16b80bb0172019c1519475285247026edc06700ca018c83e919f22e245448d3807905c2136c4474dd380ce019403191772116474c8ad80d72a4a5592492c09f026600ec4928955a7de1e8a492c5c7013e04cc05c80670046075c0b5963d02da05ac05c80230b0e12f42598497124a058c25985870bbe1aa42ea85728bbf161c2ef492580ce376c2ef4497815605ac00c809902da00ec05c806700ca018c02c802305820b1c0b090f92196436487b90d320b2108c9e980d70f1a1d4a04fc06702663b2404f814b1cf2249424b85011de1125e2e3806700c639440d180d7025e1e043d18787108e36ec05c802303ae125c0b5816d1cc6058c2c385590e0a175c77984d30b55249603380631ca204cc764809f029639e40d180d7025e1e043d187850fa21dfc4aa8ef1147e075c0b58173124a385a51fc5c90ef5249603380631ca2068c06b812f0f0a1f444928a3f1d59249603380631ca2068c06b812f0f021e8c0328e9d0172008c03b82dd269613c449281d692ab019c73c89551ba601040248e17097a3b8a6e9d36f00ce018c72880d700ca3a7402c89ff1c2e12f477184b3147e3bbc7568dab88461e3251fc0ab00320264150806500ce3a7415d8eb905ae0bea4ffc173010d274e0558019057e02624aad36f00ce018c72880d700ca3a7407a80bb00b200940b594ff0a86385c25e84b31dc63bbc02484230f1a0a7c756478d80ee082439b45438082021a214c7790f190d4e05c80230302058204fc13300ce3b241a984290aa2052c04f449780ce018c72881a301ae019474e80bb017201644aa81d70f461e0443b9489069a150a04fc0671cf21cb4346806700c639440d18ef10b8e035c0328e9d00b2125c7718955013e08046d549558172019c011816b124b05b47ec409f8092075c3d187a90ef2209408284f70886027c39d449780ce018c72881a3283e3a3402384971c2e20460b99450892f019c0318e510346019474e8059096e0a147778eb900f2133c16b9422885314041a9c0671d9236ec1a984ef0852192c37b84970aae203c2c5888728721bb41c4806500ce3a740318e51017602e44aa83510a873b5c1fd83e28853019c0998ec900ca3a7407a8ef50742155c2c584291dee189451f8a2d08aa14f630c85138d6214da214c06700ca190a1a9c0671d920e840338ef102663b240318e51029639e428985c909a614ec2a180d700ca3a745128353088201242458e250dce21fc21488a500b2249422284f7104a005a1a9c06500ce3a740318e511d9202ec05c83530c9619445108389073625441f5894906a23b5a289c067026603d405e80b91de60e743bd85c30b7a155c51285170afe1b1c29b844106a6192c328895114410d4e3738811092904ce033851302660d4c6e989d31c5a27fc29e4e238c4e0b5c4048471001e0054afd49ff9c4612044ff4e2380c6052c0a48e231c4e1504b3249d39ba60d4c099851300ce019403180591b6e38bc7648e971c9a3b1c26e8a1b0362150421086892c5656f4759862b08e2202c7198e13097e50e44e9946705823aa26e9c3530266019c6e98ec91d8e11fc7664dd382660d4c6e94e3f80ce39dc73e847f1cf138960338e251dc63bc42458ef49c4b3894775847f1e0538f623f8ea09c73386c23f8e149c6f3adc23f8ebc9c6b0a147384e3380e60b5c3b94e2d829238d22efc5df0e09374e0a48dd29c57018c727847f1ca938962428f089ba7587471c49ff829238f229ec1491c650d4e033806506a614f48bf8149200d14f629e803f091e0d4c28980b900ce38ac71685c70bba17842ef8e37034e27fc8108df30e0a374c71283b32bba274c4fd90eb02de3e52712c0230032154409349ff80ce27fc7434dd382d627ea4ffc5df0bba02ec05c806700c605246e98fcf13fe1c1471f8dd308160fec80b8e25205538fe142901710de4fc41a683e3205538de0338feb029244aa716c3531c5a38fc71b4e87829240fa71fc067029605247f54e3786a6019c8108147225538b6715853d007e123c1a981330a26019c02c81cb034e38b4a53868928024804b31875109c20b9445288529c5b069c0338059029240fc4ff904109c250043a8955f10a640e4039901c9c5714f4246835300ce47ec0a4903a9c4b0d4443749fba88a5002401c7512801022615780888ecb1cb42f2453d80ce04cc1a991ef029240b2232c2d726c90d4e24384830a261374099806700ca01641a981b10a821194b3094a722fa1a24ade91cb0c56597481444658a2604cc241848906a601940a49005206a0a14817901488570a148eb435380c6423c0a48fcc826704cc0a48352881f018c0d381b11c850d4e1a9842b081e119429e84890a024132232c42b081e119429ec5011c711196099851306a610ac20784650a8206c426e8065050a14f43b284bd096e402c80d8e2520851d9603280591e463c4c78b84af1e4201e4814453d89ba11940d882850a82019402c80730a7a12bc141880320023fe43b293d32c1a) (ReplayFast.packedGroup 6 0x37e43a88813013e0194031810720f21a2484c822f210d041e323875326561d443be81330076027c06b85e1095e12ec3449439020e04bc098809b014606a4719835321d938ce3a887fd0e721d4c0328059084e127c23887370ab20954b2090ce820f04cc06b809f090e00ec0328019004a15044a285570a461154082810702d60ccc93a83af049e0a1a6fcc13301ea374e031814c932b06c444fc541025d0fde04f848300ca45f424391f10ea2204c03386892b7a472c117c4df0c560b6c33f409f826602e4055806700ca027c01d822f1bf237cc8bf83f72c36529c8fd85e10d1248048e682db26e61d4c3ac936f0fa20bfc1f781fd1ba605aca1c808703163e521fbc09f0266019c6fc803b0172008c1fb91ff092247ec25e8f9528021d4c9b7808702d605c40b090ea87ef04cc04f803b100637e404f813300c6019c84880d7007608bc71991fb07ee17648fe81b109a6227c1dd81cb0efa04b41a6954d00ce01948bf8059004a0bd416b8e6287ef027c6fc8067026600ec1178063212238cc8fd80d700ca45fc02c802507ee47f40d884d3113e26548e682d726e61d44731c85300ee01cc8dc8f95050e0afc95249959bf2027c099806300ce424406b803b045e38cc8fd83f723fa06c4269889f017202ac20281fd02d626542918776932b009c00c845b0cd2155a44fc06300ce4244032917f00b20dcc8f382e306a2227c9a343f79bf2019c04f8133007608bc03190911c6647ec325806522fe16441ce877b144a398c1fb83bb06a20dcc4a443f780ce47340e591e7080a26541fb93b70dd9398e04f813300c6019c6fc9091007608bc71991fb0b221dec1ce8a2501ae01948bf81cb05ea0b5c9b987510ea61d64143877d26561f44110941f2912148c083925305fd38ce0318067212202e402c84bd1f2a12bc344920100e647e4a0091cd05b6136c3a887530eb2214c9b787d103620bfc8fe83ef28b9021615780849c4f06c40964df9829608ba6f3c27f0c35374e05c80ab0b1e4f7a1d1c48f1bf108be04f813300ce08bc89583a32246379c0338dd3050a45226f3c06700763d7c7138de70ec2021a713c06702d6389c7a54e2d835e21a2713c023017205821d1c13300ce08bc895809f0172008c1d1816b2c7a04cc04f822f00ce44ac1d1816b00ca44549b987590fa20b5c055801927b202626e9c491091e451425e91388747019c031906901ae019488a93730ea21d4c3d5932b26de00ec0828523074645146e99139091e110c8a480871ebe0a0c884956500f212cc8a14dd380ce12f40438f5e8747019403391150176009c00c802509de12342488e312292507c22d91090bfe080411682a105460a7c88e422f8266027c033806500c60e8c6e9822f0146068c83e90ab147e4dcc506875a845f027c099803b00ce01940318e2723f6468485580d7045e4dca713c09f026600ec4fd8a3f8b8e28fa117c9fb0ea6171c99581050a4608ba70bc1a301ae00ec02c87510ea61d5c3be885326561e94438810503ae148c2e3859b1ba1374e1d181330172019c011816b02da374c0b090fa9ba7008c0b580b90266027c246849102c2374a6edc581098d376601d8059267d374e0b6806700ca018c02c8f4b21a643ac82c90f721fe068c25b90f9050a01e426790e7124b4dcc16b933c91a30b7444748c5947e232a45dc0bb01720f8a37ac0b9004658ea1d1c0bb0172019c0318023004a0e8c0d181a1034e416485686f52c8215c40b083b71fad1bd61d181a300c6019c0d09059013e04cc03180671bb200ec21690af091e427ca0084bd0ea63cd49b789fe885b5934a1c43a3813e04cc01d80b900ce008c49283a3085a1bd44628dd30b16163c2c084bb02c63d2c45d8ddb091e111c4688de70ec227fc3338fb09bcf00ec9f74ddb817602e403380631f52427c87b89ff01ae506c3b092130f0252226e9c03b00ce0164a1c94611ba6123ca0087510ea64dbc4ff8f8d1f663ea416b84af21ea3eb26e9c03b1f6236ae4ff93c526e5231607a806700c61aec38086471bb237e46e4819d01ae05cca23844711a11bd625e84b3097e1bd43ddc6bd0d72155a37ac03b00ce0164a1c8e1705ca1bd4247922d203e500237ac2e500ce016491d90f5286d10b604f8067026601946f3917f085a3dc425e84bf232650e424791a4885b018c033806520fa035c6f3803b02e627fca2387610ec6148c3c087a510e2075c2ab839d0dea164c38292c10b1e23121d1c09f0266019c03283a3085a1a243dd917f22ee0a0c7fe47bb8d1200ec05d80b900ce018c02c94010ea21d4c3ac877d26de1f444ff8f351f1a21dc44282d705fe0d34a0b8fa0885b0e8c04f81330076019c216848f092e3ec2216c3a3013e04cc01d806700ca10b47b88497a81227fa216c3a3013e04cc01d806728021d4c9b789ff092e3ea4257842c892f02ec0328025053e4a5415c828a885b00ec033806300b250043a887530efa1e2c9b789ff1e6a3eb47c080d710e221dc16e878d26ba0d3caaf8511085a50721d1c0ab013e04cc01d80670176019403180590032009425e84b3092e50043a887530eae1d643be87890f164cac3d287d103aa1eec1638099076a061c14f824f0cce529c30c827f0bce36ac84f919321ee474c91691c301ae21c416b81550746557c9ae81050a1650726d5c03b00ce01940318059091e))) (q (ReplayFast.packedGroup 6 0x8b404f8489090604cc01d80590346081425d84bf11a225242ad842b1f150816116809f0912120c099803b020e01641028949040e08bc25e84b3069e1a2491996692471246e17295e4869f12cc25e81a30266035c04f805923b637b48ea943900f2135c21391dd0dea0b9487293470ed6214c0b68351069e1cdc100943e845f01644a48489090600ec06b822f0ab63e2c48d853322b1156e3448fab085705cc8a3422f80764f9405e864700b2252424480d70172265443b887129120d3422f846307ee10ac2e187210e0a156c1178f888ab71a2420588bb1f4d10ae7de86891f21081e0d1803b01ae171c2ea820710224f944ca8fbd050a3e42103c4bd27ca26547149236840b08b404f8489090604cc01d80d7020e019421585d50aa2155410293e5132a12f48cc42058baa171c0d1813301ae027c03282051ede46640b99337132908162ea85c7034604cc06b809f00ca016425789451262507c4088f731eee3d9c26b84270a8226544fb877f0f0e1bb440a87371016220424f8207040a21e42ad86c510e924c606b8f79236a27fca5189948857068c01d80650856234425789311ef246ac6ecc9ff09ae28d62138a1b8eba24d63fe849c926312bc0d1803b01ae019437b868913ba24c449a8f6a926301944a2803b126237624eec4df09ae46b24a2c07300f23dca498c065004e006416d8f7b288e148ca78845a91a3019402c919b1ede1a2403989ff233a45d43ae84df05b6214a215c1a30076035c0328059097a12cc8cd8de5232a1bdc142943900f2135c8ce91750dea0b6c868876b02da24c2116c09f026600ec083814b045a23444a2842b2802121c2418065232e035c05e80b90ea21df43fe899510e246bc22f8463096e16f48d489c98ab2127a215c483090e00ec02c894913922774a00842b13ba01644a484870076035c3a8877d10e2117c25b828523c2457403c956493bb122424384830076035c02c923522da500410087510ea61df425b88712486117c03c8736939301644a4848709120a0c13f91e29293068c06b937305ae1d449c1877d0f1621c42338463295125162438489128a25241418fb892931224243806512360a0c8d8491b844200ec48d49458912121c01d80d700ca01644a48945236214cc8b64949890e01947ba8f6927a61d443be878b10e2119cafb8fba928b1bdc01d80d7126b05cca00875312634cacb22491ba80205cc03981a30076035c02c87510ea61d5c70b877d26561e9416b82e310ee040c0ea834f287914ce039853291a3120c24384890076035c033806500b238c488b914d11a23d8c0398283221614ce100853327a6117ca9648d191a20a0c88548d180ca445c01d8059040212dc8a58079084e54b49b94533840201cc9e987510efa1e2cab2812f08c2028412d422d8b0e15442e38483090e12240a58533045a2344142923491a3121c24480ab00ca006414291b1229a246c0b581731f7212dc04c827f24860aec8b6807909ae23448e4491b834600ec4fd486f9392119c4ee47ab9236119c498422d807602ac0328027003244948f191d722f2068c22d941f0bfe45749e9820113f61d4c0b581730f563e3c9eb822c8a670e6c24484870076052c06b806528021d443be853323624534a44886f244a1e161a688ba8a67052c141803b28021d443c5877d01ae019429986470f0914ce2438483232e44f48b582d70a651e1606b803b28021d443be89950ea64dbc3c585c7090e019c03287852bde46bc0d189fb13fe175c0b68f750e0a1bd486a4785890e0b5ca44878511760d34437947522151e16243913322ce14ce438820108ce096a1a9c4b31c2908be1fd88ba820f14cc083813300c6393406b822f1d9a027c2688353036215040328e972c564d2a299c107013e08bc766847f2c5e3b1a1a9cdf9020e027c1178ecd090a019474b806700c63b3c2ec8935073a28941a9894906e60eec4498a290e263b4c1bc862b0d6619245104353873a289476780631c9a019474b806706a23b144498a290e263b4c3158a35144108be0318107026603d411783530f0a1e1c422880b029a027c763842100c639340328e97017a02e4033962b2b7a137c315868308e21c1c2a095671d9d0d4e04f8067045e041c50d8df90bc256f426f80ab00ca3a5cb1580631c9a04cc06b94891d8a3b1c0248db7017201642998e1300e60d4c258943907fe58b40fe885302d6518a299c4bf0bc250e40c583ff24e90d4e04f81071d96135c03c822f1d8e108450d80631c9a019474b8db700b2020c4e684c90e0658ac2168e5f03521daa117c13300c6041c72680651d2e36dc04f8059097a384c25784bb1d96135c21383f71ce627343bf822f0352397c1a9922e845f041c02c813300ca3a5c0318e4d1b6e12f4709809f095e3b2c26b842707ee39cc11784ef01ae02f405c9489025e3b142a08ecf128a49f4ab385570a2e4154388835325810fde020807301ae068c4ff87610eba1e0439d885304a604b2117c5e11bf1041e099803b2802027c244848700ce1d443fe8107294e482c25792050263135c213849c820f1d4c1fb8107026204cc04f848726de00ec05c8023096e3e64043816b02e2058487741318266027c24380632126035c03291830ea64cac3a8803b00b2480c03c84272aca1e348b091bb283e148c299810502d6274c263410787ee) (q (ReplayFast.packedGroup 6 0x12141428e1e845b081c25b84af040a041c0a5809f004e006411680731c36382c2428a3f1c3e22942a8845b1146119c32e88a6845b081c25b84af040a041c0a5809f026608b473e8e711c16134494d8353036206a473f96171cb90d4e02080651cde0b5c02c9357055e2282116c207096e12bc1028107029604cc06b809f0172019402c8023034608b470d8e0d1c22134451f82d70f7610ac2a081d71c3a05acb18822f8ae2058a116c1a3040a04cc06b809f00ca016402081730a8620449b78a3f069e3a8416b8ebc840f0814083814b0266035c04f806500b208b41178685040e0d4c1b181a3080612cc2168e9b1d6e385416b81730a864dbc1a7442d8966068c06b80590842012424087a70b220e7421680a509be0d3c9b789ff1c4110b625981a301ae019402c85331c1a38446d48e1f05ae10b49a383fb0f0914ce0d1806500b205cc1fb85331d2a22fe16d8ea68f4f0124210806500b21e9c2a084631c3a0fdc75147a78346035c032812f0efe4dbc4ff8e0d1c22387416b84dd0f75100e0a5868506c6035c2e385d50f4e108402481a30966100c26e88111c39100e032805908063a541fb8e108807068c06b8065102238342018e1c8f4f068c0328e9b1d6e3ba416b87a686c70d4c06b80651cde39dc73882d7009212041b185d51cfe06c43d3c4dd0f1b15049a543639b623a0421683fb0dfe02ec05c84b31d06137c3d39641117615c41f483630e2910b6258943886a7035c02c835308421e3405280a309be10ac7708ec31d0602e401183f103aa05ac0b9816d02c212cc704435381ae019402c8e9b1cee3adc76a82d703460fc421581d502e60d4a103c09f040a08bc342822d020e052c09980d700ca0164103842d09ae109c3c68e9b1cee3adc76a82d70346501a3c6c0d700ca016402484810f1a39bc7408e7529121dfc39b820111430a0c736478d8902012406b806500b21e3475a8e951d8252243bf873704020a0c742478d8346120402480d701ea02f405c806500b21e347528e990dee0fc416c87bb085615040ed81d51d46171c0b985570b7a383425f95188f1b068c06b805905ae1db49a3873b06a2080476f82831d1110b603280591cf63a7c75d8ed903460b5c1a8934709be3bfa103c09f040a08bc342822d020e052c09980d70176019402c8025040e39ec74f8ee51d76068c210804905ae0d3c9b787370f1a08047578e8f053e0a8415f94a11c31081e083842d040d1eee0d1934a885b0fec1c488ba840f027c0838205045e1a14116814b0266081c21684c90b1e16042c596412c62155c1ce8541117d1e9eb18806500b239bc7388e811cba0b5c37b81a90a6510b62ee84c8840f135c06b80650f4e081c2ea85df1b8236cc6da84038362150416b934a840f135c25f8207085a068c20180650f7650e46d982d71b691eee0328ec105ae3a92216cdb1085a3a02201c0bd084e135c05c805926960d3c2a08815073a127c2ab85590d7a16f42168f04840f02ec05c80650c9612041038e9b1cee3adc382862703460b5c20187211fde4d023d3c0f50156019402c80190f761e9c25f8481032e3a6c73b8eb70132068c16b93fe8f7701942ea85df1b8236cc6da8daf0362150416b95608f4f12fc3dd80bd0172019438294390e423b047408e6b1d4a170c16b816d266a3c12342c7a705fa01e425f84b31b7a3b9438284810d0a3bf23d3c2fd00f201cc6d48e151c32120425894391c3d0bf603a807300ee02ec05c8023004a0bf47048e0f053e0edc0b042fd80ea01e437a84b31cc908be04f8205045e08b471b82d7020e052c71f81a30266035c02c82fd1dce108402487a7114210ac1a781d50f1a1cdc0b581731d62080471c89d31d21228645089038e5e1a4a3d3c22f05ae02ec05c802307de0fc476d87a700f201d477c8e6724c60f8c1f4857106c657b23d3cee7009210840d1822f1c4a035c02c834f0e6e080485e434f8efe0d3c3b542fd813e0814117822d1c6e0b5c083814b1c7e068c09980d7004611fc51f82fd07de0fc476a890303ae05ac0b6955b1cc10bf616b81a300b200940ed87a30f4e10ac3c087d100ee522417e8eab1daa0a8495249038346035c02c87a308561e0403b807510ee3aac73088d1869a54722adc02302d605b4aad8e668a67035c42987752c8910ae3d1879f0f02214c1a7c463025d08b61028107013e08b4099422f80ca38f474d422d850a3bb403280670c860e8406b806500b20c2413f83950c3e08b47528eeb1d2618ac21080490402229c3db95f6845b120451689031d15081e6e184811b710816083814b013e04cc2418489045a081410384bd227e08bc1429120845f019425e91131bba01649b982d70ea212fc2599439228244ec37a90f503524312103c205013e1224099803b020e052c032820722323d541419101050a3fec8874207840a027c099803b020e035c1038489029601641428f650a6609fc8864207840a08b4083809f0266081c257814b045e122401d80d700b23d5c89385330506440a117c4890076035c9b982d70ea21d643e882fb045e3d947b0828300f2109cab28f52845f0a8406b93730ea21df4a44875326de122401d8059004600942998087054a05ac0b8822f050644dc952911e845f4414aad90ba840f081404f8489090604cc01d81070296035c02c913f1eba14cc1419106840b) (ReplayFast.packedGroup 6 0x57dc842929520e5028600b8107013e04cc05281d9090602842ef820d80c6191c6eb40a1891217542f080bb01720194031820d01420c840d281a7216e4274840828307f60f8c17e90768643028403180bb01720194830906f20da0a0c0d9905f20ca0fec1f182fd869a51d2106c489090600ec2ea85e100c6019402c820d20ce4184837906d097a0a1426e8f2b20c601cc16b933e841b122424185d500ca018c02c820d05fa429483d90a71e66137414286f52112415c16b937300ea4cf217ec06300ca016425e84af1e7a3cbc79d8f37050a137403c89251e61083601d85c702e627ea0ecc0a50baa17840318017013e04cc6d68e431cae103c2ef820d05fa0764703420d89ba018c25e86f51c9e12cc72084211ca603640b6855d093e4ce40ab41d980c6005c052809f020e17842ea8e57081e137472185c7026601040b981311cb2005c03180651c8e027c31384dd03b23914100934905ca396a0ecc01700c60194723809f0c4e1374083805904fe392c71182d72bf614fc29c80a726820c8410686a30f4a1d340ec83f106b104c603180651c8e01641428e4b05ae1dac9b7808505063912052c063002e04c472a8107013e100c052813280330814055806300b2006437a80991c8212dc0c580d91ca6390c21381a10935081605d8063004a01dc0398e49040a381a052d60f0b8e018c2a8941f1c8a02941428e4a814b018c0328e470402011c26882d727721e2c05280590f16096c310846710de228c399839501f21eaa098c09f002e100c0318107026600ec2438489216a052c8358551283e41d49e987510ea61ff49b789ff1e7212dc09890b088170a14846440380c638ac241848721450d8e2c5853684a71434293422d8e9e1c2a103c04110210816160829e82071ec412c40fd85ae1d7a052c46104b5009e3ae84272ac9005e04f8133020e0814103822d004e1214268814b00ca005c7378e9f1d4a28fc03c80a5050a3a52052c065029639bc45f81a301ae019402c842b268e076c1a683ef07e222ec74c40178266027c0838205040e08b4013814b014a15440818207014a04cc04f8107040a08b401384ef0b0e131c2aa85c7090a134432380d70806150400b80fd00f201d477d8e650bae0d8a07ec1a309a20164a114017813e04cc06b8107040a081c116802709a2121405285550aa2100c22f81a30b8e016404e840b0f0e1ea443b81d704a6005c07e80fb072a245a205c09f0b8e134450644038346171c02c88a313ee04bc3c0934d26961e8c16b81db07ef1d24376410389a2035c02c8e7b253601e4213941f1cda011c1008017103a1272052c09f0266041c1028207045a009c268814b01ae029473d929b00f2040c3bd81b10a824d2c16b8e348207041c0a58205013e02f405c89eb08ce15045108e7f0b861b744ce40a58266027c0838205040e08b40138a3f13d615042a2809f0266041c1028207045a009c2428a3f073a2894373888b0ff622043f488a50346134402c80a528460b5c1728ec2814b04cc04f8107040a081c1168027147e22940d184d101ae016417a80a502060d3e0eb8a0d0f51040e16e82e302da0ea44b740a583461344215934703b60d441f940278296009c00c810308b6148c2a880a507ee100c77c8e7d0346109c26b807901ae0d3c75e828504fe3c0c7488627008e0804ab293490eea0b8c082855b1db50d3e0d1842709ae01e405e80b900b20b5c3dd834f0a8220542058f008807052c08180270032116c2a880a507ee035c05e80b900b212f470c8e0b00f2135c21384030346384416b87bb069e150440a8e1d0817102c24f43f780ca3a8425e8e0c814b0064013845b0a46035c0328041014a511c73740a5808202f405c8059014a39ec26b83f7082206c40d481af1cfe397473a85c30a661c1c43393eb1d050fde1728e828207052c032805907ee040c75080a51cf9040e1fb84410296016422a8103050a150c0528e7b1d023a0c26b84270c4e246a2a1c065008239bc74f89dd146a27fa081c04100e6035c03280590a8639bc74a8e9f034605cc4ff84d7084e511c3b0875d0ec61de43c0873b0f121ff442987a50206265418d849f05aa1f622a1c059014a39c473d82d709ae10440d88e7f0baa3742299c02326de10b6043816b2ab5104602c80a50082020c03980d700464d1c1a7835126de39d4043816b2ab658c2052c04100e6035c0d180a513fd0fde0a580d7017a02e4032805907ee12f470c8e0b1c1a01e426b84270346100c70882d70f760d3c2a088151c3a127c2ea840b8ab216f2201c42709ae019425e8e0d050a387c313891b1c410fde0a580d700ca3be47508e7d1c36135c21381a307ee3af4201812f0f0e202c2388627050a3c0a201c5411e02100c1ce84550aad100e260814b1cfa068c0328ea10c8e02ec05c80250bae1c1420582c507120a7c1f18eb108223b6a1fbc1a31df2135c03c80651d42035c02c82d70f7610ac9a38541069a0d447808edb07ee171c0ed83ef11750fde2608647017a02e42de839d0b86155c38885310af20d8e37a870486a70a146f3422d840e12bc1028107029604cc06b809f00ca016425b822d06c60d4c2018ea11cfa068c0b98543014b1d849b78781069e04bc052845f07ed100e0998041040a041c0a582852536068c51f881086a708140838353013d0d8e03983539c36))))) (q (q (q (ReplayFast.packedGroup 6 0x3796ac78de49ceb1b1c6754dad81fe563c6d64e7184420cda737c6670c3125262f689489cdb138c34944978cbe125a735d2e30a5936ce32f8db29ccf0c2434a4e658b3a4b6a731c31727453986a6294c90a7d397e07f94e89cbb220441e924a9cb74ea419c8317182126761d7899c9cb3054c55c42b985721a4a6d6cdad0dd5395e97d86ec9cab16942af4e5381820faa727c5cd253a1b9a725c59d1acd39260e9956a8243162c22b81209c8f1b0ca564e45877a550a45dc71f1175390e00489c69c8300244df49878012261a71fc1d31c7b0f1caa14e3982a652ea71bc1bf07d138d641e94f29c67053ca5d4e31812e0edc715ce170dd938a6ae98c009c4b00bc9314e23a7921baa710c1cb0331387e18482d09c3b1b3c1e3870c9c37077c0624e1981ea053c0cd4e178b1e2204444882910a2536270ac7232ba938462808e0f8e5a36ba706c7250e29382e96294429c130f0c9d892b72885381e9d492fb276137e636e86489bdb110430c4de7837a03a40b14de58dd6377644087d510fb20a443e4dd9ab1614a26ebd24b25764bc26e8d3a30dd9370632e86189b7b074c0bd4db5851e0adc1464db38db218fa6d8c5970b3a34fa6d7c3090d2536b680888809b571434ae24a478a4e151c23f85ca946b143451a94aa947f1434ae28a35a576149a516c5a51ae128a6a8d83f8944b165cb044a2187f24edc37449458a162512506c5d1253a1bb24ffd4bb258a4e724fdc6d110b927de1e18cb893d720dc2a349dd8b3a0f0c0e98a4693a7111c94b499d860e0b422a4c1290a9125be1d794de9293197430d49458d8e4c4a499c055099514ae295925692630c5c07f9396924b074caa1491b836a031248bc30b120523ee36194ae91af0f0c9bf48cb8012244a462c2410c3522fe00489a682eb074c0ba48bb8dae1c62453c6670c3522960da81fc91474ef438648a18cce187a43ed2e30a5121e636186c9173521de26d95e490df1624a4d48678d9e4c3a408c1c502791f6603995e68f57017caae408989be523a021c04301111ea62c095c88f4f0bb4aac47858376559a3bdc4d710f91dd6030887883b3133c0ec4133838204ca3b1c1c1045d016606480588ebf01044ff474f8b1e3c1a3a5c72f2ae91d161d689328e670f1c96844658e4a1192388c1172a3d1bd639095d48d0b0704a4846478e3e4af22e7c2ef24cd158e026824e8ab7198423e45458a7e25da2a1c62b082114fe03a8077297514e627687a08a671d2c92d44c183ea573a24bc6d92b9511961ec95e888c3031ca10442b8396173a208d4970e89103e36886c70d9a369a205c6e108f1100e5e48d1101fe2ae21fdc0ff13e90e667d58eeb0072503a190c20105c6096217ec5170ae90aee0e08562841b1b0c98b870a840b10bc12641d98846127a099c4eb0ae21702098c72707321be2083c5fb094e19ba07ec589076e53ea050c1c307d5027e108827080b30aec013c04f013100662f4864d13e5005e31595f48013018c00b8107013e002400c80270296390a013c483041a1224243806300b2009c24380630141016603180590143052c835405980c6052c25d9066804f052ca1c906e803300240508063002e041c04f813301ea01940e580190076120c2438489041a03f4052802700b241fc6d58f3880b3018c033806528723cf484190b90c8605cc31588d6804f018c03280590b02590401384bb096241ec8538f3320ae4284142807309ae119484440278b160194031840320fe42d479c905b096a507c03989ff01b242c4013907481fb03f426084bf080503f6241820d0912018c07e84bd2872429a07ec483041a12242438063017a02e40328059080641fc85a84b7050a1c14858908d00f2135c21382d726e61d443fe8853093e06940d38559213642cc38885c0803304cc00b80630032381c0b9804103960024050809f01ea27fc3ae87fd014a231472a80fd097612c47278e530842135c24e40fd80c601947238dad00ce50e472c86430c4e235a052c58f0339006600b806300ca391c6d680090142041c04f80190806395426084d1090a583c51f86f7050a289472582d70e0a22940e580590e42508c514840f010b0694449401980c636b425e84bf1c9e50e42408e588013028400b8107013e04cc05e80b900ca018c02c814b003211042418049090238ac7238e43040a39641428e4b1cb60b5c26f862b010a1bd42598e411ca603640b681a100121574ace85591cae1c1c2e0408580c6019472382851c960b5c72182050e06016470384c902e64d940988e41081e59042b88e568033041c050814b00c6005c04f8133010a390c72780191caa12f42578e071ca601046ec4019802e018c0328e47020e027c09984d12c1e28fc1418e45008e08041428e4b05ae029470386f5003239041db816d1195029651f813302e60abc47d88c4810b052c031803b090e122405290b5050641d483593d30ea21d4c9b7840b0f16018c032907f04020b5c12d8461010a3ce437a905b00ea0364ab2408582e60212052c4890076018c032814b014a12f40ec906120de3cac142828320c603f482f41d980c612f4244803b03b2125c79e41d9897a0a0c0ec803b00ca018ca0087510ea61e2c9b789ff1e5e403c79f41d9807601940318f2d1b5641c2052c0630176019483d90a7050a422485482d726e618ac3a8878b26ba) (q (ReplayFast.packedGroup 6 0x415e3619056a25f071c1f451278dc21912892c8cb1c820024891ce631285448628b851b24c5423e77c908f1b0942ee85d8d08a23f13f4ae3511d878e2e2a82fc1092821103e207905ea2332f4c1298be6a22f0c9ca93511585d21a4a889d1651f3a0aa48df510f88ce35fa886c4ef248d442e1298b36a2130a8c1f94fa183963e82883c69b0e1d44169ce91038546510a880c5cf21dd43fe8db95ab22a53896712829ea1fb47948f9870923ed434604090d0822f0ed408b81eb033943ee37f868e960f0f1c1e18b06a1f30f0c1d350f789ce170a087c3b5021e05740cd50f1877a2e6a877d2830c8541860ae9060a1d7170c2bb42e985d219c2873c5ef1292554c33850e585d20a7a86ac045010d434e0df9262a1a310c401a50cb81ae04ba7a9cf53189d1f5e3eb8336a07702b481d5057881e415a7c0cf810af105660ac8197036e03ca863c6cf2a1142f62a09642a17733041de8c6aa1730f0c1fa50b7983e165c6104e3b9c7639ca85ac43f278e5422859c15b0ae942c6361958725c1424637090990d6d41be8379090a15f0f0c60350ab9966167465150a999ba0f0c64b40ed81da1ada853d23f2c264912852c48509223b22851c61b0d660d0a850c25316d9427e194832b006942661969098a0cb019405d9064a1372df45ba859316d5426619780349f9f1b0c7e7422d8d8608b2814c05f2051424663d83cd184d42261bc908906e9423e2ce8d6a9a8336c46a0508d85ca51d2845c3c30e1e4ef41d4508985e2070c1f441df8b76170c0ad81df032d421e0ac8109210b077c0c950838a1e1694976507d8e1a41f438550818b1253ea83fc19d0336077c931507d9c3a0f0c6078597181941ee64c939d17b141de04b95a2a0eb045c1a550738d6a0dd2451c3c311460ea2605c3c3078e302a6a5c3c3074935066a085a51a9541c663783cd183541be1e383c3182922662c1815b0af11f8e3f18898a0db039407386b69c3707ac70d506b8b1e1322705d39d0786382a834c319062e303a833d59b2761419603180b907d20dca831c08b0331418628f8574a0bf1b146be505b8a1e159282cc5892ba114b619a852ca0af1b2c6bd5053970a08a45ff5051885e11e2826cf6f0dcd412e1c79328a0931cc4a83504785da0faa822d01b0685410e1e383f2a08314342858ce0a07f1404398830f0d2540ee05885c49d03164474050398b661c6a775c50d1dd540d633b8b728a07140c27d80c4a067129401a50318cee2bda817c5f9006940b62d28b62a057113c29b501f90523a2280ec72f2725391e9cf8e471131406e1198243006940661cd9328a02f165c7c793af25a1405618b8ec30c0a18046e850138e421bd4347940d0d193f2e3fe875c9d871b247614fbd8b2638d47e58fbca01f20cc43f500dab1614b2805d5a50a59401e366850f0b4a54fc38740a581260292802c3170daa2172800c14f032d2906520870e9ffb17a443a4ffbaad6492a7fcc59728313fde39992c7087d3fd622382529fdf546c19c4fd989d616f27decfbd25a53f5e1d0897a9fab0e5c4bd4fd38b2617327e8c0b10b853f3e93086ea9f9b1b1ca594fcb88824c527e4c0c31f8f1c942de871a9f8b1b7438b4e8990963a227e1d4f5252d3ef641f8fbb9056094a744c59d1d113ee61d086f89f5b1b2c68e4fab8cd2572a7d4c58f29d93e9e18b83589f43053c0c94f91a53e1baa7c7c50d2b013e3633382470c3d3e2e18b86c906ad3e2631595fa9f0313ac2e14f758a0a131a7b7c6c30d921b146344e35a786164c71a4f6b89d63a2a7b4c1190a6d27ae4f5884c9ecf3d8c5f7859317c93d8e2ce859717b53d860dc81969c534ec47144f5f816216f27abc07d00f6066a7aac6c90d8e30727a9c50f18893cfe06185bc9e7b041499681d69e77164c71a924a9e731b8413685ed0cba190279ac5090d423cd2746c6e11d193cde2ce820c9e6b4b9c29b4f33829e159272ac50f1ca93cc633186f89e5f198cadb4f2d856210fa795c5471e1320dc41f4e8b8e3e3a2a72bce5706793c1e02580989e0b165c96f4f038be639ba77fc22916e1392e2cb8e4a9dfb0f1c9cf45f98dc217e435b4efb8096032404c4ef98b4a165c6b94ef78b16024c22b84ca9443074c5104ef58b4a35ba778d3b30dd53bbe2f982350c3537062f68dc09ddb074cae04e7f8e4e39fa775c50f16a51d263a486e89dd30bd43494ee7a53e4ec2772c3c729313a6617a8e989dc7163c9834e5d9cba1b9a744ce890b953b6622385269d97015422d4ec3862e21d497c4ec1818e026275ec6a50d4e18fa75dd58d0a5d3ae62ce870a9d6b119c3288eb49d6f11047374eb59d6a1baa3f8c7f110fd3ad644388590c593ac618b86d30e8d3abe30f861b08b253ba756c3bb25ed3aae66c867716653aa63338694948f214441c882f0d9a291a753c6cd0b3a1ccc44b8899113620a441b8851148f142c2ce8a469d4b1b841bc4dd98a1637649614e778dc239da751c2291cc7398c92b4ea1862e4e42748c7271d213a7e223852e9d3b0c3c4814e9b8a02179274cc1cb07f13a56280868c9d270c44a024e918db619ac747c38b0df13a3613693a69d171b5c38a4e8989de1a32743c4ef0d253a16325950e9d0708a421fc317066d10f621e843e9d03072c3b24e7f8cd61a32738c3171ce139f627093589cf71934ae94e7981fe379273bc26d0c89) (ReplayFast.packedGroup 6 0x18fa2b3c3a10acd0ae637f82b90ce14ebea72947d098d0cc60198031066140ce28b8537023a046415d810d20654e9613683090cc20e2414453a3847a41d2289c58b08aa144ca81539780621474963d055258e15ca11cc5f30472540a18ec31d01ee0ce29c9c3c3238242e29c2cdc3270a38029c8c251050d4e3e251866ea70f07e42ab5385890e37fa9bcc14306ed4dce42b96390d3e183a9b2c57124f5082e100820b066d4d4e3649353087d4d8e307869f066d4d869b7875ea6bb343c07f8ab6a69f17a4758534d83f240629a3c0ff15794d163649152a67b2b7c07f8d56a67701fc0408674a6731aec35e93e6a12f461c84b835123d94cde04582d0a66b0bc4a2d532d8d7a0edca41532b86325102991c0f52b41457639283af07b252e215dd055057615ca747c7210cb2457434646db8db63a3a98ec4eb293d4c5e36e8640a62b16042b94e5180b601740308e5085f30be49e9519b8d7a466a989c5972c954a86363859325413cf606b81a31e794ac694b850b256143861e6831f07493fce2fa86709e8b43847f98f44a61f163429b5307870251ca982c50128fd43860b98f44a18b479c313917aa0e71ab48394c7980ee01d48704c259a0e31e41e68c248a87137c2a150c1834a1dca7f5c4e508f53fa692883bd27493f7e1c2826d05113d76b0395c09e933d240b8816d1eb93d267a4817321893d667ac8f1e9fbb3f740b78fe89eb33fac0b78fde9e8b3d640b68f449fe705c48604fe39fe63c9c0b78fe2a19305cc0b890c8a5f700f403552f981ba04ba97bc0dd02ad4bd61d88198a5cf55bc14f4955870a54320eec95503b94b8eab792a485f34f5417c52db863e0e9a963c1c102c14b1603b80751e854af630a92388e6b0b6c39a52bb957e2adc2cb8ab4a53f17b432d861aa53b2024236929b801e00549a44e7d85aa39f293ac4e109aa172a1adc05d00be0d6a938c3af060e0b22933c64d0c5d432e3c0873b0a22432a930c3af07364072929c4a920a9490e2be85af0ae914ce2999296a48307b41d89018a477133c27a523980aa093a21ac395086948de84f803502160d1221ac2451dde49c430d8347086a014c0858034a46b55dc38751178d7e445a919c5f50c8148c61499442a45f39b4337522d8a0a4e1a903c1e507ae104a8fbc3ad23ed0e3e1c78a9a892f1cbc18786670d1d0e3e1c78adb1552125c44087d5242208841229206871f0e3c55449b1895a15ca1c7c707092e22043ea867714b60e3c53989b1044248b24d8c707092e220433b8a5b071e29cc1d7830f0fd226c44ce82c9011e0a4c9178385150e48c41e68a9aa463510c54d522f875e1cbc3a584152b9a13f448b438f875e0c3c397838f047a412c9bc841528e606e417883eca45b4e7454d52118cce530224bc49715ba481456f93b10ca22ada902c30f2409481e9ce8a72892f125c56f8e8527614816395936ca407192ca6051f986fe4baa8fbc37f28e547961d7830b0e5e10628f1c05521a1077e37f86fd0232077a85ac6cf216947862ae90cea1871b3c86192d0a3bf06d403e80cf269d06360c69484a3bb06e499d51db80b64c728ecc63908ed44ce01d80d902da055c899806aa3af135c213846a881303640d08156843b0a7c10e866e87ff10241ff8704a3ab06c4a1951d38bde19c28e0d1c10fe90bf62bf82fca3871c94750c3b10d7a520a145c6c905163a828d7d591275146a62c885cca12b4ecc92d4fe18e421c62721c6c71fc102f68d791a9017a390c1c491c29c8746a48d780bd1362496c43f925d1c863bf41cd8986817b26c492d887f24ba002405e80b90b86474c84a89c6a3a726c400489c724b621fc92e800900ca018c9cf83bb06e6250a84ac0650b3a42549cf51a99c8226c48d4839ca12b42548c2428b84420a2a8e4c31f2bb5471e33882932975471624c866ea38700244a151c18fd246c28ddc4ef1d3946e60a993c2a36f03fc96151b58b064a9a8d8c319074d46be00489aaa35b142c2a3509580c60d4484a51ab83aa4e1403551a9801226ac2ce89c6a34f0c1c14351a5a7664c128d0c0ff0a5d26c600489b086f3019403186b30d560de28cfc3190e8d467674b862b1d91466e2bf8704a3331c84af45197863e0ef41ab51958e5e0c2c347519387660c9c1c183448f6f08043db8320821f160c0875179812e41aa83ac3b520e9412e1d6904a89831cc426050618b0641828bbc05d268d45d62679206a2e301d499a516d8346432a8b5c48d22cf00fc0354871a7c2121c94588710026000caa0516580ea590a514ca29275145861588e22a29b1c8c2be914c8bef17dc23a515f847a0b424cfc3b3133d457637a95af0cb25034347515b81fe4ea28acc3b30e0945562da85e483f707ec8a85153a9a61ba28a8c3dd07b603128a6c5af0bc93fbe7f790b8a297165c96850a38ce2173c32450658cce41941da82452146186c3598149069145261db80970482387a8a3c07b01021322892c07d010215e2843c13906f13e3622a861888b311647c65065a28e199c77785ef0c32186c22c822129e212dc25784a32292421c892838920c9421e04090d1210e031470d831101a545261818690a28f163c8a2c6bb2c09450e12094c0a2831b84136864088a717c42298618a27f0ec40fa9328a27b064ca90814ca2771acc3558376a273099410f513782960a32899c7410ea5))) (q (ReplayFast.packedGroup 6 0x6c40d181af1e4a3c3c78d84ed0f4d10de02e805f29e63c2a0e1c4d505ce1db2036ce0500da10dc79181c31e3e0304246956a80db10dc791806d099e3c840e1949080db38140368f0f086e3c8cac08f25033f01bc3ad8825111901b643d860b1e26067c0da81b91c0a3c3478d807505c601b243dc62103863c7c21b80c108fa539421784c4838710dc791887b1e1606dc78781bd1e1a01d40cf860b1e26017c0e18f1b05c607147928e05090e49ca43dc4371e4613443058f13033e21ec2a08f25038e070478d8f0d2a5e0b8c1a8807522ed21ee21b8f2310f63c3c26888711c0921ee21b8f2309a2182c78981b5037606e47868f251e36150443d44379c0a182c789805f033e10dc793889f1e3606fc0e38f0d1e4a01d44e68f1f253a3c6414282051e2e3c7416b9539807e4cfa94ec4e11e51273644f8f1b037e3c3403a81c71e4a070c785952f086e3c9c3058f13033e13742a0899520524a2c78b875727a64a7244fc4371e4e54e444f8f0b036e3c3c0de8f0d00ea0714792860b1e260b8c02f819f110a3ca44e687caa53b0a04788489f8c163c4c0cf8868886f561c3058f13033e10dc78f862709124a741718f1b113e4cc40374437886e3c8403c860b1e26561c0cf95671e5110de21b80c108e9561ea478f28ab03182c789819f038a071c78588691e355576a728f208c171954702955d0eb21f44ac08f1b0c163c2c0db8f0f07e255dc794558183863c2c305c60b1e51227e0cf81c3037e071c785952f113e3c92abbc2db05fd5576aae8f2727a309dc9e8555d81824e640378f1d091255063d08f1ea91f137c26d948f1e3d217e2a0846e8c17182c7028f1b05ce557478781b503763c3479284e110bd195685e8f168c17071c79284e1037e3c3403a819f0182381432a82db0c165502aaece051e3642f478b88850f9e52149c193d1a7a63c4285ec2791e31217e03a819f2aba4f3a32ad0bd2aee3c7a305c0c1017e381417082e705b63c5478d8f170432070c0df81c71e163c34a978f2504e63c4401e940127a21d443ac834d0efa217c13889950c423c7c3d08f1d0c16123c32a557780ea4f3c01f956b8f423c72ab3c05b05ca1894ab2d3491007214c0028802a897019cab980c52a620b4c17982ed1e2a3c4c78b820904c2096c3dc886b28954dee17284cd09da139427486831e4a3c8c790849126f6168c27c5561838604f2aaec03d2a19556609681a302963c3aaa6c3891e315506793953f84f63c5aa9ccf172a5b0a1478c5529891e549e23e842f1e3909863128f28826b06bc02e8351026a1db49c087b30022098209ac00b001a04d2a92c2f329363c4aa0bcf0b06da3c6a0edc5c703b503b61b6813d01d603b217cc2d50546505c17c551f8a825362939c4d324e5543678c82751e2154260b58160aa0f069416c885285bf01dc16f54f5a7b654a21b2cf1906ca3c2aa79c36d1e2553be0a18f0aa5f70d7470294b325f553a601e94a4a9b304f478554d380220962a59c4871c0952be15182faa9530b8414a95390cfd0d861b08f18a01301dc80454a79e2a528ea8e8f0ca8cf01546e2819f034e06940d181a11e4a3c6c7858f0d09ce1754031807d01d2170c2de95210e2615bc1b5928528cd528612f93410f160004401549b9c0a526617284870a85525e16b805f26924d640ff820905424a9478a5491a5063c7a40cc001001a2062a47d2831e414dee03c84cf00d9216e3a8806e81130b6c31184d126f60b6c04482fb0c46121442d86770ca9022616d80890f95204e78b82db090e150c7898813290b09d478c48139e2e5214793848705b63c4401e806b0ea202264098088a90b0b6c24385431e26520e13e8f18a8fb051478c5467a7b600d2a2ec62b0842137c2385457aa0246c2a28c3b72549022e1db808b03391dbe39080c50ede57b23f8ce7b0fe2499aa23c9f71a01510666c83c3192532fe58394410cee5112612cc25197e0ef4634544598ca340c1de8cbaa88319dca1fd43f18460f3463b543f878e0f0c6084c13984a0f1c6094b07960e2c2458e83cd16812c1e5838b1b077a2cba04fc09f052142ee83790baa87b495c632543798420f3463a52678bd2499aa19ccdd155a03fc5df50b38b0642caa17c58f09855086af8923a939b1384429482189ea2734410541f80a6049a9e4d3c9059d4ce60279338a8374e142429419892236eaa07c43108b5004e009846aa813087433952d98a1a4b642af510b8cee111c88553ff87860f1c6074567a7fe159aa01c67716614ffe9ff8fd70baa500a857c3c7215d501e6208c99077a337aa02cca5189a0ef467542e985d21a3aa01c6ad09ce4a042e181c124a53eb63668faca7ff1c9c34649df93be094a9f8c6771615407e285901f0a4d304e1e18c128db71c9c36d53eb8aaa16ea91ec01f0066116a780cf01091248f29f2c1d326054f86136828ea7bf15440fe53d9a4ae4adc92853d78b1611548a353d580f601fca2b53c9803600ac9e44f5d9eba1cca9e4c309049d4f1e040807b098d43ae358933a816f02dc059808100fa43aa483c3090d1d2186ad689068caf00e432b806b10c21d6a7f7c3191fdd3d663ea843e9e973d2c7ac460b9e22182c78e457b810201f4356857b0afa15e29e2c16f03ad4ee629a845a85bf0b7c3b646458dc219129d9c3af2971191613686450d660dd231fc6dd0bea) (q (ReplayFast.packedGroup 6 0xf4266800700da52940358f210ea213ac39c8f2508de217c1b2951e84033ca4702806d05ca00ac9fd8f151ffe1e2c3a882011e3e137c1b642019c0a54a4702806b007e549a015c2e51c0a13341b68f1f0056082478a955304023c421b6c48908210d86789949b1e510b7e0d381b129de3c3a135cf1704d6084410c8f1127163c52135c4e91e4213b47928f2904e209ac70282038922080a135c1b10366505a101c05b00f20b6c266876883b714e40ed8f1d29ca00fca108f2083b7124479386392891005e1c48412802b1e2c39c8017002a548a09ad52d1e4d03c6787814b1e3103b69c480ed01e23c52076c4db2a7e086403f8079000e0bd40768277249a0db421b8f0b10a606a4786955b254a514416840ed85e6019439c807900da371431086390c6618dc78f8061084e214c23680ed1e161dd40d18f251e1e52cca058f2281e354fc101887a8047069caaf400f90d23c4a003c26b1e3e1f34794826b1e3e001c789862b001e3c9409a80f128fa3c2c30580230052200c0d18f0f28163814a4c8f22826b03c40038f1304d63c7ca3e8f0b0c163ca431581351e360bc478a95251ffe3c8c3dc880b2ac6517416f40f184d63c7ca3e8f0b000e3c4c0078f250f9e3c3406a8023005203c40d181af02563c3c78d85d91c0a11c47948f210c56109c0ed940b1e4621b4403928b2ab23c620edc5d9015e030c3c2927b07b6057445240f1800e3c4c1358f1f06c23c6c07882ed05e23c5c78a8f2900ee08247c440f181e2076c79440f1a8fa3c2c078834d06c23c6c1358f1f00ba182c3b6938306de001c78987cf1e1a51f4785805d0c1600bc80493491e2a0804952951d1e22554c15083ef263e3c5a1b7c46700de38121b0d47d1e16001c789835101e33ca407880071e2609ac78f860b0c564d040edc26b1e3e001c789862b001e3c943e78f0d004600a4036807700f20e4c78a8f2109d615c4062903b0cda37e2078c0071e26003c79287cf1e1a09ac78f806d018603c403b80791e2a3c842b88f290b8a19b43158df9072503c60038f1328fa3c2c02e860b0eda1ecc794826b1e3e182c315825e800f003c792800705de3c5403b860b05d63c5ca3e8f0b00ba0bcc78d81af0ee620741b088530f3e030c03680f11e1e0fc40d781db0b790d863e78f0d04d63c7c2ac85710ef63c82078c00705de3c5403b860b28fa3c2c02e82f31e3606bc3b9881d0186003c79287cf1e1a09ac78f85d908e249ec79085590ef5001e702826b1e3e51f4785836f001e3c943e78f0d0c160354017846b000e068c0d78f0f1e3617642388f211e5203c48ee881281e3003c79287cf1e1a03c4077802f1b8a1c4c35b83612a9a09c21b0cf2904d63c7c1b7802f0c663c9c1b080890f4e3c5a238c4eb26c911ae1358f1f090e003c79287cf1e1a01b403c80011e4201ac27585710eb616f441293f2800f01748bb8773279e0d34405800704e21884436436f801e3c943e78f0d04d63c7ca3e8f0b00ba182c011802900da3c8ca0584e71e1e068c2ea85bd0ab215c47908079084e1dac40a849e85bf3c842578f1c801f1f3c786859105be003c1a6802f23b23c4c179827106de3c5403b880486df54749cd87252ba9003e8ec8f1305be0bcca3e8f0b036209ac78f85410f9e3c3407880ef0c1603540178dc523aa1e1c405938100ee01e40078f151e4211c431082710cda0dbc35b42df9e3611ac1358f1f01aa51f4785929d23aa1e1c405878123b23c4c0d885410f9e3c34077805d0c1600bc9c082df001e3c5423882ef0c4209c479483770dbe1c244fe446ba53a09ac78f80d528fa3c2c8ea87871016476478981b10a82182c94d846b001e4e0294ed1d91e2651f478581b104d63c7c2a0860b069a3c6413a929b1c0a3c4401e806b0eb64a748ed880b0c42596a94dc27d1e4e122470252738c56200a8ecd47d1e1606c41358f1f0a82182c40188098c563ca2402d47d1e16182c0d8826b1e3e150406a934a9007202494d84708f9f3ca41358f1f09be1f3c789947d1e1606a403a805d0c164eb49928017100638123e7c7cf28fa3c2c0d4807504d63c7c3058f291e3209f47938e050c4620124e6c4e70baa16f23e7c26b1e3e1f3626f8f2884d751f4785805d0c1637148ec92730c4227343e68f131e521f3c786807503524eb43e8884504d63c6c85e8f172aee0f1c341426ba8fa3c2c02e89cd1b8a49cc3e68f130f9e3c340d4860b00ea3ca4135862123b20d3403683ed0e0e1dc23e7c0ef01e218ea3e6d47d1e1600c43e681b11e4a13b423a47cda8fa3c2c8ec83511e36182c9398621139a4dec1a6806d1e321f34a358f168f9b182c4e692730c42402478a947d1e1647641a88f1b069a525c3e6807507de528a3e6d49705fe00343e687cea6f70bc48048f14939b13344e6529d8c16493478a807723b549ce0188478a3b327342768f2528fa3c2c26681b101aa182c2748f2100f245da4e6c03108e9227e8ec8f26911b42f4789463d86a2096231dc63b0c7a1ada43dc2771e21182e3058f288f4f3c7c13882730c4209ec7888e0529d23c9a305c60b05b61952305cf1309ab0b9479442678e2a1aac337402b8c4a0b9412d87b9104a21ac9bd4025805e01b4a6c8621004a099c7894025804a07fc172802b00ee3c541098f111c0a096c3c5875127a500ae17284d503fe4d22012c02b004a) (ReplayFast.packedGroup 6 0x51f47858e0500b64cfc01b8003007e00f48bb8f1d1e220d34055400ba8fa3c2c00a80af1c0a001c0368dc500ee01e403a809b0002002c78a8f211e1a500410c955b0ea24a94931877d0ad604b404583ff285100160158f1700d20fbc3aa8e052802028c000800480d3003ca3e8f0b002a3814034800503463c3c1ae80a30eb6209407880891e3d03c600a947d1e16068c787835d09ea0054a3e8f0b03463c3c1ae81b11e4a381424685391e39028e00a947d1e16068c787835d03623c94702916b00de3c74a5985391e3d00160158f1728fa3c2c00a80b11c0a016c429876d267e40a43a887b3000a01bc12d84670c4211ec78f4069a8fa3c2c702807700ea026c78a8f0d11a24cca015c00f28fa3c2c00a8e05019a3c3c0d193331e320d34200802500ee01d4a534025a8fa3c2c00a80cd1e1e068c0688f230162381402d8853267e1d4401f806f1e3a121caa0400fa8fa3c2c7028f1b035e003c32a8e0528fa3c2c78d81af001e0094a3e8f0b1e3606bc702805b0056214c3a880691e3a028c01b803d1e2202ae1088015015e02ac0548e05000e09c4310803521a210bc79082771e3e224479340a3a8fa3c2c78d81af1c0a016c015933e80d3381401f806880573c6ca3e8f0b000200340158f1100d21d443c5863d290a3c4a034d4011c0900ae03c8f2128fa3c2c78d801500563c3c0348f1306a20c843c5875125f65242034c0151e3600ac78780cf05ea3c6413e86908057381403a8f0d0002001c036950900d10096a3e8f0b1e3606bc00a80ab1c0a001c1a680251e2600ac03b807900163c54790821901463c748f180d31e2103b62ec847081a704b499893d2814700ac0058001069a51f478581af002a38140518f1701a23c8c246957100d5028e01580751e1a01dc78a800b069a51f478580151c0a001c03680a306ba3c3c1f895092775028e05187590fa20bec15085ce814745ac702402b869a51f478581af1c0a016c429876d0ea21e7c3c080a3005645ac78e40a3a8fa3c2c0d78015000e01b4791835d01a23c3c78b880107e23c34a8481d4805751f478581af1c0a016c00a88530ea202c405580a9000e371427790bd01a63c641af836700563c4401e92fb23b63c7c248889e80570844a7a4025a8fa3c2c78d81af10d2381200ac0a31e3e03c400a84ed05be3c9200ac0a31e3e00540158f1301e2009478581af1e36561c03680671e52512c79395311e2a0b5c09a87590fa252bc78c82831e2100960768f2301463c7c00a802b1e260b5c702800700da04f41a681350ea21e2c12c825f000a1884a7284771e42009478e413581da3c8c0518f1f1c0a45acab540f181da3c8cac380a31e3e00540158f1305ae38140788f1d007e12348ed881900f21884aae40f181463c7c21780a31e3e11d4702805b002a00ac78982d701463c7c2748f2109da3c94aaf87cb05fe0fbc09a8f1500da03c478d82030e0e538a101c01500563c4c16b8e0500b6561c0518f1f09d23c8403c877310d61a0479440f1802a00ac78982d71c0a016c0518f1f09d23c842768f252abe1f2c44280f0826b03b4791958701463c7c00a802b1e260b5c702805b00da01dc10490092ad21db431087c3108a4e0c8b58f1d085e11f479480c30e6a0a5c34083ef078650ac78d40ed81463c7c70281350c4216fc78e803f2cb2028c78f84e5026a188423e841f01da3c84ac3849c8403068c78741359e52028c78f84e500da019c10081352a623c540158f132b0e005416b873c840303b47908079040200540158f1305ae03b479080791c0a016cac380a31e3e18842df95391e390806ac3801500563c4c16b8e0500b6559209acf1b09ca01b40d981a51e4a3c3ca2485db2b5e170a076d491014703b4051947d026903b6003806d01da0d34a6c8201034603c2076c02b1e2603b479188091c0a005416b825f0f7221ac1008f290822120c78e94751e22519c78781431e1606c479284e70f0a1c1c341420180563c4c404801505ae3814003806d026a04f41a694a0826b3ca409a86211c0a00540158f131e1603b479182d700da150c26f9273001240242a08f151e4a175427385c32a6256ba09ac01500563c4c16b8e0500b63ca431584df07265592076c02b06c10226a4c8f28805700ac1778f15002a52149c58f1080570194036802b1e464d4479080ed01123c7a076c02b1e46019403684e501d902260158f2300ca01b40448f2509ce03b6ab980c481130054702808909123c9c79482df05b6381402d90f50ea24f42044c4d700f2005470280891e4e3ca416d80ed23b600f443d40ed9c0a06cc78d80ed10b5022600a8e051e52188c16d82df112100ae032801505ea01b4a418f272ae60314015826b01123c7a015ce051e4e0054003806d026a3c7c27684e91e523c94790826d027a00ac1014135802a02260448f28805706c478540159e2e005409a4025891a508200ac88d04c23814012806500ce3c4c78f84891e3209fc788803d00d61d4400a8f28804b3ca4ab9864b1c0a01b410080251e26190c01593fb018a3c5417680771ffe3c6c3d9878b0ea201bc702848f1e3a14e4a4787ab1e4900961008f292ae601b49fb80251e3e09cc1b28f10804b13341759573000e01b443984731e460db401b928704de00921b6ce0505d655cc03688731e461244a9a4201840222321b2ce050912)))) (q (q (ReplayFast.packedGroup 6 0x1c0c55e9033076e145c381884f088213a2819cae508aa08e4819484f876e2b3432784a929ee164493d8ddb09de172c4279246a4f70b04339483595ae143c2c98abd0632507497685e70bd220d457287d5273a0884a81527383a6054c3f3526782a640a25cec293075129a65db8a6902a62e72932c66b0acd481e0e08164a3f31fac4159592a3c7198434747e7877a1f9c81447af82a6348a021c04326aa1eba8eed0af1919476e2c892dea19319844a84e499c924b4a7b2d0c91eca05b47a751d9878644ca48fc653123e3b628eac6ff2bd207dc7f94f898b2e3e228e0d1c107e945de15c915d895e19ba8acc2dd04120a52165c07b059544ce1fa93b7276140be149902ea22f00c40108126a20f088482750f5a1e20cf25c5cb8b14fa03fc60450f1975e2a8407f8c98a18703fc83750bd80aa4fb2548d013152142ce118823f0069404e8098aaf079a29fa837d3012b25415e8788bae971b2e749c68b8ca05f0bd4165502b8786441c87c47f18d8a1fc2814c3bd25b5404e1e183bd151d403e0e990b8a013111c0ca500197e229d40e98bba9fff140434a4633877a0c7c31987329ed303fc7b44fed992646dc54e4fd986120a1a46bc22111ad3f260b690b88677562c19d4f8987864c323acc5ef0eb13da60e98fee9e733574794ce7915cd3c9ea1f94449e4b053ca7e4f23878646c2790c0eb2ac13c7e07781669e3b143c2d285469e370f349cf4f19879a4b4278bc6c70a1e164c373900f0a8d3c569418f138d6619ba788c6c90d863132787d08f1b250436086811d00693c360d093c48a8719ac2a14f0b834244ca75cc6cd1d713ad625293969d371b14933495192a256ba4f4c0bf13d10db6353836c86df1cbc1b74e1f8b1640aa702c395274537e61c2915c9b8b17d498b4217842e4af26c1c03900d510260b684089a7f0e1c9034d178e0e415a207c6e5081d288e2bf94d6941701cc96249fd8d8e3ad200cc6c5003125464a8901293d30f6c7e4440f8d86103a2fcc32d0bf1279621784390a6d26f668b8d2b0b3a348a483d283040a131a04fc09f051d08062b88200920306a497c48d183ca104a3d9c7810f66534ca444407876e43921fec3fd080e1c123b8c1b30e121dc2462d62923f50db635586b306d9227e85c93b725c122462e5855f09de1264a17488d82720532442c50b1c2d21ee2ce935a90e70f0ca7c48718cca3f5a436c59d1dfa288c96f4869910639ea2dbc5b72bd9213e407884e8a9314242a481f290bf0edca76446b876211aa42dc1d31eb910ae48b91e509de10aa40cc6cd07864efcb03870e90271434ac98561101303d48004807a506130a402c1ef2b9d200eb01825285f31af417c47cf8e5a161c74d47cd87be57a23dec4551b811ee61d7872f29711eae22d804f24fd1e9e039805b1fd90e0e1c1923702364baa042c1a701091e162dc87850aee15cc0df86ad0e391e7e06285b70eea1e1637e82668eeb521c2bb47598cce23123aac0770f791cf602993b88513094417a82888e6b0c6419d42f385e609c2389d30314163f4a341c15325b51a060b6959283ef0eec0fb4655863e21d2296c8290a5a21d231ec60510e918ee5878e9116d118e62f386708c6f01a435892528c67430c44b889d0faa1fa43fd93a921724f2c87c460bab364b822dfc3c3273d16c626888708ad7068c0eb45438e4e241a297c5e90da21a8a274c51709520aec29b44d589e2168477340378bde01a445087a9009a0afc01b449d912e11de3f4883d261111ce0b08167038215ca238c083054a43fa21dc43b08e911be029944c88db013ca26446b870e55ea21bc3bd079a334221ac4d92a75106e028804d03351066a4a91d6882302a405981fc88031cb41d9839103f226f21bbc327222e40ba1b7c3af23350db621d847886d3302c60e4367a0de31aa1b2d08f1b3d0d862d890b286bf12a4339435d897e50e219cc5bb038e56ba190c72d24c90be6396890085df08fc70f42df8e420c0c347429788ae0d8a137c3ad2a2909861d691f700a247e212fc3270706046c1a341f785260e920b4c1690d8e35920b4c6c702d22f6c3648c430d8a35a412d8f391ace19dc5b0416984be1b1c3648c430d821c8c38b86c51ad23ce46b387150b6a27a44f285b307be03140fb838904c203d40a681690ba6154469f80ff0cee2b145b0826b876e065a130c6c90d8e097c62183890d821c8c38b83d919c21b146b4826d07761a6c19c87d50fea0fcc17a8661051d097e36186c71ad9096e1d9823d260d086604084eb2aa908466b4859d1b05080e3818416840307047ec41f38d5a1ad41bb41db85ba40220eac6670869065607f93010a5d04d62c080f0825b0ad40ca833681e31afc8ac40ab876a533a051c2931c15026e20d8156811316347b4406d8cee2df2034c4a90ce900de04c80cb254500ae0658098804b1acc3558374802b09044a4400f87621062005c3ad23f1001e02790d0800b128ca4f4003800e3c4c85e8003000a3c5a003c4d50005001616d8f288007561ca3e8f0b00060804001800f000a3c4c0058025000e0da40158f1f002a0d7470288131e5100ae00a835d28fa3c2c0d88f2503523c347028dc503b607cc31d4007802a000ca3e8f0b03523c3400780051e26002c0128f17015e3814003806d00563c5417c950c8057556c0f8951c8007003c0028f130016) (q (ReplayFast.packedGroup 6 0x4aac48149b587061c4e0048f5b06163bc4481928f0a0a13f42589151136a19ba1c1c3831a221c4c558c67716851c4e1c18c7f1c862ac468681531a26258c6878fcd1a150e0e1c18daf0e26375c7208e2b280619dc5298b4902a639242c98b449f7b1264a4f4e2b999638ac6964dd78e26375c720cd250cee2d1a6ebc7131b5e390433b8b4f1692375c5a24f338c1a181c6e84e419a6a34b468d8dd78a1a496c2c98881111220a441e8851138f094c22088908e2736bc1c18e4106ba390c3898d29178a39e455a471380121c84ab9871306121a4c28284b10ce619bc13382990d561dbc0e387e48e271c4c5d88cc91546331407f81531f7a12646eb4713938e2f2c69888bf157a347c0e98712938f271c0a98f331cf239242c98bc29e672f1c9ae8de4938f14345358ab306321b1c92d88811052271c43a4ef1801255cc39086a50d4e0c243f287150ce248bc34981c705e24f8a721c009076e1c8493783092b12570c35386a50fca48bc14c8693245a1c524ddc3b7012e45e40cd84991e650d761d9872101e21afc4dd83090d260d748af49bb8e4226ec258868c9c83349469a8ccb1a5a39045e48e791bca2ae407a858f076e025c032830903360b34110814f052627fa720c721206e38ae55c81531c92164c68d4daf8012565c2c385010e421a4c6d785b50b663a4a6e9c5f5214536be39085e50f1e1c5436f954e92c71404437c7211b5d0fae2c894d08707321c6458c6d267e320c286886f190a0e0c5cf8e7915260edc04b83091c56192c46f43838012258c390903707662a4c0e992f9020e0e0c60386c92a863bc41dd83ea90df1c84280858701e22e7c4378e79152521be04b81ef100a16d44374461809e11826d6c655138f180c12942cf812e0b3a4dfc319003126c646f89b10d1926ee00487210d1a237cab982670cde50344dac6ab0fc926c600486df2bd2503438a49ab8f564a8a4d3c1d304dd246e0049303136200d2489c6ab116d1f2600487c8917f4d1c68948b78b5e51e23a2c00920890e76255879e861b0e6c20941618b0212a4a7b857724da147c0b0426fa5aa174205ec03f2c4d0196004809706f20c04186858f29fe066c48d84fd094641da004c0090aaa0e742c88e8b0179018e210844a8013018c18788b70aa2018c1cd8e41122622dc031806500120a1c1378221117d09be031826f048a1d124c3c72f24bd244e72088b700c6019400482870442047c45fc0bd1226580489148b7916e0e6c03148b78aae39040318065117e00244d388b7050e261c1108dad1225261e0318731075a56a245fc73107624d9a1a4c8bf0691204e2cb881292bf142cad349438afa53ea465c57f2a3122fe35a8536815708f40554067877a4424928406380c60e24033428b876e0b22033c0630012019c1d089be80cf018c45f80091286019c333806511960a2a4a2c2211cc5232e03180091286019c13f921080cf00244da80670d92261c37488810fd24d4c004895f077a49449c5874880cf002403380650c96193432189ba917f0e544654379876e535205dc7231f8902e61dd878e80c702e40318dd30176047c45f8e411ba603d40048945135502ee4658063017239046e980f5001226ac721895e80c702e472089870396002405d806500c60dcc1bc83bb0012019c03283f52bbe1fdc3258883224e1bac36289ba817702ec4a143eb8b221e3a05dc0091c8a257a05cc0b90cd6582a05cc66b017602e44bd83eb130e25ec03380650012250c4e383c70e4e469c37c86d9218a26ea92cc1d329f127ce28589f2a34f01940319096a0c7544435894f69e2707c483148f18a2e49623a2c32b073601942a88553017a580400488cb1c82250c4da8e631d4608848d388f086570e6c35e874504de55cc96986b50d5e1acc1958f13203602ec97386709e270e6c96987450d6a1acc1d693331e2610c429b86fd07360c3c20a9341a54a19c2789cf130e894cfe33b8b1ea6670ca43a2453d88aa162c29e5331838e57541f252c595a22b1c2d28ae0923701f448d4f679ece4b145f351a1a09e116a19dd1a101fe0cea7a6c07300f23d324facd971aee356c4fa8da4a63f054c80340b381660fa2788c6c71e214c7692a8536a62f143c66a53098d6e4c0e28f851d00694c062838692a5f7119c7a552f98bfa0a6c33852d3876656ca809cc3118b6119c6224a919522404c55052c597ee16945ee4ef59dea366295ec5970b26348294ed59b0dcd497e35e9458a24b495c92f8e1ca1d743ac892503387c647a278fd48b1e3e02e42c08eb5213d3eee03b82d50ed9237e390868e804f131c01384c2906b0edc55e83b7253a2ba43ac8ae5106a2b0422388df293e12a48198ad71f761faa46fc3b70eb22b9441a8ac1088e2b3494e8ae90a160ecc53c8a9f0632237cad386cd21922bb294ec3b70eb22b9456688351582142c1d98a79153e0c6436885e90e8e209c4e98abca4634c742de5033876e2a7c1d78aad076629e48198aed1fe60f0c9185139853617f489c4835906a1bfc18493a0a53710ec324527b829e47028eac50f0b265072819c3b3076e29e454f8319075e2ab42f391d50ce23fc454648db865e504241ac835076e0ebc5568adf11be2a7c56686ff0cc20c244a8869515da13bc36683c310f5213e2fe821e906b0edc5748adf153e0ecc53c8acd106a0edc56f88db11be) (ReplayFast.packedGroup 6 0x163492b8e451102072c3f492db0232053c0cb826b076a2d447518bcc9c0b30b41c184371c56381485790371992391c66250af9c0a0e0c21b8c2d1c5607bc6938866a06f05ac750c31f24ae219c892889f1fce220444584e10fd21fec87090f9277e0b548b84e598b2218ca702c383086e30b47158c8718fe31b499f8e05173e38f46f281cb01ea53fa715c383191a34dc66892571c8a22040e587e90cee4b6c5a8814f076e36be04b858f033130b61c1843707ca30dc6198c2d03de19dc58580fd29fe05246f74d278b221f3a616cc311c8e30b2692c3cd24ba4df4968859125b6053c17e4abb8b0a5742007c73103ea003a55ac7312b512ace9d888810fd227ee9c690e1029e0a4c31b41db879a0c7c361912524ae3914440887f10ce069c3f487df09c243840ed8356937f161c07849bb8b1e26ea434ce591a491ebe22d843124fd10de3d78c190f5e10dc63647afa3ba0ef48578c368edf430ca4f43fd8fca0f6c1ee87210d7a162c18983fd0edd0e0e4a383828c7b2ac47454383870634d44fd8dd686270c4c95f43838c7a1c841c187af0cee21a44df9127168d21a631e87af0cee0e0c3908ea110d227ec58f8153207e2d247e68b4493f718f41c18721137f0ebc92f496387764e02434c71314a51ebe31e87210706321c9cd8ea115720e74999463d8c7a34d4390838319164e6c69887af17960c6433b8b4f265a0e7455e8d291a3e22e428791b91a7220fc2f489fa8f5f18f469a867706ba2d3a31ec721070618f46658c6d0cee497c59883b712c60e745518cc5199222e466391b9199a21a441f463d9c560e0c6d78677273618f457a8b1f224e0c645a38b451172143c00c8b4c8c7b1c849969037218a18f41ce872124be162cab992f9020e04343d788b91a5e349c9db8d1c91731bd419c92308f5f39ec4df8881111614243f487fb0a6e45dc35587e507764b343d791b08c7b0c64390932d11720e7455d8ab515661b1c92d850f253a18f444050c58e424cb45498c8503a60e74641879f190140de390932d173e29ac1ce8bc502a64d92558c5b3156136be71583830e42321c5e48319206e36bc92f91271a5a0ee469281191a364d24363925b0a1e164c0a7879f1102222443a81cb107a21442f38193112212dc33750378e420e0c996939b157234b40e993970b224312715c721070640dc66586771c56497a81bd0372736466c1c193a30cee2d2458f9127168e2d149dbc1531f994e8e390858b01e1466e81b939b1a5a321c0e9919b190e449c999cd2502a64cca8cdc383023e1c841d9919b1a4a054c8c987e718654e6e2a88382a72f34b484a8d1aa713575c2b2503787064e2455c8677206d4e2639092eea7030e6c9d9432b823e0caa9bdc50f269d0d2614b8034846f0ecc29b83490a361464124823700691c7636e871ca6cf55cc8a85365978e2f0c7e68bc4a6bb10fc961822101ea3a629aac7d50c120cda9a8c14303e53a66a7f8e9906f14d1e9a38bca859f0edc1675349a66634d28a0c6b122814a6e35886b525354d1e1148b4e9ec306fc7b052ef8b1a1af497750398e4a40e2999cd2d1a363f346925039a072490a98ec30906f10026004931ca6130024984530380124c0a859c00921650436004810c9d27002474941d58012075210cc00904310dde0048376a5eb00249a840078012001a973c00929e91dbe004876ea123002484852d580125372747c0091d1d4546004915083f700240fd51df8012477a91bc009246d386e0048e1aa1a30024868509f8012427a281c0090a0542660049098a037002480d4eaf80123aba955c0092b994aa60049556a5470024a98529380124fe282ec00920b949b6004940ca4ab0024a0a524380124aaa11dc0090475031600480c4806b002401a522d801249528d3ca531cf22bd255dc64b0c9a254455d50378e4240dc1ae8a529c1b0a04349479f9fa6213436394ac8707251c1c147858a161b442f495a687070e0c706839d80121c84ab984a906be0e74893878505324fe495f879ea2bf390c893c4a906be544410e86ab22470bc43f250c3a5061922706c383218616de00483b10b061c84ab987050d4a1a9c2db87e51c1a19bc8a88571062607c497a84b30d250e7600480c3016203041ce51098e421e3c38a86ad0d561b7c2ba951d0ce14316390878f0e2a0eec36f95431865430e1c188b70aad244e35f92ee916f16bc45b89130f1e1ab436f86712a3a490a851c4a90aed4116004809729fe1d3c8bc91df0335181e363850b063e411430086072b4d4116363850b0dce220441486550c064a5a80ac3f305260bd4ae14fd5826a2e3a720c221133938ae1d98b3095630024acb85010e4216d49fc8692936b19ac7ea4383928e0e0a3f9c5e906320ef43698eb110ba1f4c3f987eb087e0fcc9c583a489833a446194383936a0e0c5588d10870726d47208383136a342c26090151c563924861867715e9405600483912ae60eb40838fc525260d1408d810b246e1f2410986709f8b1abc35983291de34d043f24e498cee294a715cbc9080641ba260c9b51c820e0c4da84c11c4b34d46ebc677169d13062868721206e130433b8af508ca405458544c180121c842c783b10e0a1a9493589b9098219c43f287150cde27a41ee84eb018a38949544d0ba67e321a260c0090e420ec42c787050d4a1404a3d84c10b6a))) (q (ReplayFast.packedGroup 6 0x331e33b8b6699131dbc32686531a761dbc329864d1a5e3a146668c890786391c68e4c7f8afa1c12636c083059930ae0a3904a95671b942ab49c38ca2368a4dfcef51b0107860f08416922702b47e849018d7a145c35b48bf8d7a48b48484125a4da1a32089c125022521a62e181c10af117de321864109da17da236c4c308da131a3d5c5010f564c12423c72d1d291fce36185971f211f1637e868e8f7f0bd434747818cee28723b7c64b0dc209b4919468b8cee2d022d5c0e302cd14be2d296468227044c01a43778dc209b41c4849d0d7e097c1bb449d865e421a200d39d2a364efa1fdc1110011097e121825e845b167411642959b8a09262e78ff2846f3ba482141df8a020de483b874f00aa503a0cac58f2089054616d9358826b0e0c0978d3d1a6a30d464580ab032a2af40a88d31026a08dc0cbc3cd2296165c0a9849c826b04bc1c18d3d1a6a30d464580ab032a2af40a88d311a2604d45e583831a7a0f3468983fb1a3d04d61e6831f03be34a4397833308021cbc09a4151870634f469a8c8b02a22af40cb82379a520dbc6eb4197879a054c8038d1e82a32af46898dd7032e34a42be83af0e5e1c1435386a502a22f2c18f83cd0d9e46dc3e987dd0fbe0d5c1288d1f0a1614bc3b78d3882a31cbc0a84197863e1b3c0a9850d271a1fac3f6885d108217a40cb94aa832b02ac0978c351916065469883831a7a34d411b8bcb1bae0c2c1c18d3d079a570c1bc829304424caa11bc72f046e4bbc6894237863e0f340ef8d290b06244a0efc6cf2296165c2868897246a20f42f48dab032f3ef469c41958156048e1d8934c821f143480693a8815704bc61a83831a7a333c0ca8d3101562af442d859d1a3d02ae09781951a620e0c69e8ccf191630d469a80ab1796043c6898677169e4cb40918d290a2e12a4a7b907709ce077a091c3cd2296165c44b96091fee1fa49c59250821f0f3433b8b4f0b1e0edc04b81971a5212a4a4f8d390fe614242858e5929ed02ae09781951a620e0c69e8ccf191634d461a89c3021e344c2c681230cee2d3c11b8457089e427c055410f876a0f344e18677169e163c4898097032e34a4254810f20ee1a2c97c810706f2092401a4197a02e165c0a78e211eb90656097819717960a546458551157a344c45f819520de110469484a926090a560cb812f070634f464583e5186a34d41e68677169e0a546f780fc852b14045e5872d199e30d40f788050b2205247fb94ff268d065e0978d350e5a054633b89bf169d04be0cb8295120230ac0a8812e880319dc200453b8b2e0c5c8a5889326aa225a200d61f15e905461c192e1110221fc3f4815108020f3496d8d2502a621a41958ea288034b84444885110fe49746438401190a19dc58f836f1906452c51783bb03964792200c5850d7a1cbc33b928d163d0546970887f1526219c2a88d25257504be61589010d920a540cb92e1110221fc3f4925d0fbe2acc20083cd063e219c7e78fe706ae4e3487081510b56181c10484e103621b2433b915929521efc2f487810caa14ec09746079a5a3c6c68d45aba5c222043f490e105264e340a9814f063e21fc3ef86c9079a0d5c4338fcf09c23f9c0d885910b8e31b42d5857d0aea142431c86548b57343433b860722b216ac42387c498db1f546888869236e15f48248bc88803065c14a890118562acc970888910a2220441e88290faa1cbc6438c7f236e2e7c33b8b1f08023214b0f8c830d033e3c3408a2e95670e0c55c8a9310ce39248ca8c2f0c962acc95d4c2f8a02245a615c901052a065c1c18c8d1a6e30bc6154c338cee2d42617c6bd0e5e19dc5a8858b251930ae1c18abf1a6e1b243978d150dd622043ea8829236e2f34b0f8d2b124b14346d6430d83f20c32480c295032e0e0c61b8c33120224941c18e05186d24960cb8295070630dc61989010b0a1af461986772ba22c2a480ca81180e1cbc615890125c230bc44086770faa2c2c8ad8fd492032a046158c070e5e4b8444086770faa2c2c8ad858701e22e3a14ac197070610dc14a8901124a1544970930d18da220443f888b0fd234943fd92db2576054c663900f1a4524961c18551124924061c18c37180e2a0460c889f03a615446184295832e0e0c21b90370d9242bc375888110fe222c3f488290fbe1fec492930d1f9e1384636831f271a4384858835b06ae01d40d480dd04120b7486282951c7a3a84807816d0f764bc46874295998619dc3038295259e2402636cc6d152638fc6424925957e33444928d32a15f40dc3648383086e430c970930d1f9e220443f888b0b2213843f487df0ff642bc18f938d21c242c41ad83570352082416e90c522e20fccab486770f860a528b8ccc30c0e3312862d2e111161fec9868fcf09c2332c1f982a70ea942be8578c6ca1870e0c6468d371a2a181c6905037870610dc61b8c0715023064986889f0b22072c0e987cf18613a8e1e692e111021fa45e2860b1d46510c1108c2d168d38166198c2f06de4fc2617cc310d8630bc2cb86771f222c2c2778916985b0a4c9384197a482065a007c30f001d065e1c18437185a38140cb90c3218a40dc66492e110ce21fc2cb8d25198d34664de85970b4a3462862c5511c09430e1c18437185a38140cb90c3190a391c64050c398da4c342c890af9c7a38ae0e587ce832f0e0c6468d3719a2) (q (ReplayFast.packedGroup 6 0x3cc8de82e906ca090c48942e98d7e0cfc237411382264b943578397068e0d0c37f86ab0cd60ba494a8670872f0d0c37f8113072e19ac1a0810b02360a34926839086cb0d1c3598329267619bc25193331d260a1c9268670822702d42ab40f3a9ca17ec99f40b58aa615440988343023e48ac05587032446115c28c83e507660ed437f86bf246e414437192b5016a044c1a386b70466406c2f38cbf02be4bec1b2814308c203cc7ba88a486cb0534a49813706ca1a3c18183111b56009a1b2c5bb0442110432582771c1a13bc25e8f4726ae41345748365249d4d5e440888710ae203c3078493268f2b242338ae2a5f712bc70652b5aaf210440a6523786860ecc8805223a28e488a915c245114e1acc1a35225848a4842911c0b50a6d244e083845a82bf12a4a7b815f21ee244a894ca91086e0da497d8c129ce739cc9a39128a31b43941434e538186394a770d22b244212247704cfd8c4a188c8c64c0b996a33f41de8c5e86d350141b483cd181631c2787cd3b1a7a193469b421184223c3a780cf010922584c7794f3b9ab2352479d8d509dbf3b7c9128487243d41c676e921d090e488a2fdc5fb0cdd302635f8c7e8697501c83883c3078e3022175c29105d60a321a1c343048608cc8b8866f0bf64ad491b434386960d0c359811b26ad3836706868ca6af45c433753558db24b929a6c6b1267648b29a4cda71b3616746bd5347890644aa99fc47d29ca030ca0451018cc23fcc880949ea66f00c42bf84ad258d4cce05f829f0ce1423e9e08d8c9f033e042ba4211842236442c98d7c9e1f08446ce4365a11e0d9478785931afd4cae5b993178cee362a90ac1ed083946f690a91bd0906123490d5215a42a3b542439212a60b5394a7851cb8062116a8deced708fe3b6a098c32b02610fb60dc83ec875b0eb474b51718102129c8b84fe59fca189431392009fcb45fc311918898574a0c4624417a2c60aa48de43ada2fe121c8c143918ce219cc04087c8868b014c22d41319fca30ac1c8872f075a0d143578131270e0e441d69305082d3f961d6934d0cd6155a17fcfe505fd3ace8e691cb09063aca21dc6350875346637093a6937b34644de92bd1a654c161a2836b02994c0601d803900054bbe13a8640a5ab35dc6c585a51b493f9e7f392ee918b231496a965f1d994bbe768920b090e47fa96ad61b08fe3b1a262c07b01021312967d61124110e5e36c83971e614afe2808ab10ec94aee75a9098a54f0e0c5e64fe18dbe3f8294ec6df04da1bd433085f69f933c8c7e493a89eab306c7aa8a7f0dce03fc440882918364bc460e528da73a303293fc2b307f108ee9eb811f0475249641489248497088428942398a26115411c824b001126eeac9825301ea26ea0f5c1eb011549de03f807b27920b3292cd3d525264cdc0624f25a5be3c940ba435985fa4d5c861412b878a04ac1ac5231877a40a40b69344a2ef144424d50419d261a4a2f8d04122ed07560ea82450d66229a11dc4550be2146411d8362a3bb15c40e0935ea1a31d3c86890769b8b37145fb519b89063b42883c7210d2534561c18d1485d70bac13850cb8e424cb284fc455114117c6a8193d70be2144a032c3b700c93d3639693009e270ebc7894f1d8d9a3c72790c50124ed3ad62c08eb49a6f0e0c69b4d398e4634e270fc0751e990dae1b58f208a33146470f40df81be432a3dbc05f0f6d11c617a847089d31604274465d834e51c228dc65d220e398a05ac6b50a36146480d8346816702d405941138d6a387c1948113052e427a8bbd31719a545c61ca909f22e126ee22089baa2e348dc0178744a2871bfc16450c5863e0eaa861c14f02ed42be61e8b97214b39e454450878d8e1b246234e4bab264bc46b649bf9c9626fa80bc6c90d8a3182612d39d087e3042177c3b701220bba609cc13184928b63629016842308442cb8a2ca09729a45c650498cee2c1a3b8c4e10ee141165868677187940de33b8a4ca02f1b1c3648c48a01b03fc75d4fffaca2419211dc51b04753dd62c58f749fcf4294766848923f53f56257869082bf4c0c0af90549fa303fcac84fbd8e5a3ffa79fc653025d3abe35f83b50641254632589509d47495c44587fb224a138471e90431d43069c9ac4e959a5e2c524d8c0bf1e7d114e4d884529d0b0edca5e419d809a01440ce4e599c360672724c5ed0c8107160e2837c9c430f7c8cc4e058b121cc495345f3848e08d401a45f18be217cc089476f87720be2229c76f0c96450c3b784530dca4194325872d0d763ffc2c3830f298253ec12283b89baf079c0a64dc5974e0f0c5dc4451806a4b5422886188c3f187c2288eae88a71b943b784530aad36b62c98d9c8a7b167496f4453aae6192c22984550a7a18642f9810c9b57141427e80c483fb02c406081fc9a731b7c1f085b50e3134be970888b0ff622043f483c30c16440c9df476f8ede322632588468edf1dbc4d8c7212ae6192c4d8476f991236ac6448d2f0ede194469b4d2f9b5a1dbc3288c891a721c446978bc89a7334e46d64d2f9a5e321a6d6c76f0ca232247428cca9b571dbc3288d2c9a731dbc3288c891a720f0c55c92591a3534e63b786511912321a489c913004d34be970888b0ff622043f483c30c164efc9c594428edf32243b78cb719121dbc7428da31b2a33fc1e18e471ae934462ce81d31481) (ReplayFast.packedGroup 6 0x2c3468c8b110952145c51192532123070455a4eb1861e1cbc9d8888110522bbc57e8af51a322bec75885090a2e3b6457b4eb1a76222043f49253029e4e345784a5f861e1cbc81f93b110fe22043f48a5b14be293452585e91d6234642848a5924a6053c9c68a4ea113074c8994ffd8b3a2b127f8c66123293f7e24c95c49fbb16447e2c3bb1fc108ee11d8ff29ebf220444587d50fd21fec7e44f5787c23a4a79dd2b71cf51cee39d81c29e3f03fc19e860d1cd53c3e2fa90909df70a4c6a5471d8b220eec38e4e9f8bce4712743c2f10ce139b665388cb19213966330950e87db0a641f64e4b888e59522edc30f0cc23f7a27fcf5b0e62245c7a684ff22a21c6c2ed91e49c733d3448184ff26cd270e3728f0f0ca6270a71bc72322a90d462c392be832b0edc0ca42e386a20b8a189c72f062502f602d80bc81bf017406f4e159eae396264cc02b284d1dc6173877087fb55cc1fe491b9932246a706c0ff23f121ee03e8f1e8f671b3443d42e385c61eca6eece6d28112c061cd88d095f32bf457c8fcd15f527ce5778af116022be457b831f0bd227ca55dc6bd1575346674387f2993301f404085768b5b16b42558a2298ff143c8cf4c1d84a64a5c5ed87ad15892d6e64c8bd91aa238e45614b5987620e1c90a4901870a1ee200bc30f002d10f628b857f087a240255ad0f70d2526d61c38ab4802f07e400b499f8b064512430cca704a632423f3d0a116ad1eb607f958f1bba1b9a3b2c4412219132e81c85b50f1d10f6a458f8083cf16d40f385e487d355f4a2f43df86d210dc2338c12872b479c8f484871d890e0616e87ac86ef2d4c5aa8b4316b6491c28792ed09de4c621bac73118fd0d962be8574864f35fc5668ca3032e312a166c0ad1ebd0aee990936922b10a76a72867284bf139c38d410b8216046c01a425b96b22d545ad8eeb1fe10916364831f2b05090e18082f1059a12fc349423b85264f62119c1d30fcd087660e91b91809057e2878ffc827704ec62586d118cd04ee36986d51af5047e6cb8ae503a6340205cd2df03a6164405c83f4816719cc33786ab1c2902ae8ed82fc805700ac09886bf02be02ac015929d023e00aa055c0ab064e1b841368ea51a3204ec05983e906ee030c94d40bb8e463fccaea80bb05321d920afc02b070202ac08fc1310cc256bc390933105be0f8a015c02b1d2200ac4da80aa805700ac10e8711015500ae015821d01560e0412d811f048a0aea08fc11f00560874055825b260e484408d86af0995047e015821d01560e0412d9505245608cc121825f053900ae08f821d01560e0412d95050466090c0af821d01560e04a82823304864d3411d825b064e00ac1b2886109590d96a08813902ca06d40a6423da21e34f210ec395043a08f41d9899f06121acc21e82d0868f1c84ab98dab208108761ca8347064e0dd436f87e507c2087439095731b5638321a3c3470aae449c1ca811f0e420d9411990891c190d1e1ca95970a02161c390834707be16d42d99040868f15441a34e15a2460d02489ce1b22791d16a238da486831c841a087e4868f4b4c7e28745068d000e7a48fdd00050bce17987168ecb16d41f1449d83721c6221ec7210d2612cc337435da1a6498c0e0871a805700ac12d835d0155103e39087e50ce24cd438a4341a8b61c52015d225072a48dc01543299b56130a015c02b04660ca41ca8341023e162c97592230dfe103c70684af0cde19cc9528024881f1bfc10f4341887a0ca401583950dca0aee12182330262097c14e8341021645c4256866f0166009214ed2eb0e0616e42568139093a0dcc355934084bf09cc13b8fbd0aad087e139934280570ca49838703072a541407a8327290210f422981310d7e097c08f810b0576103c2dc87c9095a099410f829d099613bc6d5802b0a0204ec489837309921b9c1dd8499110220a43b288931a8226fc74f89bc8ecb392c79d44cb8e061bfc3498efb1226132a2dcc02d08b6451a256c10700690f7e0a38764857743ac3e48e150d5a0aec25684ab006a099410f829d0a420dcc09d83de8a4338dc8978574887b0ca419383950d7e1b7c39095730fca1c5429082330486383421e926d11be09dc24e4521872a0ca410ed3070e06541436f87e52ae6388419381310d7e097c08f810b072210f42e792e3043a00cc2dc8520865302ac39083950652047c7e28347046638348939088865302ac1ca83290dca1d163a280aaa1131c8428084fd211219c435587e5285a1c52844d551254a41d605f8ef18b7a1e3a3a2c7211c1a1abe28085568b7355cc88484ab0b720f7e7498286865341d4ab983df003e00bc019832907221d141a385cf0e060a1c1468efb0d121cf426543df87be0d1c08d810b0722173c8c643df8d5e1acc77843758dbe0f7c13483749c2b4c241329089043d10f63e48035087a19ba0afd5850a2e4cdc01a857f0aa2057a324c6c70d8a35d2124c6dd0bea385405d82490b6a19241f1928305e251526e9c6dd293e4a0c6e9501b8a0258d44234ff18bd219527a3c677163102ae1ca80aa9817302c9ff94368bf723f49ac446fa1721fd43f48ff123a511860ae87c8872f164483143438cee2d7a174d4e50cdd0756061827082274a0ca4f40ab822602acacb81d4816b3fac34640ab868602d40898555246e1b8c09883e501560ecc65f85010766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec45c8a2d06a20f4c37488811112222c0af88510ff602e21e9cbb714d23f345da435197ce2e545398bb9174e1b240a986e9256e40a217dc72106a22ac4280878f2a961a4a06ac1e906ee14b406a843d05f60f4c29d85c303a61a0c3649353062e4d143748605077a220443a8cad0fd2143c340468383a6315c60b879f02a60da48e045c383d22a445478aa10d924d4c3a4938b27b114ee67a8c29155e31f40a98fcd06d222521e9cc5f18162b8465a853b1b0d0bee0f482a10d864ec443f888924ba214417d83d320fa170c54888931c8e165c56243d3a76221fc3ef925d11021f5436181e90d060c74371869726a60c5c1ad80fb044a181443a87472626452c0cb85150fe60f4c4ae873a8e8f31cc78d8ce08dc74ec4440883d216e307c602889323720da2341ca91154e452c53f42fba762222c3fd88810faa07a4605906911260f9c19b84e10d060fcc1fa82db034e4e2c17d8e090f9625c44b688528d0731d46108aa919da14ee0a98894887b21e4374888b0ff621fc92e88810fd214ec341843d17de2ebc53d9267173510f621e900f223a4222341cbe718162e545398683174d170e844870925bd10f65488a65229629c206ac1e90dca14b42ff85810952527c7b786e91102222442b87970fd221443a3851709d2288c92992c7025e11042c8814f0382035437185c3087a43dc26685e7098e19cc307808305261dbc115822529761f9c63e8aa1296a32d23f3cf6f0dd221fc41988810f2e224c1068c0b18260da454882e7296a393c976895d12b606948bb476f8ede2fdc5e092df14f51dbe4498b8d181652d454847478dca14b42ab4397872e1cca340c369194a1a0c56745fb8bd227f2296ce1106ed0ff6374887f110207a42f883fd1eaa4d4c30686050a5914ee8258bc087fb336c9a78c1a87db1404396858709523ac426382c50d250dde0f483770e420fb41bb839d0bfe0e0c33b86ed110220a41fe886126a617fc1c186ed110220a41fe860d0c0a3b0c60e8eeb16a90ff657b8ff515f50f16ab990c886ef07a420283770dd22204444888b0faa21443fd83fd0cee2df45318b41160a2c6c484890b14424b3418e869726a60c5c16c83c5008e1814112887516d64b7c288859b09350ff61fe81e9080a0ddc33b87e703d21ba444587fb0d022224428887f0fbe497444087d5124a1dbc34b9353062e0c740238605044a1d1c1ad853b218e1ccc82183c71c3a42240d884e105b617ea29dcb37166223ac59c9313145e145426a853b05ce021424d4925962629345848f0516211a06577868114951f9e28b94f70b222c1c449476f94a2296c52c8a4b078e14ea340caf31dda2bf21fec3fd03d210141bb86e911161fec4448851110220f441486770ede1a043f38b3316ae3bb452a47e7a34e1f9c1e3910a8fcf111c7fa910b0fce422452c476f83d217fc65f8713872e224a202c6c30d922c321bbc37703d21dba1f6c3b924bd08de11b83ed161508de2028237166e2cf48418b34880b2c4458b9083161d0dde280872d080a0ddc354c6610d191016280872d03d21ba444587fb0cee2c2c5a883ed846e2cc21bbc3ed06ee0ff633b840516090dde9d8887f1066221c4078881105219dc2ff95970a021cb42c381070d26406c23c8311118a009c22083450946307474983770286375a1f6c5010b0e12a417fc02706223d320f4c1e904b7194c2ff812e83d300ac12d86bd03d2162c4b7425b83d2096c38983af0e5e3ac41f683fd0d920bfa1feca8f0f5a310217fc3ed0dd222041fe87ad05fd0ff63f487d520f62d6c1108c2c85ff2a845618a8f124a2b6212dc1e9075e0fb4397871310f22e6c5ec86e911022ebc3f4831f124a2fbc96086a90d4e494c034814f05260eaa0afca6714ca29c453b8a6f063e057a0f4c25b03d227ccab982ff07fa1ab435586c1062619bc25191510f1e164433b8e9d09de12bc1b180f51f224dc45934af996f22c4c5b1937b16d90bfe08383ed07de17fc58686c90cee1ba49a988870c1a1814115880f061e39641cd812f170e11e45b5846713fa12548e682db05fd27ce2a8825a83d307a44f9839d0cee292c5788afb02a62be24f9c3ed206d07a6ab983ed03d1101681f8a6283d307a481b425b87da10144f983ed0bfe40e436490a10cee40fc6e987ad0dce2c8412d8880a1430fb41ce8677207f39e45af50398cee2182586c677163527ce1f68b0d0d9240dc6e9867713e540de33b8b04961b19dc5774405a06e2c3436486770dd2293c52a8a59124a22020f4c501207e240c0f48405207140fe3e785010b0e240c71b85b3248526ae25489aa961b19dc1ce8a6294bf4714ae243ed80560fb2340ca4d16262c343408b1087db39641f64861949a1eb458643ed94be40fc1f6872f075e3ac492f830b207e4ec444088290fd21f541f790a126a608843069271052643844308d19191e46dc54c50a1a14234641c787ad1875428661c8e7915090fb639783af1d62497c18583ed17a634645e843ed8e5e0ebc758830b2762220441488570e0e0fb468c90199fea2f1a1f6c3af17d62f142f484470c1e0884930901907da49c2758d4cb2581297e33b872f207e4ec443f925d11021b0c1878a5f1d6242849a983170c0a21d428490d3221234642878b62a2132db45928f1b16c1434e39787072123494c84894f6a1431cbc3838b131cf2) (ReplayFast.packedGroup 6 0x96c61383671226312a051d15f02d62a843978c2701462a3a550c16b15422a3e5478b18954320d475842ff87da0bfc58c9127151d0bfe25485810a020fb417f46398d3e3bec31c40a3951a390c0518c6a952f22742df40a380560c245cc83792b8608840518c14951f19dc8328c6295170e6caba4a83a5063fac82884c294ff02bc05683e294bf220441e8a5e94fb1b7c2e24a77899e4fd226ec7fd03b1004e3be87390a821374009899494df26fc84744b189621c12534c491090a3b5a533c01d239507ce0629413037207ca532cf951c26120c7c94a559f2a384c2438f98949b138426f91fc9447512438a49f3a59e3b3a4d5c6fd1fb525be017801d049d256e8bf84dd230924ce22983e6924b196c37c491b87761ee2489c6cb1a212236108846713790b7644680348413082416e875492171c0c16384c891d7165c7fe48998d721c7c937461f81320074026861e8fcf296452b85a514c5116632c87e688a3199c777845908a1223e2c084a9258d218e333886284cf03fca73826690f33c04853486388aa51a2430c4550b16427c78182470012213e083810c86db0db482886188f5f2b9c5fe80ff1ab902961db855103de025c28080a50f5e3c82409c89d273d202618c86cd02a6143c8dc883f108621743f785e7238d20166af80ff15d11f9e3708ff30b9e48ca39ac74f20ee110424c8a3e883b0e0c66841f18b021dd20f0c1e10762107420a81f107aa1f9a0bdc8050e6a088416882c901060a4c0bd94c9288520163e987db26fa1e6ca21817b052631b23f3cddd01891f2e68b870e8b670cb42d941e187620f5c0f047c9865a0994942956f109d1e7e33093e086931b8413683488d17142c36895a68bf31b2c233859d2561170e9418907099116e60a98e0d23610b0e161828c84071bf410145b3846244e2296c23d1b4d11f61368ea488c305b49e1440f80a2093a1b9c147028614641b981f304d2099414b88db250e0312202c68301890dee3618e748693198491942efa8c2131a14dc29b0dc50b2e0848e14846f0f846d541eb8b1a04640f5401b803616e20ccc6bd0a2e3ad42fc810d0691047609c88db114a053202bc095023a115c02b412f8e421a4c3f28715038e36aa08ac07f0595035604d80d5012e0edc150858f05f605ac2ff802b061249dc1bc95c304420a4c14c8e4307ca08dc28084fd1b5604bc32986ed11020bbc41e88290fd205ac70d8e15033203d408c814f02b6404429681150752545c82b42efa8720a0c6fb8deb1b6e371c6f782e706f508de06a809b012e0c241bc823104420bbc01583b70b1e17fc3a7907721a2110424c84a9094e1a4432586610dda3b2c440811110ae20f40cd860f029e1a7434f85e90aca58e45f540d58bfe3cfc17d80d5080a1bb4444885111021fa411b84a90a0213bc2ff951120c619cc3588591052641540a78677197e172c1d48b26846f035427e82fb2202041c23e840507ca1404376887f00561f242dd82370b8605140a5909d226a489c90e828304fa45a48c792291dba493c17284df0726223a202c2fb07fa035405984af0a02026c37280890aad0ff635686b1081d08de17d83e510fe16ec2e187c923d503562308c8901a9062e0f1818a81ab4404230809b03de0bec2c7872d100a16cc20286e711161fec43f8833110220a42a885c702d617fc083812f135619dc1fe82370d16035458d45b38e5a1a4c71b85b306060d1a230c5ff1e7e026c5598ef7005617fc08c85190f3e39a4376887f220211e423085bb0b8648fc9229613025d1e7e3308ab3013617fc17d81190f3e1bb443f851908f23bdc01583e5025e11842dd87c920e2170e7b386770b86426a230c58f21d612a428b88990cde11847c047c985f641223cfc7210d2655cc1c18303050a50243cf84a3096e244a1bbc7d50fd20dda0c5c6ff0316568c04084a320811f0e2c7809312651f0614c95c28f3f30aca17476f846208fc1fd90b28e8f145c090925302ba1f24a88473b9da20fa47ce46e38b06418448d468381861a062519408835b086438a4115829244c48f68f9d034a06b401c8ed0814b045405245c39ff22be229dd38f0b8114b65d38baf1742204c5d2443d8f52498a1fecb211fea2c921e9c3b1073648521bbd3a9101246c21a8c67716410bee920809a84cf054c7c7425b8e5e0ebc758409b8056026a10ec4410c1d07a60a994ea82bf3de43158fb08257487c31591908137096c04d40d58d921ba443f87df11021fa41de919724a209149a291590f821e942b5409b81aa0e74390837705420bec45c8a2d02be0d4437488811112222c3ea88510ff607a410e831725864d4c115822501721ba443f87df06b622043f4809b0c0a21d406d850f0a2a2a5c460874324a2465c3e1915881372a6456292512052465c095915901b2026a10ec39d117228b439083510dd2222c3fd888910a221fc05c8a7d15062a14545850f07a507a60f4839d05f622e4516872106a21ba44448851110220f43ea83fd0b16087418b93530c0a21d41848f350d2613bc25785cb0b22099a10ecc1f043a29fa1a8ca2d03d241a41a886e925fa220443f87e9087a14b49188ca7193a4dec658452d95a22b749bd8ac6887b303c62d8f5307a717a48cf435198ea30845548ced19f2338c0a985e90a1e218c95988410b22159424c826682bf07a406a839d06ee)) (q (ReplayFast.packedGroup 6 0x2c408b87a122f9045e065918301d3123474b40d181960eb2067c16b02de433c071822e8197462474b80cb1eda00e408b83712b7201ac1b8917f09be085c8c280d122e60b6c74b805b01963db403980cf22221d4407488530342433a1b8c217230a03448b982db1d2e016c0658f6d0072033c88892832302136c81190cf01d2517a10bc0d122e60b6c74b80cb1eda00e403980cf15524442074c75326de1d44068917305b63a5c02d80cb1eda00e403980cf2222085ca83885322f6068c83c80e90859085e05680af0152136c8c085710a060b3208bcaaf22fe137c068917305b63a5c0658f6d007201cc9e780cf2222032c06880ad1bc6069c0d281a1034646148bd90cf20f22734a9085690ade0dc40a09493022e022c10b8286955f03448b982db1d2e032c7b6803900e6033c8888539230a2aa627081a7279d1efe3df8ee495431aec93444ff812e1ea40ae84a92a224be433986b10d661a9c355829924a613fc97382d08337066c1498e32951f0edc9d891d90786220444581cb0fd21fec6d783f305ea053c5ce95c2945300ac5ea451fa7521f4c9be8319076e0b3c1bc829305ea0eac514814f039636ba14dc453112505760ae851f24a502461db82d10592024414d485d8442480a27fc58f20ee49542b942df8cce51a2153c58b001102ae65e84ff1a0a00ac5ff82df01560a9c6338805877a290a055c4ff1a0a0a9c63383bd00562ffc574885d1b36074c11983f5029e054c3fa87f91b1e1f5442893a90156201242ec85d05bd290e52180f527521f4c3ea937d0fea4054a214a438b1e025c1db94ff0336072c93d42a794860b7c1538e431b4d290e52183bb054e369c36f82df09fe3414574885d0e42366c38a81d325ad290e15391991b4d0b7e5c28a8f054e369c52184510cce00bc16f829f23a50a9e1538aa091af145c44744018b4252a2153c4ff1a0a100446b939d1c161f543fa82a7155e366a46bc3330e0e2aa446b90531561235e27f8d050786235ca2187e90fea0a9c42e8d9a91af088446b4aa986662aa2200c4ff1a0a0f0c1f984010fea08843f4944311af0a4c1558b8506660b3c55442a789fe34149df900f15d20a9c70582b111ad2ac68328da0854f13fc68293bf054e235e5c283b711ad2aa627f8d0507862ffc574876f113a2aa49d48fef0fa61f540e9937d0fea366ca2193bf155f0a9c42e8b8495531c1c40287cb0aa24d224b1c3c3012e235c3fa87d50fd24ea470c91b091af42e49df81cb05ea36bc1bc814f11ad2176396885d0b123a14052485d8aa2357c574802b17fe32f407f915b0fb620bc9788d7a89ff32f49208aaf1b1e2ac4633831f15d2054c5778d5f0a1a13fc6d386cf271a1fac3f6885d1082179c8e294aa89ff2ba44b18aa9061613fa4b1caef1abe2abc6c7815315522ac46338d9b032e369c015872517fe38344b191b095df2abc6c78aa9075e2ac46338abb1b36065c6d3872524bd2b86110921095871aec70249df93be452a558cab103da0e1c1d89328956300ac65e8bff15520ebc5578d8f0e5e497c6af880520dd2abe12d8aa9892e551a550c02b17fd2a3e33b8da0935700e421a8fcb010d1936298845a8bcb00ac2f2864d17fa0e2406a464d84ea09f4a6045e5805609d42f2920308a6193406a8bf88c9b00ac901864d0ca22f222f2c02b073609d413e838929821b0c374887f0fbe094406a8bbb172e465c5d445c5a41a3b4c243920087b315642dd4017985e005c1ea9409002e0f5c18781f9070a26ac39883d507b2171428392f48b8b179427584a90b8929be1d886bb0e4a49a2144c2210511299615883f8935b440c3a447e38db224921abc6cf06ae1f8c96849a98bda196c36c92ee8fb320a43ea8f1e83ef1f644d48cc503ee125c68d49a983ee346c8e989a91a421c840fb8d1b0cce244c90849a9990207dc68d85ef23a60a4c70582210c36531c3258e091a3d07de3e18d1d135a26a42ff83831a423eb464081f7149a347c3938a650452100417a936c94cb2d144d489ad0f8634742ff83831a423eb464081f7149a150c68f4a4d878619348ec8e090cee0f9c4498749034e39f20fbcc8106321f0c2ff83831a423eb468e8cc5149a347c09a864d0dd2419c33b888104422d141c287e9075e40740fb9270949b19dc5a289bf8cd646523ecc02b17851f0e3e1801522011f0e3d3834902691e9e2fa81131b651dbe3fd87dd0fde3f22336c7d5107a0cdc9ce86a1190a320cae28c8c8c271ba49d886c51a75156e06b8e268a774c04035443d8b3a2062203d23b084653821b9c06100f2135c3b643678d7a048478741ab8bea4ceca4f858d0cc244041848691094e0de4257876e80a329bc4df8d78809b0d9c20d8a8f0426163c20382ff003a008402a8051009a1f0c3d484fd0d1209dc141855b06e6530c0d54373809a014400e907e8357163c264866d0a0a13f43d4807f053e02fc1698ef10a76498c0c981430aae0dcc0d581351ca256e4ade8a651d6629343d387d91d8a0b8c72644078b1e0d9c20d8a8f042641947ff86130e42544c20394c3245e41d414f4367883614043e1836688372a3c109802b053e554c48980bf05be43ec37e906505fe48e42b1801d087a106a547c7270cd6244eaa9868e86cf199c17fc2130056093a051c0a32a26318a051cf4701460e746358a8d05fe3174254949f18ce) (q (ReplayFast.packedGroup 6 0x12c01f842f019e116c98280d12341011602980010072161c783803f1d2e378c9b582bf058e021ca1a917322de177c8c285e32306134c8888045011a45f42488535217a461a01fc0530b8e45fc01f9183075a1344031c4f300c6208a043c5d30bae50d201fd17f007e03948be403f80a617548c28e9722fe120c01f806b0ea2004c064404580a6171c8b593dd27e900e601c8f6d00a6063c6f183208073014c2c4816b010601148be8e970072021c48383ac807300e4867818500a6378c2ef40398152444474b803900a605ac2e3944f1e1902a60b5805302fa078c0fa90cf015204fc83c40a98bc23a5c02d8073230602dc05484d1099e032c8bf40b79d2e00e4a3140a983521df43c488531002055416983cb069a0f8c8bd404580a6050483c804502d6171c74b946f2306178488881a30ad652343d193832732461c34480a922e5021e01c946c80c74ff474b405381ce3a5c063805322fa018c24780e92b72461c8c1865f1fd5018e0a09079018e07dc74b805322fa018c36b83830e3e17fc4929625144610848bf406380a645f403184210199018e031811b1d2e014c8be803f00d61d4c3ff87510ffa021c07a844b0a1614a44138833016e45fc9419181017a433c43d80dd137a13644e440dda2fe378c8c291ad28921a1436092890bed02f63fe877d100210d436a91ac816f3a5c029917d007e01ac3a887fd00c6031c009918527d615642c0877b016e460410084a5219e042c03a80dd03fe02f2031c0871d2e014c8be803f018e018c88b814120f2068c075824d22fe56e4210806b03ee1d443a985410f121ff43ff9185089a17fc1c190f727d607042ac90cf25ee1dec0b7918109663db2075ce9700a645f48c180e922fa460c070d16b0eb6209426d4087818e021c0c7819129d9021e029917d1d2e00fc0b580c71eda021c3b093832732360c8c395b90cbe539483540c780c6155a029c0630aae04242578053018e1994393897b0df21ab408b40c780a6018c0a090791d2e155c06380eb22fd014e063917f021212bc8c08427097a3db425d8063028241e474b855701c2014c6f18345033e46142a081f70912461c37986ef0e0a4f6c19f812702d606144d590ce833f018c1a28433021212bc2ab8947022f4fac87b81c120a9042603181472222050483c8e970aae031c8bf9183075a13442d88541230a04241a2838308624fac8c085590ef61ff497941098aae03be332856681d719948c291870a8212240fb40e7828e4442072ce97097a3db4257918109ae109ca2f89350ea103860318a6701c241e407180e7018e45fc6f185571d2e039483686110c2a0a32072c6ef0dae461c24481f70a82461492985ba818f014c0318de327ce031c06793050bda41b436c855681a3039c072842f1bc64a2423c40cf8056507a063d5730212018c029845127cd018e06391830a6a45f407485231d2e00fc8b587530ffe018c22580cda2fe108c065d283230103260a09078818f14d48be8e970a46031c24795b9230e19847f540c7807e01ac3a987ff00c6112c8bf841f049902a615082a5055e45bc026914e800f050c83c40019d2e001c8c280012222032c8c180d1033d023602d81a709a64ff47dd4001800202c405680af20ba03347b69173042a02343b080ad015e02c482e8f6d10ca3a5a046c0ad015e02c482e8f6d042e3a5a003c00101a202a48888117000e45f474b9167007e1d443a987570f124dbc3d2808d219e031c86a91ab03ae3db42e380c9059a45cc2ac83f102ae45ec06e80ea818f033c7b68001000e45f478a80c6811b001c8be80d101963a5c8b387510ffa02340009183015a03bc0b187630875033e003917d01a2032c0548e9722ce1d443fe808d222200048c180ad02de033c867918101de058c2ac81d8811b05ac003917d0196460c74b946f011a3db2003c0071d2d045e0d281a322f603ae1b59078819f05cc067406f9e16433a003c0a9222203ac83c81a300b6000406591830a7245fc2688117019245cc03793831f7645bc10d822f00f201d48c090cf01de001a117c0a9222214e48bf8117019245cc02d80eb20f2068c065918309a201bc9c1822e81d7016c0549111000203440659183015a0dac075813d22f60cb40a09003007614e4035917f0ea2134408b80c9000e45cc8c080792a0d02a605680af016241747b68e9701524aa48b98001085a085615082af054a453c8b78215053d10ee2ac81d9230101be068806e819f033c80141179eda3a5c01c80cb2306134406882170ec2205c41184f30b8e0b342ac80ad0ebe021c3bd81168003034474b806f0196460c000917f09a20344a9940c79d2e45fc068803f00d61d6c9c188250196460c0639111019245cc268806101a248ec27c91810b8e08048678075034208beaf39188800300040588de3087608bc7b680c9051d08be06880cb23063a5c11784dba79a462221dc43b289100060659183016202b4057918509a600042e4911120ba3a5c7b680d10196460ca998d82885b0344abf437186e2205a117c823042f03441b840018002085c7b680c9045e45ca1b8d3831b0508be16d91888003032c8c1918509a6085c7b680c7045e3a5c88880cb2306034402d8823103e4e0c32e800100d508be06880cb09f2460a10bc0cb2306461426980d11d2e00e4af94117a006033c8c040d181a2) (ReplayFast.packedGroup 6 0x1c8c080790072400c016875127061df40e1855b22f60d34aa4402d9d2e00e4a9590028003008c888814322fe001c8c0803920063a5c01d803f083200fc0168e9720f2001c8c0917f09ae008c88883ad0912461c2f080392006035c0119111000e460403c80011bc612eca1c8081269645940d790cf22f606041ff88a4807f00b474b9079000e46048bf84d7004644442a091850376176401f83ad08ce122493e90f7230e156438380810ef646249f4881a807f00e4801803b000e46048bf84d7007e54d48c1403fa2fe008c8888007230249f42ac84bd0ef60dc47b6402d8072400c74b803b20f2035c003918122fe135c011911122fa56e4046918501c2460c93e85590ef6509440b402380c600fc01191830b92001c8c084d9034e01e4a11802300823db4016917d007e460c2e48007230213640d3918905b60b848b9916f00b205ac1a7402d804600fc8c185c9000e460401e8e96804700b401f8007230200e480180451eda1d7c3ae806300450116022805d22fe56e4024405d80de017429180a8809300b401c9003008a45f4024803f034e001c8c08373270602da054c0071bc6093421c8031097e02a40c384728153177c38287270aad01be0039181008a45f4211803f0072400c867855d08121e4c40e843480bb00e4801804522fa012401f80072302017486780d902da1574025c04b0209017602e806f20f217742e3802d0072400c022917d0092001c8c0803f09b2069c2c880791d2e016ca18876d02d64e0c6f3806b0ae656e428e824c80df01742ee85c7005a00e4801804522fa01240039181007e13640d3807901ae3cf49a5816b0a8245fc1268031087211ca02ec06f018206f483c80392006035c02e802d000e4604022917d084600fc26c81a70b2201e49a5876b0a8220548bf849f049a11ec2c985a50a321bd46ac406f805a00e4801804522fa01240039181007e13640d3807900de02a474b805b0eda4e0c03593992b72461c272847b017b197c2ab40a9807223c41b1406f808a00e40379121261d01be02280070b1e13240c38fa90aad012e2148408805b3a5c0228007005a56e4272949f08f500b602282d3007245f401f81cb000201bc8bf84e5049a00b4062804b029901be003918109b211745228fe50102461a025c007230206f48f0806e808b011474b804b230e00e4801803b000e460401f84d9034e01e49e78081a3120b6c3449172809712240544045810202f4867807d008a06f474b8007230200fc26c81a70072400c000805b007601ac3a887570e721ff401187a505a6075c06284e522fe109c8eb8593093d011605e80072302012c02240bd807e001c8c08039200615747858e96815308148bf40818072400c0b98045897a3db201fd185007e01141d68045230a00fcadc9185000e460401f917f084e135c01c9003097a3db450d875e808b461401c900301023a5c01d806b0ea64dbc05484bd008902a68c29183007e45fc01c90031d2e00ec035875b104a001c8c084d709e9010601c900302e60102040c007230200fc8bf84d7084e45f405480810ea600e48018049016f01ac74b40a9800e1754a3f40818ffe205401c90030092001c8c08081093d021e3ff881503b2020622685590bfe0e0c2dd405390d216ea01fd44909da11d401c80130a72001c28c803f0aae1b6426186fd1e61004e27685d508ea5124029858113ca4d542ab4007a506004c7b68007222200e48018173010e45f402480bd1d2d004e00980b680c7016c74b4013800e444405490cf034201d403180130966460c043917d0102000406482d3018a071c063917a819311fc26880610ed102a603184b91bc602a40c387050bae0802054c0630ae2481a031c4b32306021c8be847f09a2001c88891850b92018a009c4b32306021c8be847f09a2001c8888039200613ac25091850152069c2e481d709e605ac0b6881f219e004c6f390788153021c8be87a3270645ac74b400781523db42598006818f0b9c8c44007a30602dc00384d1018e021c8be8e9722d61d443be938300b600044ca91850bb2080410c90cf05a601d40d4876c818f00e480180d7000d02f6adc946c8153021c05492832b7102a601c8087200602a486781711d2e45f4024946c815301cc01c9003028641e406b80ed230a06c405491df05a64a0c8bf895b0f1902a60a1907901da461401c900301ae021c8be9183015202de941917e815311fc268808d932a15043c3880b28a5021e01c9003096e3db4941917f095e01040b981712222433c74b83ad0a761d440a19079002603b48c2406f8072400c0db81bd00de4442029d44909da0ce42de40418072400c0208e9728da460c74b946f22fa378c1d684912506461c8ba953d0ece209427b85c720a218d4318865f0aae14c478a86b6809700e48018173008213bc83c80d70346012c0298779020a148c3af82070eba171c3fe85571c6a1dec8bf93551fd5014e01c90030ec21d7a025c039200645b49b0877e808b1d7c7b6403fa3064a0c8c08e970072400c01d85c724f24fbc411403da2d64f7453b403980a600fc01c85870b8500e6000805300723a5c6f18f07008a453c01e804b230617842ea84b30bbe44448c29181058a0b040d384d900f245cc8b782d5279d012e0298587007e13bc0258535100d012e27780530b0e00fc40380450072)))) (q (q (ReplayFast.packedGroup 6 0x4a4a026c04d17ea19ac0aa9469088217bc5e3816317e601345fa8fd717ee1b2c5ee84670aa6001c95895111ecd058e02687a717e905565f8867715f9013657e8163092e01340aa83b902bf1aec39091d32ca253c425884b5220e554c450404d82be2fcc3628afd0cee2fc48e995130bde01345f395030c3a480c00384411005055657e816302aa0b7a0afcafd02be058e33b8bf082bf24a47478dc102ab11045fb86c308aa544c9889118827f1b948324127824e19dc6fc8afc824f114c7148881105219dc57e872f075e096c92f8be72032001a073c72f01cd03ae28b88cb0f5213a40c1925281cf0e1418781e08117022c78980f5029e515a022c04501d2155a022c0450cca039c0758cb081cf049c0158e91174e303c21f87d3008a19943938fb9128e1aac07341278442484402240f78b1608e2074c55319660114642802b174e03a460786c901ee32c432886e711021f5408dce71242103de015851b174d03a602287bd0aa632cc2298045190a32c43338c9d06da119c1c491fe808b00ac65780e9196632143298ba7024e2a6c02287ad000d0116022802b195e2e9c0748cb301aa32143298677164e03dc28c8c9d0d8e1b9c440901104420e249d28cb108f2588207bc973164e32bc0748cb301aa16cc4274045808a046c63a4045990a32bc0748cb30ca600ac06a8ba7024e2a6c07f80070b1603d464e86c70dce21fc4198881107a1f5407b80fb069a25b44b8813f0882111479a8e6d11963ccc18d873f251605540228cb082ab3274a4f88b90932395465a413f990a32bc0158ba701d232cc06a8653024e04fc54d80ff000e03d464e8677164e14641a6897302a232c42fa85b3117e007422b80950332059c7a441518ca61b1c373888710b2203c44088570bd2119c4fe860f1d36423424a413f8ca6049c54d80ff000e03d464e86c70dce220444587fb110e216442b851912e6072c1fc95df05ea0eec09f82210712052c22b90991d1a32c423393911d35052e9a88362827f374434f83150c1e11041b186ad02964de2093c13f01ea049c63a86770dda2c9c440888b29fe215c3fd81cb1d320fe411082f51ba2570c34f82990c1e11040ca412783da53fc093413f9cae19dc110931d164d046e657811b024f19dc593411b995e03a465980d5070a1cbc4b99575276606e4085c3d501db36ac74e40e9995e3a4407680e90215045e2a98006821731d4335872700562e9c6078fd7196a150c59382290f7d04261d091ec81db035465940eb8e4e1f8c4d4904e81d30e7c07486ef25c903a664e8553000e32141cf95b72b6a25ec65886ab01ce209c4e992971bda32ba073ccb5193a321441990832a22329a072c15f1f8103866e180dd9bfe120c6fd40b1916e56542d78723016203740fd871a81bb02c42d78723229a1c6c2839366816302c427d914c81631c8c06080b1018616bc2be81f50eea06b438d86a507fd03462f6865b0db2531c3938e4904ea1f8a067c02b179503361f281f706d20232065c72d0a023aa418480cb0b0e1aec206872d0a021c14015818b0771032e35d85870e5a1c1428087cf019600ac1848667061e39a42b390650771032e280872d1d51032648991d2818f2cb45c483c3167d02f66848d9f03a62bb205bc6cd0a16402a051c0a318a902a60158b90811b3b7c534921b09123b6a043c15325be074ca5a85950b320fd41fc83bf05665272040c3c30e2501be2868a5e80d738843908693046e57a2031ce2123320f84194405da27617941be4059959a119c55e40498d62185429b404588ce4bb42ad854a808303fc56d403f8a1a26ea01ec58f076e025c0cd82ce804300cc010824e800f00f4003854316ad00f601e8d53000e1d645ab403d9aae004c06a4023878624ca009cd570026335c0038b5713ae008c6ac80398dbe3884016c309025d008e2298c9123b20f0c14d81a712664ec444587fb07e6274400384e113aa0542009cc911aae114c0038b571bf235649d8888100461fa43ea800716ae0c649ce822124e20a4c1d283bb1201001e0098c3b005a335c72c8d550072355c17d8d530bde001a01cc02d240a335a016c0130cee354c0168d570cca1c9ca3494f1095e1a5417a8038805b19dc6a980130dca00e417a8667005a237c6ac4039987632447f4829323a500b60158bd30026355c61d86771aa617bc908800704423554772802d293d004e0098c90805b0bd43338fd51cdd004e7488d570026008e0158bd28027114c15083190cee354c22c8d550d8a1ba444087d515c20cda003c02b17a6229c11093530ca2343a000c001007200f48c18023000e004c8c24023807a460c000803f08ea10e423d802d22fa3a5c01191110072123c8c385e106c602f2003c03920063a5c01d806b000e460426c8001007e11d4018802d22fa108c01c90031d2e00ec01191110ea21d4c3fe87ff089a127c21a85ff0ab2433c1c181b502c607bc4de403d800e4604016917d084600e48018e97007612348b5803d2c4a1d443a985c70bfe1ff4043838303b24af48c2403f805a45f474b8001000e460427284ed23064614246916b007a07dc3a8859309b900b6000842f08ea008c8888143000213b48c28e97040a460c8c484cd0072400c01d8007230201e483c81b1005a45cc16d93ce805b0004276918520f206c474b91890182030c02d80232222) (q (ReplayFast.packedGroup 6 0x1e0447e432d80ea01dc4cb8a2b008a228c36587a707250ade2e4818d217d09f674582b706260cb41a2807700ea438c338807500ee17d41c994e521b218ac31190cd18f209f486b43459ed61b5c35c8647038e4b8c2b685bc865b0adc1008e8a856f1c7c35c82b7065a191c189807500f201dc86d833f85e25022196c18703121c1215bc64700e601e403b8f831c3e0adca8e4313876e3ea216fc38d1ef90ade1c58f9683eb1fbc40940c59eee3efc3158fae8117238c01bc6cf2115003e01b8555001e241401b8677019628da007c037075e2aec4f0808b0fda26041d7800f006e1cc403a807300ee14fc1d483ab126e0eec18f86bf12ae0dd41bf9473001616ac20a936b056e3d0a045c00f11ba00dc398807500f201cc3cd8841298a52ac49b8c09141d003e16f803720b21a9c0158937001e0eec2c481f507621cc4038830b245e2604197808b01ea3a1c7b080c485bf241401b8ac3067d003e0078037806e0c4c196898100f201d401b8313065a283c16f89e12956210c3f7832b8a7e05e216fc313006e0cb4507807905be492c4fc42df806e0c4c196832b126e210c3f782de867f19dc51b432d80560cb219cc96b065f540429f432d80ea01cc2a9832d1242279c4d789cf0a160cbc4b5853f0fd61fb4415879b1db253145038a6f118d0cbe2a989cf135e279c50a8a470fda14fc4b5432d8aa60e7c395831510861fbc196853f065d0cb618a883f106e20ac48e89151232143c2c98ed92c460cb4496432f862a20fc41b882b12ce25a44b0850d0b263b64b118977065b1f8c1c9431580ea01e4a55924b13950c4e01b8a27140227b4287807500f200ac2b2815f10861fbc29f8044806f00dc189856706290ca603986250c4e3eca18ad4f70d5a572a189c9bf0e561ae48da865f072603cc25483150626544404c86b1003a223a18ac07900e601dc7c185cf1f6e3dca176c5ef122601a201bc037146e19dc12d8904806f00dc4cf88dc806f00dc0bcc02b126d00de513817905da24140b58a490cee28dc254803713f2527c4e0844108aa0e4c2fc89e085db0b841b789e085c301d403994c50f2a4df416fc53f130105e603a807300560b7c49b89810a7e1fb43cd85b711ba53140bc89e101ea232c17086bd0afe4a3c48242e18cee115451b42df8d721c948da839c833b00ac5d94091a5f20edc2c18091033a1b8a16ac6531c9506f69d8859d10fe20cc79b889305ce3c740de908305a7117c43b42cfa96e22b2126c24d024d0b360cf8bca858b114c50642c1a39a479c1f8912a84734b142ce8238857f116c02782d08573185caa241d588f211ec01981d4855f00ac5f042a595d603fc6b04299972e03fc544424f9af2327c1e18ce4849b4ea402242398b262b6211bc517119612dc2bc422f8e4616d424e8e368437031438b82ed0d25086602a8c98842f1c9c3358e66842b4e740224209a36205b49d4420788c23f4a102cdcb0a4d07fe73580f500ca08849b141fb88a61bb20f1c6c9255a220c21f885d0dd107861848fbc83bf12a402994f683b31b64378836d1fcd075e1788154810b1b1c373888910a2542c79b859d010a19f433d87690b95070e3648fa6838310cc32641bd8d8e39720ddc32f20bd03de9eb80f6827728b409d41b7a292077a0d6c3b724b106a6396901a834348d444b860312a5067e0cc80e70196199c74890652982125c1a4822129e212640fb819b08a6184c44084a90cd9066e6988d3d19162af44ee8cce8333039c61b866703322a0460380cb18625304a34822129e24e743ea87f5095e403c9858c188333199c83294c1297e106c8e940e781ce321a0c8c30f07a5063e22993b081cf063c07384c10332039c35c819119960ec4335830f0f8a537a0c8c0e7033634dc1a68199112e22743ea87e90ff6309492893bf0442019c0c8419b9a6e1554303419981ce34dc55c819919961dbc44e8d370aaa34b42df81f683334814073c333136626dc69b8d35026a1b0c22986e91c0e222442880e7080615440fb8d2d1e6e391c2ce82e724ea0f443b48ee681cf34dc69a86c3026a114c37488810fd2419c11089b90332332c073817d8e5e49c41499443077605f20cccd371a6a1b0c09a84530dd2222c3fd88810fd2419c11083c31c124efc4d6819185260bd41458b4a831f00ac5e4417d870a4eca064c0c92981049e0af8bf5002a01343ac924117e2026c7f8812682e7054c0224167905220f401f401582ce2fcc00a87a717ea05f4229817282fb17d4a8888b882e7059c5f987a717ea17d4a888be71fe60a4c026804517722fdc6e28a8f276229cc44081530fd20ea200ac16717e6013400a8bf101aa150c5fa4171913e01120b3c063009a1d645f8864f178d018e3108bb9009a0a84491806317ee1b2c0af8bf51c52220443f888b0fd249743ef87fb02ce2e5470e87330cf6011485c9251232e069c10441678c42057c0318bf51c52222c3fd887f24ba2fdc3658bb9009a0a8449189271b8a24cc97f915307e619ec33e8ea082bf150c0264063928e2fd436286e91102215c026892902be45241db858f012e2fc418482d10bd20354110806282bf2ee45fa86c5009a24a4374888b0ff6059c5f885ef23a6057c15c866f057a12bc450416f8b22588a0b3c09b02c71b7c71081558fca3ab409740639c421b7c30784410fca04bc03183e10946) (ReplayFast.packedGroup 6 0x63c0c1803308ca28ea078c2210066003c00585db01e1060e24b803281e339ec1c9400b80662204078818300561fa40c4836f02ee1fa4007800b05f506263f481770312080e4b3853f123106263978189299646d20c4c00f05f61fa403a80770162243c33b83a9070e246c47040b18fd21e5c03a80730a7e02c20c1c88100561fa400780f702ee0bec397818282ef151449640f7907a1fa403a8079006e05dc29f80f68307497c3f483af001719dc0054177907a1fa44b3853f006d03c644080f10056243c099d211023720f43ea807500f2088419b86a10aca53c4254896a81e300ac44080f10d76032c232800f11021fa429f81270e5e21fc419883d0f2e01d403c807300ee24f436194eb124246d445681770752072c1dd91e5070e104c101891d060a1674340854903bd03c63f487d500ea01dc01580f10a7e431448640f1805603c448740f7a95625aa01bc07500f200da078c11b127d039607b8966816353144584037923252ac490400b8bfe01d4039807711ca14fc470826106fe47dc00582ff1efa435caf08183263500ce007803315c2266c06a802b15c2266c007834907263cec0584033806e22040158911001e398c01940378fd200ac05840338dda114c4a0400f805604cc0078033006e031601588e0806f03940078033018a23f4a5b8799255a00dc07888e3236e154c47a4033818a00ac01b80330312049c16787270cd6251c3cb893d1d1224720c4c03707420314072827d0312154c97283170cee001c355900d1d6e287213ec0371d220394a5b827d0f2a4df429f893e84fb0394a5b879b0ff21e6495681d314ca10fa0c4ce91129505e696e93be825b19dc07340e58066039445780f19d2200da072c033005622b400788ab00ea01dc07282b113fe22c2072c033001e22ac01588ad062e00dc0398077025a08841148dd511a5022e2c9924b0a1e1b442338f2a801f00dc2a980c50056022c019800f00ea01e403980e5124224444568127031214340e9938881cb0394062808b001e03c407f8e5f067103c64e7800713160c5441d94b681cb022c019807500f2231c45e94ab10861fbc29f88b08163244429f895c8117022c072817f01ca00dc019800f005602c4456891102be52dc0e9879d0f3621543fc83f5077603c2072c08b02f203944c1417981ca02c402280370aa605e4072800f12ba259ca5b80ff0f3220ac978896882f3039401988b081cb00cc072802b115a14fc3f592ad02f222f413e88af087e2304110882b0a16401494b85e70c0a110430e88d284fb14fc3f5882b006e00cc03a8077071a27fc46092970c1a236446941798aa600da072c0370aa6039403a807302f200ac05881271cc2001a0bcc08b00ea01cc4f181790fda1e6ca62817e82f3022c29f817e81cb022c072803700ea01dca5b879526fa14fc1d483bb02f10626015891882f305e40bfc02b127905e6a5b879d10aa03c68ed88ba81cb00dc019800f00ea01cc459802b01e22442045c0e5011600dc35c87272581022e01983b3026605e4458808b11821fbc54b417980ea01dca5b87950f3a4df442a95170a7a25a2099c0370066003c03a8073116624444ae80f18a7e1fb43cd94c50aa6262a072c0370066003c03a807301ca22cc4cb87290afa03c44ae89110a7e1fb43cd94c50a9e262a072c0e507da0112072c07500ee545c3f6879b001e03941f6811780560052072c03301ca0fb446640e580ea01cca628037022e03162aa8036811700cc007807500ee22c4a8b88b2806f00cc46e800f134200dc51394b70f2a4df41958980806f022c4f086bd001e00dc5078033128600ac1dc803707da283a045c03311ba00ac1708936806f00cc46e807500e600dc421879d0aa22784a628178806f01d403c905b13f100ce0198981001e00cc4d0802b126e00dc482807500ee14fc19789ff0fd203d411087f51d3100de019807500ee00ac49b898113fe08841149211146d00ce0078555006e00cc1c5807500f201cc7cb80c521d900de019827d00ea01e403983e5006e03944c1893f078e022a072c27d006600dc1f286b900ea01e403980e512b20ef48798fa3030e0624a5840e584fa00cc01b83e500ea01e403983c3011743cc0628fa2806f01d44ae89a3132e25049c687ef113a3c6c4c7403380ea00cc2c8817f1d2200dc4ae8941271a4ef478c403780563a440bf80330b2201d403b808b121e00dc486408b862600cc2c8817f1d22022c13e83e5026601d415b893f078e039215bc07500ee422c4ff86cb0d9e08841148393253e2532045c07500ee022c472417f84fa00cc0998e911306268c1f28959077a01d4072c3a121d100ce03b803301ca0adc03980c51f09039615b803304fa01cc03b80c502fe0ca47bf82df01c90ca6039807705be0f920bfc07300ee3e1a062c1890189039638489a313060ef44ac40c5830e53b2019ce7f00660c4c2e7807309661e9c1c994e5018900ce0bf83451cfe0c4c03987270f4e0e4c9b685cf21ca1a240198fa90e064ebc07286250c463dc20bfc345056e01cc189827d065a05fc03987a7072653941948fc10dee3e7a0bfc5cf1ef605fc259911b0b9246ca1a2c4b31cfd0ade15b83130b9e01d40398e7f0f4e19ac1c984b31e823d443128f4e856f01d403b8a0b21be12cc86e91d306261ae43938345141601d403b82b6868b))) (q (ReplayFast.packedGroup 6 0x8dc6b4436d9a8a0db46be836b0dae05ac1ce87e51ad20eec2dc8ca086db074c07f8fef19410dae73c80aa845b08b4624834f83f60d1644087d524220ce6110939d194108b65708e62839f01cc832412b99fa04aa0cec22d19b206740e7802b176608a45998309131a0ce466e806b01a90ce64a381ce845b01cc0e7c3450672336c66f834f19ba073c755822d06d61944661436b99aa17bc00393b10be2297a116c1cf2a263aaa0e7c345000e337c1b5834f19ba0ce466d8cdf0d960d14003898900560c245d98cd31c8e08b492d90951f2219f433d8881034a13bc3ea81cf0d2231bc9928667273a0f345028cc319b2119c3f8434f8a8600ac7488c1b069e08845d98b330452375466c436b8b3a334a1a7c19d19b20d140038cdf19a619943938bb31eb23a220cec19d01aa337433b8543166506760ce8e9119b906760fd88810faa31bc9ce819c868b38440658eaa86731e9ca4f8cdd0672336432c8dc121ce3f5219cc34901a90cbe065855680db01b46cc432d86a2324a195ca1f11fd0ca67488b1f165a111c2998b228207392c58f4085840a040a005c00b01090c56005943a8627002c526430580163a8a17fc00b28610b86005877085bf002c86040df8016037a167c00b0f6d0ade005849a856b002c75f42a980161eea13ec00b2bc5097e005934a843b002c3b4420580161cda101c00b0ee5029e00580a683eb002c3b541eb8016214a0f1c00b0ed9073e00593ac836f002c3a141a180161ed20c7c00b26b106268fa919b23fd060e22b922c82ff4a8c33886a724dd05de1e6831f0d9e142c2ce81a1273d059e0fa944282a33c248dc414b888e17e462141339dfe2faa08dcfd1236d03de33b8b3681e30274075c073070503160628d4c81cb360433b8b6c819310fc94640c59cf22b4a01ec03d25ba3a62058c67717d10276695807980f2364c058809d1b1902c603c8d93074200ac5f785531d224d546a88c571ada364422383170f0902766b683a100562fbc2a98e9125ca354462b86ab0a1639bc45384410442081203cc02b17de01e422986510ca6315c6c8851b1b1901e6058809d16ea01e4062409d80562fbc3728a170cee36348328ad91cf221846a84079801602c41a6802b17de1bb4443885911021f54509807915b20c743ac8d6d1b1a119c2fd809d1d360b94224844504164ed203cc30901620e2437290651b1a01e404e8d51088207ac08c917929fe1d3cae184e32556052a058c02b17de1b9462b80b126a62b846c6409d80f2354404e855318ae364c6b68151018b0d246c8409d869a0274058c0d51b25027603c85531aa101e604e822100f200ac3358bef04522dd418483a10521027604e807980f2364a04ec02b1d222fbc62b843f1a561f6c41789d31ad901e629186e5013a00ac03c409d81aa114c04e8d870cee2dd437683b7012e220470b88570faa20a434c86a101622fbc0ff860d26ed02c638880d4813b148c33b8b75061206da03ccd5115b22fbc07f8de51b2501de87f84710552455a03ac07511a23f1c12f869280eb07e4265841280e71c8433380c880e303d401e403782ce1cd442594da8067168433d820c801f073c2d185cc801b419453d400b801e00cc44081fb001e002c038800d127e00cc44086c90dd2192c4c187f5006e0fcc1dd87212b5e03241c98e7b12ed00de32582f511bd00360198881001e002c03b80370d923fa437482f50c96003446f817e801b01dc005803724a21fac956800f1fd200cc44086c90fc2465c006809d00e639ec741929080e701dc007800b006e49443f581e30066220436486e90c963fa417a88df147500de0198881001e1bb4015890d00ee01d44ff8221240600da038c00f12fa00ce05887e9066614fc01988e50cee04cc0bb4033866600cc3f480c5044201c484f817680e300cc3f4853f001e1af403880d5069a25a42d980730882115c227922d12c23c3c0a8839280e71fa429f858b107a1f5403a807901d63cd403940c58fd214fc00783330a4620f43ea885700ea01e419e8337087e03d434f86a1127e039422981770c1e110407580738aca25aa01bc00f01aa2532019c7e9030600cc062803700e600ac07b4073844201cc058c02b01e101ce25487e90faa215c0078333066e02c40bb80d50d3e45e4229821c806f20f4039811b005600da08dc33301ed01ce3f4800f00f201cc254802b02ee03c405880d5012e0de42298fb5050a3e5a078c7e9001601d403b890f2a2e40a41d4893d121a0eec8cc40c5806601e403a883d29561e5c03991492a2603c4a6288c6806700cc90882210312031403987c700ee088415a802b05ea01d43cb800b001e1b9403980cb0cce237c832811b296e5314093411b8fd222b429f811a831300cc3e387970016003c372807300ee23d415a82f50196001c33394b711be419445e4033806619dc062c0c50fd20622019c83d0fd2002c03a807900ee276ca558a07224e00cc51d41898a7e23920c1c02b040503c601589208067545c4bb400b81e200cc005800f00ea01dc0c182fb031e11944c189ff02fd060e0c180f100ea01dc015892d13fe25da078c1830066003c03880f105f6062451d827d21920e4a13ec183001e00cc07882fb031228ec4a686c900161ba4130c65107050626019818301e2003c17d800b276239641c9865101cd03c6078800f0016) (q (ReplayFast.packedGroup 6 0x7a618087c0833f046470a41038056039c1c180cf11de2bd45a88b4d1a162cc43618312814b04b4073855103de1cb40fd887f24ba114c1c187cf014a07dc2c88b5116861b1c387810307760f0c2358b308333033c2ff802b03320d340399065033e07ec440883d14d6032c0938073179a53c45cf8499095207a45e24199819e00ac2ff80730332419406585ef0cce186c10f82211cc6033c0938bcd1c7e29aa10fc0cf005601cc2ff8199043e125c5d8421f8bde251430d419b8b1e540c22a8247046a0fec2f940cf9916066c10f8b4f0eb2087c5a780cf070634f413f82bf106a2af4645802b1796163c4b18ccf0e5e0b361858b58857f34c40158bcb191634a440481f684ff087c7088b4e84970c2c4da421f825a087c1a6802b0bfe09fa10fcc8b0337033c6948c35026a032c69880731a7a41940cb8abc819f033c0cd8b4f025a073c15f8c35043e2af416687d3258646dc21f80f50496344a166cc8b057e30d49be82cd13f634f2166c19b224d0afe10f85ff06660d3413fc0730599087e712819b81d6096c66783ed1916160469e81f70056066c5e58211876e258a097c0cd039203bc09781e78e421f941a0871505e219cc25489b0825f03bc71087e52ae604bc1f083090d023a4a0e3c1d32bbe1c74b2441ad987a0a646f2417f9fda2e2a072c1c9035a035406680ef0e421f94ab981250e2a071c325859100e60d0453f953701860bc48838ff30ce613bc80b84990dd22204444883d10a2079c0bf85cb000e51dc07241e7819a06b407787e506820bc41af41ad83ce03bc39087150b221f941f08e2103f6222442888810faa0724015886f09de139c2e581ad044208520f3c1c901de1f941f087210e2a3884a0484eb224e16f20ecc4531c6107260778137a8f655cc09b4191a8f606367108d39068d04de2c387230a024e841178311043504ae0ce85f10a4d019e9ec80670702465a077c0e30e461aac33785870a0203b6251911503ce0d1a071c6d70aad034676582be819b0344066957300eb27a41cd830f0e4a033403a83dd01d903461878e39061903361ce872503210236077821f061e00aca5f87270cca1aec0468dd504fe1be42bd92c108a241841dc408d90e2087c1878e9107ca21c43938e9101a2199405a80e31dde087c1818271061e032c2a98fb90d5639bc2208137011a3bcc90e90ad1c5a468a046c9bd011a13bc095834b06d2302c7e1818c811b03340e4808c826f1c9c3328fb90d5639bc220821f0aa621c474880d1016a038c18780cb026e03340e4921d011a26f209bce912a421994393821f02823ee43558e6f026e21c406880b501c63bbc1818271061e032c25e812b03263d2c54841378cca1c9c10f8eef06063a440688271026e09fc37c86ab1cde457443880b501c6032c8fe81d9137904ae910921d025608420e4c4370696304c60588790bf206362c98078826f199489b40e38cca3bbc10f83031d22034413880e3226e199439382ed043e0c3c74886650e4e038c13f897b03923bbc18180d104e20c44a5f86e5019617fc0c68136839306e4823418d8d7601ec0c6861e81c7038c10f830f1d2221c41f240e38742038a09bc3df08ba04da071c6650e4e1be407195b108a104de0e48ee10256084409b41c9937a0cea09bcedd0912489a071c029043e199439386f90d5a038c749813709424c5209bc029043e0c0c33280e31b5622ec22e8e9101a20c3c06580cd111a21e421b91ea81c704dc0e480e30299087e33283a10e4e0a3c10f8290847308e496288eb159d0cee7d28edd0cae489a12fc1b104bd0496390868f0e2e049438a433983f6413210ac215024d0ad62588692838b1b7c1f081c50e310aa6344806a810f07ec44587fb1112214444088290faa1e5c04e907b0552049c5e08baf14f624ec043825285534e7487a419983322e3a116c79b10a23c9209dc13b1aea1d64116413b85520ad405581fb11021f540158be1045a0c2409d833906f104ee15482b5015607ec440802b17c22b2c3ec8d45045a0aa415a80ab03f6222c3fd888910a20a8409d8ce713e215446b881d3259a4b7c2e883f90366134c17bc2d9031d0ad674882a9855235f415a80d5015604ec6738d7100562f8411688991596154c1b642b5855235f411682b5013618f405542b5855235f4116889901aa02aa154c2a91ae203542aa80aa855f387439984e1078e0c5c3fd87dd0e9a0fcc1fa843f2532069c15a42a9989200ac5f082a90276339c1168897113a1f543fd935d1dda2b2a154c13b19ce0f1c1cb914b1ad108b65b382af0552155411642a9845a35c45b385531a8a04ec673802b17c221c46be83a10cd23a449728c490d560c5c1e386190c3611041108ebb1dca3fdc85a87d701f20bdc2d082a882770d145b3813b055f19dc6ba413b869e2b2c157802b17c204ec7d586690d563e3430c861b1a8a1104110833a869f04ec39583b1069e2a846ba434f998e0d164df813a855f00ac5f08319194104ee1168d75027635c433b8c2f16cd08b6055802b045a2f8209dc2af01560dac6ba834f02760d14375436b815619dc06a8b6703f6114c1d7836f1a8a00ac5f0836b1596025c70b86990d4239049bb436f855e19dc5b383af01aa37e41838d7d194203540fd88810fd2114c33b8b671c0e419c07a82210592162c1bc829305a22b2ca5d814f02a6) (ReplayFast.packedGroup 6 0x39e46a640e1892e02ec070809b18a2040c72c80dd81ba3622081c0cd013a4d4c9d8811b0442220493887e90526040a08dcb6f019a02749a993b111020aac3f48103a1c232a2070c49700f2362c07080e9875e261a070c079206902ee015807917da026c24b8be880f3155400d802b0aa60e7c05d80e117b62f440468f2f17d22fac4a384470bf201e2070c08d01c203a46b38c5102362b4a074c553011a3532070c55301c219dc4df8b5481c302ec4a3809d073e006c22380e1201a402418b8c0c81c32b142fc8f2f15a902ee2a9802b02be2b44627800702363592031c02b069a026c0318ce515562eec498819d017633dc92d852b110221fc444883d10a2081c6778c771a4a0e7468140bb869a018c04d8aab177624c40ff40638d920d3404d80bb01c20984374888b0ff62224428812f005603a453a80b90aa2018a074c06f01c204bc2c5834d0176098434b9353008e1b2404d86e910fe1f7cb29888b0ff6222442888810fd2040c280806701d202e454e41038056441c18483b881c300ac070888124ad0386070834d01362ff457380bb0c421b243ea87e91e4e32ec4e180e78412454a05dc0e1069a026c05d864b02062b9c0738b830d92211c6cc81d300562ff48b08e6281cf0d3404d80e102062b9c05d80e7293e38442548cbb1b3249cc04e412580562ff2081c0bb0c960384073949f250618fa073d5730c960d3404d8da3024a237c35582f50ce20a4c7f48cb681770d3404d86c90dd222043f480bb0d2e039c5719231196d039e36486e911161fec0738ff30dba56fc0eb95ae81cf0d3434b86c901361ba444087e901c22b9c9188cba81770d34070802b01362ff453a8bf90176071c09340bb81760922070c6c9078e038407386e907ce224c8a9887f111613840d387df0ff60fcc16d810281cf0384325812d05ea04d40738251078e0d3404d868f0e5a06cc72381991ae906ce6ca8199a1de527a09ac34d01360384015812d05ea29d45fc91e30e5a38fc08b412d825a410a081c1030cfd04b6a6687f6820721ac422820304fa017c1aa40e1869a03841e386c90036194444991530b2238aa070c0dd01c1039e1e38f8b0e9a4e52070c09b078e1b24374889310fe222c92e87fb01c23bb42cb839715a5038636486e911161fec1e383e70cf619f456d95c107e6073450c86c90dd222043ea81171e5a063a06ec651003501be09a806f0df61a4a067c299187901be03780cf04f236da067c0dd00de1a9c33780e1019e370a070c06f250636ec00d848501ce12bc6df40dd80de040c06e8ebc80df01bc06ec7010b864ce49418135098501be03782851be601bc142801b090e37d4344806f80de006c06e80e1270a12f41f48dce81c301bc00d8491091237f425e83e91b91037609680dc80df006c35d86a70d4a1af435f82a100de0084765828104e6190423c80e080df01bc09ac6bd0d721aba070c0e1025b039c1d18dba81cf12042448db880df039c037812d003604d46df8dfd091238041428df481cf01bc096801b026a506c142827b01ce033a09ac70125064ce4261412d80361c046e685c31b92121c6d4406f81061c040378135025a170c00d94191bf904b635c86bd025a3c842ab413580de020c38081350b8637fa09ac06f050a020c38085c31be501be00d845d026a1224241848703324e146f0827b27a61d443c5806e83331a240968dfa826b04d40818dc2826b006c2428dbf003612046dc812d8d4e4572037cde900de57dc7014103850a36da075c3cd1751039e3108db70002377c9e987510f1657dc6fb40cf85020a14380828d1b6e1a246fa801b091a121c6f88df329ca4ce4263406f9bd2380c3158dfc806f165c01b403d81ea00f200dc7c3019e01bc0738677169a150c00d40cf8036150c00d808d01ce03ac61980cf003604b4393866b1d22159c585868f108e418c17a8b49144a2d1a067c01b02061cac07580cf16a21b2c2a9855503ee2d0c5a4850b00de039c2f4866b1d223a245858655163d040e59880cf825a01be046801b833204d40cc812d003601bc08181b3019e384452940cf8332033c096801b00de040c0fd81b3111600ac2808e0f15ea2cc43b78d0a83ff15440ce41b381ce033c0fd888b005606cc0ff812719921dbc02241ff819e07ec444885103fe074ca8581f683ff033c2298985069207dc0058ccc836700ac45a8a6b156e2a8c549810b8d8607ec43f925d11021f54229939d2c8e38240118313044a1002081c1990706033c00d8abf01ce07ec440802b254e1f6468a806f083a222c3fd888910a2114c2a881f70d8e271469981d3259a4b7c51085d10366166c16c821c80df01bc052c30b1eb60e1c69f810b0f7101be0678199070604b400b845311de2d445a48349169a002c0fb401b819e066409680e7070602942c78103003601bc11a83b7048e13fc0ff4247819e07ec440883d105200fc1238d1483ff07ec44088290faa215c229802b178a343469181d99bca076429281fe848f033c0fd888910a221fc92e8881107a20a4229803f002626942cb9313145e1fcc44982e724ea069410e4235819e07ec4448851110220f4414838316a22d0c5a48b31046a2d1c2868597138d08d606784530102342a037c0cf03f61cbc93582cd16a22d0c5a4951100de2d1a081d59f0356163c08183b7012e4cb410fd11f033e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c7538d6681bb155400840bb813a251c008404b804604b400840239d22004605d802300220274039804b18a207ec44587fb0dbe38840648cef14120552025c011017601e404e80e52196032407b804b002203c405d86c50ca21ba444587fb004601e404e80e5219619dc47c81631621012e03c8011013a02ec07290cb009606ac33b8b708097008c03c8011013a02ec07290cb00e600ac0648be919de31445b78d8903f656bc440888b07761f543f487fb07e6441465440238022027403995730096037401189511b11037602580790022027405d80e5219600ac0788653035604cc9a98bea8097004405d834d01e2194406a802380f2004404e80bb01ca032436490cb0a4601cc015816b17d233bc5b78ca906324d4c1de824525fa089c44a915301ae012a008c0bb00f21c1c011906502d24ec406e80bb0046032400880790e0e41946288ca9063e33bc1e38ff3052623ec1d240e7862e0f1c7238de52162449498680f909c2097a053c257060a4c32011c01101aa02ea008c0bb03f6222c3fd887f24ba221c42c88810fd2114c1a686c3019201e40b580e702da2cdc47b8b2523b24efc0119647034e0b6c27080a703ea1d543a08011041e055c87c416d817607ec03c870720ca19dc0b4c8810faa0324677802b19522fa409ad39d0632057a073c07901ce046e03780970b1a0edc10f870481cf01bc03c80e701fa1d64654802b017607ec44088290faa215c2298079174a01140ec8c8e81cf046c01580e6814f0f0c6a583a90d3e0c9419181570f224cbc42281a1014e19fc030862e823701e405d81fb1102040e3ea939d2752088407a806481cf02ec22980c900f22a3c5db40c9a48201e205dc07901761c1c06490651b15032603780790b1e581465580bb19e60f0c03c867716e6290c0158bec807b00f428f40bb813a01e4721809d16e601cc98b40af845e086c057818d068101e606480bb0aaa01e407340c99c2202ea062c447003501e60b4812f023604d403c81fb013a05b47af80c5020607ec064888082db031405d8ad30cee384452c407988a604d40b48079154e1eb40ce411b8176032c08d4135817600ac09a802b02d201e45db812f013a02ec04d81fb10fe222c92e87fb0a02161c5d290b91d02591a0b4c5510175057e44587fb11021fa49df938b1a9504d60658be8825b023462840e7818a4caa064c7d9191d031606580bb817600ac0648947018a2e4c04e80e7024e29c44368bda8193039c05d808d01922b4c6c08e9118a2251c04e805110b5032605d8e9101921f543fa87d30fbe497405d8947013a039c33b812d062e0f1c36787331c3a431c94c83f306b613840d882e5031d04b604e80e7189e2a148078c0c819302ec4a3809d025a2a140648609181a456c09a412d8176251c04e843f0c1204b48db81358aa619ac1d093eb1a82483a096c0bb0cd60e849f58239241d039e05d855300f2067403c80c5183e01e4553802b176e03fc6ec8ce0818b3a4405dc079005602ec5db8aa7132633cc73c819d018a33bc08d867703f62cdc440887f0faa338418e86c718e64ea49ce80f501f608943028519233e006c1848349071214446788479036e119c2fd87d12aee4732062c07900562edc039809d242208843058c72817702ec6c2816915a200ac093801b018a02740398d810236194c0fd9199008a22041dd87d50fd2039a062c0bb1b0a05a4375802b0176049c5688f5f008902ee05d8cab0176031408d81fb11161fec44488511532074c64d80b92a160272062c0bb00e6027454c81d325c22224428950b193502ee01580bb14e22fb40e980c5023607ec22988891116476442887fb01720272062c02b00e602748ec846f08a62e4a05dc319017608849ce87db0faa21443fa80c515ae074c80787d7013a0eec1de8c5523523f82062d39d0fba222c0fd811b00e6182c04e40bb863203149ce87dd111602ec0fd811b2406374205dc0c5273a1f543fa831915ae074c80787d7013a0eec1de80bb0fc903160628ad703a604d46c5822916e604b418481d314220274883806b09de31541de826e826b2b5c09a8073013904d60e9812d90e635aa062c12d0bfe03144a49203025e006c19c809d09aa222c3b783c323b234bc7e787fb11860fcc0e882db0cf2080a096c11b025a046c0fd887f24ba2324569867714b20c2456285bf00d60272096c1fb11161fec44488511ebe4b7c9668fdd0139046e03c806301363142062d2032646144a05dc6df18a902c6162809a80f302c403c80bb16da19dc24b8d8080f3005c03c40bb81760ebc1258078817702c4501807912020f5c1ea8dab122d02c603780b1075e171c03c80c5017607ec44087d5019a0274015812d1ece046ca6f858b1b6104b60588079018a02ec0fd888910a2033404e829b077610aa058c497018a02ec066809d00f200ac058812d1ff22d8414d90950776072c4aa412d80f2031405d81fb1112214444087e9019a0274229867719522b4c6b383191c0e419ca85816d05560eaa058c0b115f5046e38382390b3a456c64d40e1a3e63b3c24191fc818b3a4403c40bb817601e40158bed15ae32ac185872f075e0e1c3dc874b0776072c062925f1a9d031607f817a817740d424b8d8a80f3125c05d807901c2031456b8c551b16353c18b801b088e4032062c0e1092e02ec04d80c48207) (q (ReplayFast.packedGroup 6 0x4e741108d772372164c28788432bb21fec3f7808307f240bca5d4123824634020bdcd9713ee35dc9cf889d0ff6225c3f487d502d61c445fd83f307ea072c65c8f2328864e7403482a300222e0441a8d770a1e365c9cf8897107a16748039249029e05ec2c692ca82f7365c6bb939f1136214444b88290b3a1c1c6ad89f5148e040429384070b9505e61d8812c82db03fca2b416982f23c8a034ccb90faa4ea49ce858301ea053c1358b810fd20c641558d4b224e3692025c02b17f500fe01e8221273a1f4c3ed92b9105e00fa024c0390092339433b854316690126046803999d202444c8816919ca19dc59a803900562ed4674809108a633ac0248e0718e101260b48ce519d2024402485e9069204ea024c04901ea14646758ce906f600ac5da809103f622040b48ce50cee2cd43f4899102da088419a887507120c242848551052e338c2d9803518e204e446d814f236252ec1dd8293227601a48a1804a82db33a40158bb5012207ec44087d5273a31c20b4c04913222182024c02b176a0124552816919d10126024816d20ca33920b6c17b11021fa43ea802b02da2ed2024c17b11021fa43ea802b176a26440248ce502db19dc0b68b34809304bc08c85190b1e4844024819a82f733a40b9c1fb012105b66388071a73a4ea4110807082d339e40ce41578dca073a037c06f0431055603782b8829701bc258413380de1f22098c06f05dd04b603794de81fb01bc23640f780de0c82078c06f29f503ae037926e81cf01bc84040e580de50e206fc06f0e09037603786b6819f515c02240c980de594a05dcd19014f16040084091804e199c01394c10122009c2f782e9014e17bc00d869106a63f9a053d469095e53c2048c2412201019e03780fc804f0354011c023004e3394011802718461b2400d80c919ee1bac43f8833110220f403180a700ce004463b8d251a06432c89340678b26143c92592ed0932527c67f4027814e15440338c110036029c01380670176037437680cf012103763258651052a3182067c0a70b1a008c015802700ce2e5c05d8b1507fa02cc18c894f0dda56846e8888b01ea1fec29b90c9096e405c15883f31c460eec0e5878f0402064a05dd0870dd6432c048c88b0ff622244288c5901722a22033c0c90d92008c0318027014e046437588810fd220f4ab980b307fa126404484b700ce327c022924b0e8e0042033c3bd1c8a3e8496d40278056024405d8bfd0d92009c731852b110221fc44580470fd21f7c3fd8067197502ee048802300560324067802710fe222c92e87df0175033e1e380151c8e2f7a064c551014d0246015809118ca2c545cb8d2f18210246011802b0122018c5448b9718ca30447af92e0812301bc011802710fe49740488c65188e032407e8c5881933c9c9cf409180360244328802b0192009c0ed887f11162ea492e82ae819332ec11d89c28123029c78883b70b1a00ac374888110fe222c92e87fb0192454c0e583f305ea033c0488bfd06ee32ea048d2d10b2216940488010819f2f7c1bb8c9e8193008c79340a78046006c01580a700c642ba053c12f014e06744cc8c231776340c18b80270a56220443f80f902021f5441487df1e4e3e2c98690b1041616440d880c904a6169422183148193418c00840a782d604bc053892b172e2ff41e392572a864c347e7887f1116069c270925d0ff6410c16d82ff1dfa2f7a05dc52b1cc6011c18b86c906b61fec71e9125078e4c3485882af20864a6427082db034e18a412a81e301be3b0a053c0a702d604bc7938027110221fc44587d50fd21f7c3fd8c251cb6011c19a80bb18ca3a5460840bb87ea0fcc09786c903863e2c1ad81a305ae019c6498cbb01ce449498684e105fd029e09782a1076e3c9c013888110fe222c3ea87e924ba1f7c3fd8c2507e6088417a82c90526510c608897519760abc0538f8a804f4b84a1e40238046154401380230a2e160405d80cd0d06077a011c13105f6490401180cd0192033c06e87dd11164b8479c40dd9cb605fc43387ae819f1644013872f061e0272064c13105f649040d68022813b160425481610aee06fc5804027819a0bec01180c92482009c79c809d002246ec3f9402783f2490417d80c9019a004409880bb00463c4401387af019e398c375888110fe1f543f4925d02fe4e348708f1902a60aac3f340278b0e004417d80cd0a021f3c2c8903b004e126496c852b187903262a880cd05f6004492080bb00463c440648a8918ca3044623880918b103260288011003614ac375888110fe222441e883310a20324287854725920374880934681bb081c0b940c99af2219c64f40bb80de490461783af00460bec0668307073603a479c86c3013a1cbc3a587b9039607941dd8a410b22165c00882b503e1027617d8c5915b624c4003402382620bec187872f172e006c9d08127061e1cbc0668bfd1cb22fe4328802300973464008402381d61c4a008c011011a032402580110046154c0ce4023802203240258cef128e02740118c1f0aaa33b4639817719c101e6462801a80970fbc008804b128e027405d834d078e01e433b83e507424b942aa928116da56ec5b0407980f2163c008885f00f102ee0088e91009600444a3809d0742037462793550aa6006c629814b1871012e02585530021012e008808d0176012c6a680dd1b02) (ReplayFast.packedGroup 6 0x1fa43ea887f08a603345828b2f27524e7472c8b870d8a17a4045801b04a218bc2338b6a8117011c1a68001057652eca21814f01b20eec16790730bd6494c8cf8515002102162b9801080db0bf400840398d8e31fa00cc02b0032026c0fd888b0ff602bc33b83b9007202142c580c901162bcc0368b04811700640578039013602141dc858b019219dc0458a511152042c531408b8032026c0fd88810faa02149ce8225045602bc01c801b0772162c064888910a2171c33b887f08a60c74302808b168223a436184d5001e467c0b680490e2614441e782b68117026c0fd888b0ff6222442886770ede074c96692df12120fe405883c1077e134c0c74085807200641dc80850e42497a042c019013607ec0578677163a293c0e9888910a22cbca858b228073006404d81fb110220a43ea80af0cee022c01c8a4f1e3e2bc201cc019013602bc33b81fb110204bc04587d50072298c8ad8b048073006404d80af0cee07ec045888b0ff600e4579806da01e292a01cc019013607ec44087d50cee0c649ce87d902be294200cc67701aa07ec44587fb007255cc00c8b2f02c62c7200cc0390cee035400c8b4100d31c8471095e90d020f841a340198bfe03540348677007201b40fd888b0ff605fc41e8163010a006400884a9293e2e1c01585e90d8a0574254858f0cee07ec444885110fe17fc582919f0a1204cca7b866f095a1644359812129b603f200cc711160a0c641a48b870032143c5b5408583f621fc41984530d561b84a888b6b170e00440918f172496143c97692a109a211a4410406d83f6222c3fd8b390656058c036403980d219dc06a8453003600e402288e706522c843a38011010306f45914039805601a433b80d508a600e400a8af31f1202040084039803601a433b80d503f605fc3ea8319273a057c59c8349167a17a401c88ed0632021201cc6e5033a0b5401c40858e8e01248ea801080d303540fd887f24ba05fc3ea816b0b8e1cb4073801b0a0201a40c68677010a1b0c0bd8319273a08ac0af818b06921f3c0798b3d0b221c2c346869304f606a471d81dd2339021606a80690cee063400d8eaf03f6221c42c887f08a60d340bf87d512122c149ce93a9045608941a48b870d8a17a48cf80db16d617ec23385110c5e0b94042418d81aa19dcacb8069003607ec43f8833165e0ca459081ab0e8e2cac0089083164505fe2ff888103f6009a0bdc67701aa07ec43f925d08a61624396850101ce0ed45788af3160a47641f59646815f02bc01583b901ed02be04d817b005602ba0bdc67714b62ce4022809b03f6222c3fd88810fd21f542c5802b009a0ee47e480c916f905c616d818e82db19dc00d809b03f62224428887f10664974440883d08a6048c0b68b7d14c64b7c5a0416d8022048c97f820d05ce05b452b8b3525be2d8a0b6c50f1e3a4bb416992488247004484d85972059047e28288c481f73ce45fe40af8cee07ec44088290faa1b9409380131e3e296a045c19d025e2bdc4798b5f02160d42041ccf702e23662025c08d1b2900f601e804b0106048a025c08b0aa200f601e8d97009632e46d28d7701f6004408f8d9701f600440578d5b0106567c68040af9972012c0418d01007a02bc6d2411f90122b9207dccb91b2e35dc01e8da50096020c6808581025a0ebc5c080fb18c60e1c08f83bb0952544433985cf0049047e9cf8167112e0aacacc40fb997200f46d2804b079a3c6c0b3889705261fa48e48636815f099c9208ae48107012c01e80fb07de369465c8745063235dc96a86cd10321c3c17a8897113a1f543f4876f273a352c572822105260a8c1458b8080d31b7c0c8403d82da28e401e87230b0e1544077850128f602ba01ecd97007a047c28b806915ca16040158bfb02da340406483b91972020c9d4822d0fb5047e034808b95ca00ac5fd8d5b01fe35dc8d78cb8807b00440b68d97197200f4572811f1aee00feab691b8807b32e4008816d1b2e00ac5fd8d01011600f4110939d0fb621440bd803f1ab505ee08c94ff03960632045c02b17f632e418c80111b2e35dc6e9801b0156022c74f91d482db1c9418791e31d3a02ac00d8d7702da1aac077866f23861264280839d1b2e022c008416d9d3a1f94af683dd07b6139c1a340fb87de36940348cb90e8a35dc07d8d97023e21ca07dc6cd00d22b940158bfb0ede2274387859102da0d940a780fa82db01a45728bfb0ede0c6428485170d46356c8ad87d326fa18e207dc16d0aa2356a034c06922be3692034cd7702f632e436680fb1a0200ac5fd83c3063205fc3878897113a1fa43fd83a707ea072c034417f80562fec18c80fb1a020f0c2c1859102fe1fa41d3814f214505fe2d485a701f634041e185c70d9a05ac51987f5112e0fd41f9870d05b60bfa0bdcd7701f634040158bfb1b2e27dc0bd939f0b3a318c44b83171eba1fa40e58cb900d20e9a07dc58302f1020e57280ff1ab6020c2a88d9681072b9407f8d5b01f60a840e980830fb61f543cd88510fea0fd41fc82d902fe00440c6cfd31aed05fe5198d770b9a16442cf859b06b1020e572817f01fe356c07a8d7703a632e49ce88730442369404188550b9a164417e814f046647047e28c62810732e43fd879d07ea0fe41dd83bd05ea318c04182d10dfe57a2041c57f0106430c11b417f95ca074c0088cb902a6))) (q (ReplayFast.packedGroup 6 0x8540198bbb1752058c7c48bfc806700ac005809103f622043ea8215002200340ab800f0b1a451c44587fb1112214441e939d1e6a31dc448816300a1008e00585170111007600580910692006c1db86ff03f621fc4198887101e114c01180330086119c84180110a2e56141b085ad003a3a4c220869309de124a00ec6ff0016145cac283610b5a3a4c00e869280870244006802b001e33fc0458bf880670034015800f17be00cc5b24023801602441a4801b001e1bfc0fd887f1066221c407845312f2327c65b90830022145c1b085ad1d261a4c27792470882007646585d5030a0d92006d241001a00440058517002a0334397830f2121005e0058517005625bc447400d802a02441c280cd001a0c3c24b879f0ab2002c007858b003601442dd8a8313e612f4070400d803a00340078497002e297200ec015012207ec440883d001a003c00b849716522ddc8dc8b64802f125c0488385061e156400a80cd001e01442dd91d105663e6a00ac551001500361d789870017002c3ac801700160034097800f002a0edc01381fb11021f543f48023003a03d404b94ff00e2072c0f68083110a327a011c01500ce002a00ac0170046009c0068e7908a6003c097802b001603ec00a8a9c8047005c006800f004601340fd80951556010c54e409588a61eb4006404d80c6003400790a480470034097800f1e51005e0058759025e003c6ae89d90046005c66c944108a61b0c00582a112660a6c8a9874909c2069c0b84017801630bc559400b9566032c01381fb0016003c00b8cd9025e357400680430659005e5598017004d002e013800b156601341c2913e809b00340058ab3009a040407c81fb11021f54097800f03de0e2400d80951a062cec63b939d04460124361800f133207ec443880f10fe114c1a6850b233e026c67f826d000209743d8878b040a1d44212845f2802125204dc1fb10fe20cc6939622812b002c559801b03de003c0fd887f106602541a487cf196e1644b118c9e812b00340058ab3003604bc0f781fb11021f549ce808b001e2e0c0fd887f1066114c15883f706921f3c127816f1b45022e0fd88810faa4e7444587fb08a64efc9c58e08809b07ec44087d510fa0032021c8810faa04d2019c00f19ca34bc64f400b801a04bc015800f008603ec00e80ff119e2b6c013834915c6002c0194043803a003400780ff004e010c00b8aaa8087003c00680ff025e00ac3d78a5d1a5e2a7200ecde5001b003400e8043001e28a4026802b0036008c0fd88890116049c5238bde811700ac07b80170771013600780430056003453a812f004e00ac02640438122125c2f781fb111221444408829003a003401580cb1cde049ca898441008604ac7b192df14d90076097800f024a17bc0158bd91cde11042998be4801b04bc007800d019604942c4802b02f22eec5d480910e5a140400e400da48200ac097800f001a04fc5d4400d8dca00ac097816b001e022c0068124811700ac097800f011604fc5dd408b805604bc093800f0786391c09f8bde810f0edc27f400b83f622242298a47001501360078bfd03f6222c3fd8bdf009a00441f6825b1752049c8078bba809b07ec440883d001e169496481531751010e1299511002100ce56480ff1a8500662cb8010802b4ec444087e9001e00ac53a9067044205f2009c1fb10fe20cc443885908a60d3423392ed0c5a18bc2a582e504b21e0c2ad400f803203540fd888108a600540268221202203d49b984410b6608fc004812f010e0d24184801b088e1f549ce833305421b9419b869b01162a54878803301ee003c00986fd017500ce11083af12160b1c15e84a91e42010a007c96503f6222c3fd888910a2114c37280f7025a004c6378a21259a00cc00782f68013162c8a38008811732544bf82a6810f07a40ca4081822611e202ec1150b16129c02e810d012a12dc004406ba93e1a4487d84b305a1013600c8e1101aa013400c86e50aae0e24184811500d60de42d98057109e48b42c58519006a04e446d814d03fa06d40ef816480bb0b4437f8692809b00641d7830b133a04b425f8902808704bc008833303f6220441e87d5042a021c19b86a11fbe19ca00ec1fb11161fec77493be802b010c01580d503f6222442880190b66013418483492ae601ac04084a907da005402e801d012a235c4478ddb00361424277891f0b962f642ce8bce80bb12a42c092bb2606494c2b9951129264ba4355805c8103006406a83092ae601ac021802b009a004406a834903f621fc419925d110220f4229808b0e5a005404d80810035026e53d8baf23722f92045c0430056013400880d50692006418481fb10fe20cc92e8881107a114c00d808114f62ebc5f291b927420052040c011011602045d590831745022e5de908300910206b2391d90b2238ac7b3404d8032025c07583b70b1e00ac2ff81e924ee447c165830906f2041c859404381aa029400cc019019a0bec397808b00560c3c00b8043009a34fc68c8011156a0272021c019019a0bec0fd8881011619dc00b830f0e5e1f54229801b1a7e010c55a822102c24e7400880810089010e00c82fb0e5e03340fd808b0cee005c18783850d8621fc92e8d3f156a0584091870b22c60a6c8e883bb05ce010c3068e9d1f3612f487e408b8cee00ac00c82fb070a07ec44388591102) (q (ReplayFast.packedGroup 6 0x2760048be28137002463d4095801233ea049c00915bd02460048a60811f00245df408b80122eb2041c00917ad01fe0048c3e80fb00245ae407b80122dea03bc009167d01c60048b8880df002462e40638012342202ec0091981015e0048d7e80ab00246cf4051801231aa026c0091ac500e60048b2c806b002460a40338012325a014c0091805009e0048b18804b0024556402380122a7a00ec00915d900660048b68802f00245814015801229e2009c0091599003e0048a8c801b0024560400b8c9e006a004c00b0026427c005801d002602442c58009001a00ac1c4800f050e008c146400f8016005422b844f002e02441c48173110e203c229801b0b16003c13682650066043416e401580160074048838908a6006c2c58009001a00ac00c826d1506231400a81888033002c00980910712006c2c58287051a19843448a831189005e005801d0026162c0048091071200340158019002e0a1c011c6870772037a00bc0190cc2002c00e801301220e242c58009002e115c76085c3089e05cc443880f08a6006c006802b001e0994134827b006604342a88183006a00a446d80ad0a0a3dd41008a5513e60ee414f8165019201dc29085c517061c241ca40198016007400980910712002400b84571d82114c89b873b0b9e444a00bc00b002602441c4858b002e2a0c13686610519005e00e800b0b16451c04883890036003408f88c527be13f40a380bf03e60d8a00ac3b901c9004e00a8039004e00e411080170cc20a0c13b801b03f622043ea800f003a00ac03881fb1102222c3fd802300021f540078019066e082c34f86a10d3601340128d95002635ba026c009001e2dfc0098b64804b07ec44087d50416222c3fd888910a21e5c229801d001a018c007802519fe004c0244025a59a28840e992df056617442699327296900660fd888b0ff62224428800d001e00740158bbb2002045c5fc83f5234a02e41dd8bfd004a544400c40238faa1e5c006800f00120074015833d14ea2eec57f9001022e49fc6de401783f622043ea87970072114c006800f0442002400e802b002e03d4207833d0712084c53a8bbb15fe045c8df82ad1b79005e01c80090046007400b803900aa070422980390012003c1c4806f0dbe16ec028920e804700e4229802b0012008400583630036450423c80228073218c00540098072002c2a8801d012200241208231071208fc11081fb11021f5400d82a10056003c10a80570a32013484c814f292611f402e807194ea4e7454e405d801e192401581fb11021f5410a888b0ff62224428879708a60174038939d066e327c65b869f0d420c6c0094071801a003c00e802b12562eec8008ba907f2577c2e882d9078213c40c7405d801a00ac007833d02ea2eea02bc00b012207ec44087d50f2e0074006802b001e03d4086833d1d6a2eec53a8ba927ca0042026c009047e08c40058039245a024428c88db216500e6005855101220e240048241044207ec44087d5003a0034015800f00fa01ec46a892f067a10447a240098016162c3ac809103f6221c40784530036003c01c803300ae0022019d14713de4f1c3b28a308013002c2c5809100722a0c3ac82a1009a0994038800900ba09ec019407180161544048838903f622043ea845300360074006802b001e03d429a8147021a093446281891ce63ad4277900100221fcc15493a919750176005804d0aa2002c28c809104ca48b40148505011e01747ba404d81220e247ec4039a74a0242019c09108a6006c1c48fe7097a1cea014c389003a00341438265023a00d2011c389031100760058023089e024401486ab0dbe102c00e800f2a22055c02885bb22ba02441c489f300350076005858d01e200a400e85e10315007635680910dc21b7c00e87cf01221aac33784a9094629f200ec6ff0a02573c2c883610022055c007801b012207ec43f88330066007434e8d7925da368a014c00b004614c4005811b001602440118457089e055c0998029213203742f3804d02ba0044006800f00e2020c59d807f011600cc01c408b8ce6441c3f284a31ead020e00580910046115c22781570052426406e85e7009a057400881fb11161fec0078163006600e45bb8b831f122ca201cc00b08ae0244099844f0056055c91c802906ce013484c8071053a0574088801b0b1a003c03f803902b2020c028838913e5020e34185c08073055c048800f0b7601441c481bb082e061c7cd403382ae002c04881fb10fe163400780f1003a00cc65d80391af101c600584570052002c0488457089e4264038407f8016115c0148091089e4264257867300e3173c95293a6805301fc0148390809b04cc25640238046005498e804d285e126403884c5285e3b8c005809101123bdc916826501061bfc2c680c88107126400580890d6a024403881c50f9a1012026c0150046002c04486ad0122163402684c9093201c404183e10fc9020e00580890a2e163402684c9093201c427186ad0b7a57b2038c00b0112145c008850902ae003c04881fb110220f4028855e809b002c2c69147263a1ad43568091012612cc9168265274e0cfcafc40438a2e0042011c00b0aa2008a019c157012207ec43f925d001a00ac0078bbb17be2ff42978ba8804708840118011001a055c007800b0b1a451c04881fb11161fec44087d50056) (ReplayFast.packedGroup 6 0x9a026c45d005a00dc026864b023a0444035864b006e00b402c806306123ef405e826f00a90166325806f023a01a402c406f806e012400983091f7a269c05240698f660784016800901264c7c00240598c9602b43d983091f7a0112026c07d009a02b401180ef00de02aa026c04d00fa01fc015801500b203743308037001202ac68b80ef00921dbc44e870f0b22384405d800e80b3013403e807f0056005400482f90cc200dc0558d1701de016402480a50ede074c44e939300d21c3a03fc04d005a01fa03ec04d005a01f403fc66101c901f603e8037009a0f0c02480ef0cc202aa03ec02d001200dc04d80ad00ba03bc0558e11293e0114006800501ce12647fd406f805a00dc02e80ad0d9a026c03785a50e1e226c4288e110a7a0112037c00900a6003c01691dd293d014e00480430b1603ca026c02d08ba00dc02680ab00a601ae1dd80d507121912029c45d009a02ac02991ed0c860c2413a806a80a700dc01683e50bea39da026c02d01c203bc02c80ad013a00dc0048049078600b4310876f113a1f2c2c8800f108e045a01bce59006d00160028032806f00242a8800901d21a0c0168863007a041c23c80ab0066045c1ec8037069a0e148fe80ef0cee036a01bc009005a03a4acf8683006603c405580ef07b2045c0838479073647f2019c58b008602e4029800f8172010c043400d825a0112004c32f007a00b4019808900fa037c04b80d5009a00ac00a80a3001201bc03f803704ce003a004c00d018a043c4ef809501060022006c007033a065c041800c814700ac00a804d012e01f406f80890066028c0588007033a020c006885b00d208ca058c32f007a02e4a4f80ab0bd2025c05180330056005418c804d00fa037c01680d50112031405880950106002405b80cf00d218ca058c32f007a031404b80a3006600ac00a8319009a01f406f8177201a02ba028c15301c5013603e80df006600b404b832f007a013402880c500560c7c0318015201a201400e409780fa00cc016832f007a00ac00a831901620134062900d1d76037400e80f50b1e03ac04b81e9223e3852058c0c9016203361a480aa819300cc0158015063201f406f8089065e00f406483c3018a025401b80cd1d7502c6365802b002a01f406f808900660cbc01e8677016201a43878897113a1f543f481030ff604949d49443019a0fcc112937480d3053c2c8806901da020c2cb8153012502c6019802b002a0c6403e80df011200b41d3937f28ae1fac3f7822101ea4ab444e8065025e4e7c058407d811200cc016832f007a19dc03e807100f60314068949f015617a4365813112be0062098c3190241034624c8a3f01710226019802d065e00f433b8e1100fa01c408387ab093202e4286803d018a19dc88080ab0bd21b2c51a95a702a60c6400a8eaf012100ce0198e11065e00f403ac677007100ce197803d0cee00e4016832f01be01740198045006e01d401140378b1e00dc04b83b7017204c4264810701a101d6056805d0d9a026c019804501ce074c52080891cca035403a8014815f01240578805002502c605280ad002602c402b8f69009104969ce8125067904be004824c825b074c011412b827616946d6410b821603f40888ecc8217042c76840f38172032a071c59701c611dc34c80f2824b008c07f80328247022c008409d80560272090c02b0029047e0628784810f021c04240f181e2029208ec0ab001600f2085c10b2415045e05d80550b26015a076c0a7017203b200dc49500350456249801a8227118c00d4111890a006a086c4830035042e243801a8203124400d40fd8912006a07dc48b003503e6247801a81df119c00d40118aea0042076c5770021032e2bc8010817312a400840b389560042047c15b0021022e2c18010810f15fc00840838b1e0842025c04b015500a639693a0802f04bc6ae401581de00b40148015011e020c00b8677007a032c09380b325be21443fc900f0115020e0168029002a020c1f680ec8107023c00a812703a600b4014808b10e6027200ac015017200b401480f9007a19dc00b806703d2037407580970b1e021c093911f002200dc0cf808281f300b4832801481db004407680ef81be005c33b8497007903b6045808f07864c7c04e40e38ac2210c42087ef113640aa059c59d0139022607f8e6480eb03d48c940738e5a14043544069812a1674024402d80e601a40398e2100ea55cc01640758dbe01ce07c91272ae603b403a80f9020e55cc03980ed0e4200ac05984a301de1a4c1818e9306821aac071867124be0a7c1dc802f01120d7425b873d210903be07c80b30e4200ac257814b077202261fe80ed011203bc1a089b12bd903e607c80ed0e42037c184910703ce1ab435580e30ce2457492f858b057a14dc0a4828681f30f1492687210ce21aac2fe82f2819f033c09340ed839216143908501026e1aac076866e81bf0c2c39786930e5e4e0454581b9075e3d6c06f82431b5503de33b803c81e7225c387400980124cf201ec009007903c600483268147002405140e7801242aa063c009018d01660048058817b002405e40ab801202aa072c0090a590386004823c81bb002441a40db801218ea06ac0092175033600494328193002485440bb80123be205cc009127102c60048d46815f002462540ad8012328a052c0091ae5)))) (q (q (ReplayFast.packedGroup 6 0x19dc03886ab000a034433a924d00a636d45874053809a49340138001078e425c4ef806901d9014600a901e8097009c0268001006600a400e87070096311c6308c5901de167495891ad1072226c036939e8097009c0268001006600a4015804b024e2fe45ef80ef0b3a3bf49d591ac809700041e380710d5a003c0138029003a1c1c026807d008e35bc025807b1dea03bc01c808b00ee018c8f340478b22165c05380b90109009e014801d0002001c032800f0086006451480271a850066032802b078e011c00c84ef001a40c2023c00f00ca19dc03e859d007e2d4a013c59d00f90006016805b000235e400a801d002f352462680c5062e19dc5b580eb201a2b3a000c01d00a603bc36880290002319462080c500a9000600b805b00a200a46ec80ff062e014c07786d1009a003c03886ad023e28f457380270002022c03b8005008e00440428181011e02cc0318e93058100061ec804523fa4ac47f580fb0001009e00a802680b7014c014802b17fa2e6c369801d17b22f9406280ef00ab4ac42c88045017201c405386ad0109014e016804d005631a46d18c01003a358409d850b018a376429382a510621f7400a8e8301d62e1a028c049009a00ac02a802d00a2016c02983170bd2007403280c50d150156016805480fb0c5c1e38ff72c120a241ab407b98b237646b74079a3ea47bc07e8ec680ef4a0ca248084808b164c2d2804480db01b4062806e804b00948944005a4ca001203ac025181501ce012836880e34b94002406f804a3c9a036c025069501ae01280a080d30094a8e4067804a33e2024c02500910196012819c80c700941f24061804a33da02fc025177901760128bba80b700945e04059804a33fa02bc025184101560128c2880a700946814051804a341a027c3a1000900663d98bce802b1c9c0024001800a3a44002801500020144027855300560a3c37786630cd211ec03c815506623b2a00ac00500a2013c2a982811d9a482c00a80f923e2414421780191d95000601284cd0182030c8e7903300a2000416b805f00a607ac0f1875105c6424c0a08ecd2a564092029c1af034a424c0a1912c80a30014012804f1d9a016c028862104da09dc7eb920b002a03e48f8920d0f4214e4729920905c247a2028c00500a209dc36d405183aa09dc00a404f800a19ac14680051d9a154c36d920b002a03e40ea91f10db24a7c9f38fb9009e1bf42e1404da6aa0012023d4ed000901160028727011a3664022864b0016367436c8fb8808b00940028e910cd6302c1f281088087001404685432089005e00b803f06850106077800b23fd00fe2a18004807b0c5c36980c50bd2257a01dce91000900e60208006806f38bc81080fd204d00d67b28fe28007000c7a5810d2c6500ce36586cd027500be313812a805315540024027800a4d5405a91fe804b48140024023805e25bc175401d8aa6001200dc10b1d920056085801523fd006600286d90cb6392200ac10123f5004e07c8ec8801f19ac002400d842e0012004c08d000b00144318008800b0064016800d001e004c002801d0786008a009c057078602b2002c037005a003c0068047000a045c00c80270a1e004c02a805d017a00fa009c3c30d9a01144f5853c801f011c0168005022e006401380370092009403180950136143c36681510a8d003601b802d000a00640068049004a018c98f809a801b00b400c802b002a011c0028117001e004c00680ad00a20292009c03700ba02f40a991c0801b4c7c3668045001a2902007c02d003200ac00a8047000a045c01e8013003a008c049850f0d9a0c642df9235112e180c300860526e50016090802d0012010c01b80470032162c002806300ba02f400791c1029e03ca007c02d006e03540168047003200dc00280bd0012162c01380b9293e00cc54181fd071244aa002c0370032011c004858b004e001402280e70046026c056800d0a7a216c3668a41109621341e487d5101a20dc18e854d0a8e593c05c949f1e6a0cdc08e844101a6006a002c037003200b400480430b1600141dd80d50172032ca49866f071244ea002c02d008e002400780051a2d003e0048053029e46c43f7889d0e1e16440074019824200d400c802d001200a434180328053041c0408019004e00b41ec811723fa05ac0048523023240f40a28ef3215a00ec06b8776803300b401e8067003219dc0384019801200e402c806701ee006402682f50051016601e806700e900e601b803d006a19dc03b403582360022013c02d006e01840138121007200d402381031096225c02c804900c6025408980ef0b3a4e7c75c85cd079e519416f4059805a009c0908039006a011c02c80830692039202cc103112e00dc0b580d5015e290c031939f012900d601a8349015a03bc0554035805a009c01b809b0012017401c8121006a046402380e71fee088403240478aa2002201cc03d0cee00dc0138121005a05ac00480c700ee00e400c8071008e154403d404d903205a42c885a5029e01b2023c0610012148c439843d0b7e059c0e888970faa1fa49ce93a92362011c06c810502261de47dd4027804e0134016803d0cee0064038805901de1b3442480ab24ba527c039870f022e02e202cc03700ee0064038809101de14f4055807300f5009e01b804d005a00f433b8077003201c41e380ef019a) (q (ReplayFast.packedGroup 4 0x40a081432a42064c03886ad001e00a400e804d000a0024016802b051e0a34013830300460084035858f10223b2c03a8011242e484c8c5802f243100c6062800f0002548400e814302820134004802d025200ac006813b001600c40c9803f051e0a340138303004201ac765803c807f00040a081432a42064c007801d009a00240168035060609c4035923d007b01cc90c4035801e0134004802b013e0a44131803f0ac500c600780012a4200740a18141009a0014004802b00620094019c09f052202fc09e803f12dd00960079521001200b41848311060609c4035801f247a026401292188063003c004802b051e0a34184802126d63b2c01a86770731009e161828e801b1b34285859d255d001623c847b0062030409e40018012009c0268001006600a40028049001a012c0338061007a015a025c7070b3a0144062805901de46b441c889b00de4e7a006c02b024e017c02e859d01de0314958400580e21ab40138001005200ac02580c5001a049c02880a9078e277c053800501a20212028c00f00a10036013804b018a000400a8029009a014c02a850b252e20b441388310cee203c02d8b1318b6404c006800b09de045202dd25d269e0aba02ac0c5188a19dc18b8b63201a03ac56340538002012c0268027001e0314028813b0016) (ReplayFast.packedGroup 3 0x1644022812280230f1c000804d000a003c00d84ef00e21b04356804726b5001e000804d000a003c00d84ef005200740048065000e010c1e380190f66350a005c0010282050ca908193001e00740268009005648f417594ff0ac5000e062800f000254840a18141005200740268005001204a40158031024e0044005828f051a0c24110936b00423b2c001838f216a2a1a005c011001e00040a18141005200740268005001200ac019952100120c241888303004a09c4005801f247a2b7404c80028023003c000952102860504014801d009a0014004802d0326004401a830304e201ac91e807524263b5407e92188023))) (q (ReplayFast.packedGroup 2 0x24016802b1af2368c3d780ef001647fc76480f900f1000e00780290002013400280090252001c00180190022311c6308c5901de003400991fe8033001c00180710d8200a402680090092012c0304011801200a40038003001e00040a0804d000a00dc03886ad2a420074016802b0022049c6b7807d0072) (q (ReplayFast.packedGroup 1 0x1c0048041002e2f92004c0070006003c0008141009a001401b801d005a00ac6008d61054a03140058078800f000c0078001028201340028037003a) (ReplayFast.packedGroup 0 0x27803b009a005401680010056001400e800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38663 : (runProg 6 (evenMask 217) (s38663,get4 s38663 0) p38663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h102 h107 h108 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s38663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7096,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4623,(R (R Z7753 u28 28) u119 119),(R u1 Z814 1)⟩,⟨Z1637,Z5411,Z1637,Z1637⟩,⟨(R u54 Z2561 54),Z6682,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7224,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4954 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1821,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1821,Z1821⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6791 u68 68),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z460,Z4235,Z7398,Z460⟩,⟨(R u120 Z1212 120),Z5203,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5641,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u126 Z3205 126),(R Z6875 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z681,(R Z4415 u93 93),(R Z7591 u28 28),Z681⟩,⟨(R u84 Z1422 84),Z5301,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5817,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3425,Z6975,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨Z864,Z4654,(R Z7781 u119 119),Z864⟩,⟨(R u1 Z1663 1),Z5436,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6730 u68 68) u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z3923,Z7266,(R u7 Z314 7)⟩,⟨Z1076,(R Z4978 u93 93),Z1076,Z1076⟩,⟨(R u102 Z1899 102),(R (R Z5554 u93 93) u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2947 57),(R Z6813 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4283,Z7436,Z484⟩,⟨(R u57 Z1250 57),(R Z5225 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u107 107),(R (R Z5679 u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6895,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4463,Z7613,(R u7 Z707 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5330 u93 93),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2409,Z5855,Z2409,Z2409⟩,⟨Z3470,Z7002,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7157 u119 119),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z4703,(R Z7832 u119 119),(R u84 Z903 84)⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R Z2661 u119 119),(R Z6748 u68 68),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4087 u107 107),(R Z7297 u28 28),(R u71 Z331 71)⟩,⟨Z1110,Z5019,Z1110,Z1110⟩,⟨(R u102 Z1968 102),(R Z5586 u93 93),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,(R Z6837 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4319,(R Z7467 u119 119),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1331,Z5246,Z1331,Z1331⟩,⟨Z2207,(R Z5754 u107 107),Z2207,Z2207⟩,⟨Z3324,Z6919,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z746 71),(R Z4507 u100 100),Z7653,(R u71 Z746 71)⟩,⟨Z1556,Z5351,Z1556,Z1556⟩,⟨Z2451,(R Z6018 u68 68),Z2451,Z2451⟩,⟨Z3522,(R Z7036 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,Z7189,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4935,Z943,Z943⟩,⟨Z1768,Z5494,Z1768,Z1768⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6771 u68 68),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,Z7341,(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5617 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R (R Z6855 u68 68) u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4375 u93 93) u100 100),(R Z7526 u28 28),(R Z646 u93 93)⟩,⟨Z1372,(R Z5277 u107 107),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z5782,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨Z787,Z4583,Z7718,Z787⟩,⟨Z1598,(R Z5385 u107 107),Z1598,Z1598⟩,⟨(R u108 Z2498 108),Z6382,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3574,Z7065,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,Z7101,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4628,(R Z7760 u28 28),(R u1 Z823 1)⟩,⟨Z1642,(R Z5421 u93 93),Z1642,Z1642⟩,⟨(R u54 Z2573 54),(R Z6715 u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3863,Z7240,(R (R Z270 u8 8) u38 38)⟩,⟨(R u84 Z1018 84),Z4960,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,(R (R Z5527 u93 93) u100 100),Z1828,Z1828⟩,⟨(R u120 Z2923 120),(R Z6797 u68 68),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u76 Z467 76),Z4249,Z7404,(R u76 Z467 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5209,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨Z3231,(R (R Z6883 u68 68) u119 119),Z3231,Z3231⟩⟩,⟨⟨Z687,Z4429,(R (R Z7596 u28 28) u119 119),Z687⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5312,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2390 126),Z5823,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,Z6983,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R (R Z7136 u28 28) u119 119),(R u65 Z28 65)⟩,⟨Z882,Z4670,(R Z7795 u119 119),Z882⟩,⟨(R u1 Z1674 1),Z5442,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2626,(R Z6734 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z318 71),Z4053,(R Z7271 u119 119),(R u71 Z318 71)⟩,⟨Z1082,Z4984,Z1082,Z1082⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5560 u93 93),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2952 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,Z4288,(R Z7445 u28 28),Z493⟩,⟨(R u121 Z1270 121),(R Z5229 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5685 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z6900 u119 119),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4477 u100 100) u107 107),Z7618,(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5334 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2420,(R Z5954 u68 68),Z2420,Z2420⟩,⟨Z3475,Z7009,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7162 u119 119),(R u1 Z44 1)⟩,⟨Z907,Z4731,Z907,Z907⟩,⟨Z1728,(R Z5476 u107 107),Z1728,Z1728⟩,⟨(R Z2665 u119 119),(R Z6752 u68 68),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4092,Z7305,(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),(R Z5023 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5591 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3022 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4342,Z7472,(R u108 (R u76 Z588 76) 108)⟩,⟨Z1339,(R Z5251 u100 100),Z1339,Z1339⟩,⟨(R Z2212 u44 44),(R Z5760 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,Z6924,Z3333,Z3333⟩⟩,⟨⟨Z754,(R Z4554 u107 107),Z7680,Z754⟩,⟨Z1563,(R Z5357 u100 100),Z1563,Z1563⟩,⟨Z2463,Z6074,Z2463,Z2463⟩,⟨Z3531,Z7042,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3821,Z7195,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z948 84),Z4939,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1779,Z5502,Z1779,Z1779⟩,⟨(R u84 Z2707 84),(R Z6776 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4201,(R Z7353 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5623 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6860 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4387 u93 93) u107 107),Z7536,(R Z651 u93 93)⟩,⟨Z1378,(R Z5283 u107 107),Z1378,Z1378⟩,⟨Z2325,(R Z5791 u107 107),Z2325,Z2325⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩,⟨⟨Z794,(R Z4592 u107 107),(R Z7736 u28 28),Z794⟩,⟨(R Z1603 u93 93),Z5391,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2509 57),Z6430,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7074,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z7110,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4644,(R (R Z7768 u28 28) u119 119),(R u65 Z840 65)⟩,⟨Z1652,(R Z5425 u93 93),Z1652,Z1652⟩,⟨Z2589,(R Z6720 u68 68),Z2589,Z2589⟩⟩,⟨⟨Z290,Z3875,(R Z7250 u28 28),Z290⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4966 u93 93),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1837,(R Z5544 u93 93),Z1837,Z1837⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),(R Z6801 u68 68),(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨Z473,Z4263,(R Z7413 u28 28),Z473⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5214,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2097 57),(R Z5666 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3247,Z6887,Z3247,Z3247⟩⟩,⟨⟨Z696,(R Z4436 u107 107),Z7603,Z696⟩,⟨(R u76 Z1432 76),(R Z5318 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2401,Z5831,Z2401,Z2401⟩,⟨Z3447,Z6989,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7147,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4676,(R Z7802 u119 119),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),(R Z5447 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,(R Z6739 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z322 71),(R Z4067 u93 93),Z7278,(R u71 Z322 71)⟩,⟨(R u54 Z1089 54),(R Z4992 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1952 102),(R Z5567 u93 93),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2961 121),(R Z6824 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4294,(R Z7451 u28 28),(R Z517 u12 12)⟩,⟨(R Z1282 u93 93),(R Z5235 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2164 108),(R Z5691 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),Z6906,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4486 u100 100),Z7625,(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),(R Z5340 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,(R Z5970 u68 68),Z2431,Z2431⟩,⟨Z3500,Z7020,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7170,(R u65 Z69 65)⟩,⟨Z917,Z4924,Z917,Z917⟩,⟨(R u102 Z1744 102),Z5482,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2674,(R Z6757 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z370 71),Z4098,Z7324,(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z5029,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5597 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R (R Z6846 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z605,Z4350,Z7494,Z605⟩,⟨Z1358,(R Z5257 u100 100),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5767,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3351,(R Z6931 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z768,Z4561,(R Z7694 u28 28),Z768⟩,⟨Z1569,Z5374,Z1569,Z1569⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6138,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7047,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z7202,Z194⟩,⟨Z969,Z4944,Z969,Z969⟩,⟨Z1791,(R (R Z5512 u93 93) u107 107),Z1791,Z1791⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R Z6782 u68 68),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4206 u100 100),(R Z7359 u28 28),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5194 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z5627,Z2035,Z2035⟩,⟨(R u108 Z3107 108),(R Z6864 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z657,(R Z4395 u93 93),Z7571,Z657⟩,⟨Z1386,Z5287,Z1386,Z1386⟩,⟨Z2336,(R Z5797 u107 107),Z2336,Z2336⟩,⟨Z3388,Z6964,Z3388,Z3388⟩⟩,⟨⟨Z798,(R Z4601 u107 107),(R Z7743 u28 28),Z798⟩,⟨Z1614,Z5397,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,Z7122,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4649,Z7774,(R u65 Z849 65)⟩,⟨Z1656,(R Z5431 u100 100),Z1656,Z1656⟩,⟨(R Z2607 u118 118),(R Z6725 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z294,Z3883,(R (R Z7256 u28 28) u119 119),Z294⟩,⟨(R u117 Z1053 117),(R Z4971 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5550 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6809 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4275,Z7421,(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z5673 u100 100) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3260 u125 125),(R Z6891 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z702,Z4445,Z7609,Z702⟩,⟨(R u76 Z1436 76),Z5325,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2405,Z5842,Z2405,Z2405⟩,⟨Z3454,(R Z6996 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,Z7152,(R u1 Z36 1)⟩,⟨Z897,Z4688,(R Z7817 u119 119),Z897⟩,⟨(R u65 Z1700 65),Z5465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6743 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),(R Z4076 u100 100),(R Z7292 u119 119),(R u71 Z327 71)⟩,⟨Z1104,(R Z4996 u100 100),Z1104,Z1104⟩,⟨(R u102 Z1959 102),(R Z5575 u93 93),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6832 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4308,Z7461,(R u76 Z522 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5240,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z5700 u100 100),Z2200,Z2200⟩,⟨Z3320,Z6912,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z739 71),(R Z4492 u100 100),(R Z7645 u28 28),(R u71 Z739 71)⟩,⟨(R Z1547 u93 93),Z5345,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2443,(R Z5998 u68 68),Z2443,Z2443⟩,⟨Z3506,Z7029,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3784,Z7181,Z88⟩,⟨(R Z938 u20 20),Z4929,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1757 102),Z5488,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2693 120),(R Z6762 u68 68),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4103,Z7336,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5035,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z6850 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,Z4367,Z7514,Z626⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z5773,Z2295,Z2295⟩,⟨Z3357,(R Z6936 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z782 u8 8),Z4565,Z7709,(R Z782 u8 8)⟩,⟨Z1586,Z5381,Z1586,Z1586⟩,⟨(R u108 Z2487 108),Z6206,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3568,Z7057,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R Z7217 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z4950,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5516 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R Z6786 u68 68),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨Z450,Z4224,Z7377,Z450⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5199 u107 107),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5633,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3119,(R Z6869 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4400 u93 93),Z7583,(R (R Z677 u30 30) u46 46)⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R Z2346 u125 125),(R Z5806 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,Z6969,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z803 76),(R Z4615 u107 107),(R Z7748 u28 28),(R u76 Z803 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5403,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z7084,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7097 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4624,(R Z7754 u28 28),(R u1 Z817 1)⟩,⟨Z1639,Z5417,Z1639,Z1639⟩,⟨(R u54 Z2566 54),(R Z6686 u119 119),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z247,Z3860,Z7225,Z247⟩,⟨(R u84 Z1011 84),(R Z4957 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1822,(R (R Z5524 u93 93) u100 100),Z1822,Z1822⟩,⟨(R Z2850 u56 56),(R (R Z6792 u68 68) u119 119),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z461 u12 12),Z4246,Z7400,(R Z461 u12 12)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5206,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u102 Z2071 102),Z5642,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3209 126),(R Z6876 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z683,(R Z4419 u93 93),(R Z7592 u28 28),Z683⟩,⟨(R u76 Z1423 76),Z5302,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2384 126),Z5818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7131 u28 28),(R u65 Z25 65)⟩,⟨Z869,Z4655,Z7788,Z869⟩,⟨(R u1 Z1666 1),Z5437,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6731 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),(R Z3939 u107 107),Z7267,(R u7 Z315 7)⟩,⟨Z1077,(R Z4979 u100 100),Z1077,Z1077⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5557 u93 93) u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6815 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z485,Z4285,Z7437,Z485⟩,⟨(R u57 Z1253 57),(R (R Z5226 u93 93) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2136,(R Z5680 u100 100),Z2136,Z2136⟩,⟨(R u126 Z3293 126),Z6896,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4467,Z7615,(R u7 Z710 7)⟩,⟨Z1464,(R (R Z5331 u93 93) u107 107),Z1464,Z1464⟩,⟨Z2411,Z5856,Z2411,Z2411⟩,⟨Z3471,Z7003,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7158,(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4704,Z7835,(R u84 Z904 84)⟩,⟨Z1714,(R Z5473 u107 107),Z1714,Z1714⟩,⟨(R Z2662 u119 119),(R Z6749 u68 68),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z332 71),Z4089,Z7298,(R u71 Z332 71)⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5588 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z3019 57),(R (R Z6838 u68 68) u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4322 u100 100),Z7468,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1336,(R Z5248 u100 100),Z1336,Z1336⟩,⟨Z2208,(R Z5755 u107 107),Z2208,Z2208⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R Z4508 u100 100),Z7660,(R u71 Z748 71)⟩,⟨Z1557,(R (R Z5354 u100 100) u107 107),Z1557,Z1557⟩,⟨(R Z2452 u107 107),(R Z6022 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3524,Z7038,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,Z7191,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z4936,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨(R u84 Z2701 84),(R Z6772 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4195,(R Z7342 u119 119),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5618 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u107 107),(R Z6856 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z647,(R (R Z4376 u93 93) u100 100),(R Z7528 u28 28),Z647⟩,⟨Z1374,(R Z5278 u107 107),Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),Z5788,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨Z788,Z4587,Z7725,Z788⟩,⟨(R Z1600 u93 93),(R Z5388 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2499 108),(R Z6410 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3575,Z7066,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7102,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4631,(R Z7761 u28 28),(R u1 Z825 1)⟩,⟨Z1643,(R (R Z5422 u93 93) u107 107),Z1643,Z1643⟩,⟨Z2576,(R Z6716 u68 68),Z2576,Z2576⟩⟩,⟨⟨Z287,Z3864,Z7241,Z287⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4961,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1830,(R (R Z5530 u93 93) u100 100),Z1830,Z1830⟩,⟨(R u120 Z2924 120),(R Z6798 u68 68),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u76 Z469 76),Z4251,Z7406,(R u76 Z469 76)⟩,⟨(R u120 Z1223 120),(R Z5210 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2086 57),(R (R Z5663 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6884,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z692,Z4431,Z7597,Z692⟩,⟨(R u84 Z1429 84),(R Z5313 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5826,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3443,Z6984,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,Z7138,(R u65 Z29 65)⟩,⟨Z884,Z4671,(R Z7796 u119 119),Z884⟩,⟨(R u1 Z1675 1),(R Z5444 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z6735 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z4055,Z7273,(R u71 Z319 71)⟩,⟨(R u54 Z1083 54),Z4985,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1911 117),(R Z5564 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2955 121),(R Z6821 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,Z4289,(R Z7446 u28 28),Z512⟩,⟨(R u121 Z1271 121),(R Z5230 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5686 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),Z6902,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4478 u100 100) u107 107),Z7621,(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5335 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R Z5958 u68 68),Z2423,Z2423⟩,⟨Z3489,Z7014,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7164,(R u65 Z66 65)⟩,⟨Z909,Z4921,Z909,Z909⟩,⟨(R Z1734 u38 38),(R Z5479 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2666,(R Z6753 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4094,Z7313,(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),(R Z5024 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5592 u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z3029 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4343,Z7474,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1340,(R Z5252 u100 100),Z1340,Z1340⟩,⟨(R Z2213 u44 44),Z5761,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z4555 u107 107),(R Z7689 u28 28),Z758⟩,⟨Z1564,(R Z5361 u100 100),Z1564,Z1564⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6078,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3545,(R Z7043 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3823,Z7197,(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z950 84),(R Z4940 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,Z5508,Z1787,Z1787⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6777 u68 68),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R Z7355 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5050,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5624 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6861 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4391 u93 93),Z7541,Z652⟩,⟨Z1379,(R Z5284 u107 107),Z1379,Z1379⟩,⟨Z2330,(R Z5794 u107 107),Z2330,Z2330⟩,⟨Z3384,Z6960,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z795 76),(R Z4594 u107 107),(R Z7738 u28 28),(R u76 Z795 76)⟩,⟨Z1604,Z5392,Z1604,Z1604⟩,⟨(R u57 Z2515 57),(R Z6494 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7075,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R Z7118 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4645,Z7769,(R u65 Z843 65)⟩,⟨Z1653,(R Z5426 u93 93),Z1653,Z1653⟩,⟨Z2590,(R (R Z6721 u28 28) u68 68),Z2590,Z2590⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R Z7252 u28 28),(R u102 Z291 102)⟩,⟨Z1023,(R (R Z4967 u93 93) u100 100),Z1023,Z1023⟩,⟨(R Z1839 u44 44),(R Z5545 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),(R Z6804 u68 68),(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨Z476,(R Z4266 u100 100),Z7415,Z476⟩,⟨(R u120 Z1228 120),Z5215,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2099 57),(R Z5670 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3256,Z6888,Z3256,Z3256⟩⟩,⟨⟨Z699,Z4437,Z7605,Z699⟩,⟨Z1433,Z5319,Z1433,Z1433⟩,⟨Z2402,Z5837,Z2402,Z2402⟩,⟨Z3449,(R Z6993 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7149,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4685,Z7806,(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),(R Z5448 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,(R Z6740 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z324 71),Z4071,Z7284,(R u71 Z324 71)⟩,⟨(R u54 Z1092 54),(R (R Z4993 u100 100) u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u102 Z1954 102),(R Z5570 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2962 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4295,Z7456,(R Z518 u12 12)⟩,⟨Z1288,Z5237,Z1288,Z1288⟩,⟨(R u108 Z2173 108),(R Z5692 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z4489 u100 100),(R Z7626 u119 119),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),Z5342,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2435,(R Z5978 u68 68),Z2435,Z2435⟩,⟨Z3501,(R Z7021 u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7172 u119 119),(R u65 Z70 65)⟩,⟨Z928,(R Z4925 u100 100),Z928,Z928⟩,⟨Z1746,Z5483,Z1746,Z1746⟩,⟨Z2680,(R Z6758 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R Z386 u68 68),Z4099,Z7325,(R Z386 u68 68)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5608 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,Z4351,(R Z7502 u28 28),Z609⟩,⟨Z1361,(R Z5268 u107 107),Z1361,Z1361⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5768,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨Z774,Z4562,Z7705,Z774⟩,⟨Z1572,Z5375,Z1572,Z1572⟩,⟨(R u108 Z2481 108),Z6142,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3563,Z7048,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z7207,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4945,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,(R Z5513 u93 93),Z1803,Z1803⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R Z6783 u28 28) u68 68),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z436,Z4213,Z7364,Z436⟩,⟨(R u71 Z1172 71),Z5195,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2052 u8 8) u38 38),Z5630,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u108 Z3114 108),(R Z6866 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z663,(R Z4396 u93 93),(R Z7578 u28 28),Z663⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R Z2342 u125 125),(R Z5800 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z6965,Z3390,Z3390⟩⟩,⟨⟨Z799,(R Z4602 u107 107),(R Z7745 u28 28),Z799⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5398,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6542 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7080,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7123,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4650,Z7777,(R u65 Z854 65)⟩,⟨Z1657,Z5433,Z1657,Z1657⟩,⟨(R Z2608 u118 118),(R Z6726 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,Z7260,(R u7 Z308 7)⟩,⟨(R u117 Z1056 117),(R Z4972 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1893 u38 38),(R (R Z5551 u93 93) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6810 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4278 u107 107),(R Z7422 u119 119),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5221,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z5674 u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3261 u119 119) u125 125),Z6892,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z703,Z4447,Z7610,Z703⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5326,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2406,Z5845,Z2406,Z2406⟩,⟨Z3456,(R Z6998 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7153,(R u1 Z37 1)⟩,⟨Z899,Z4691,Z7821,Z899⟩,⟨(R u65 Z1701 65),Z5466,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z6745 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4082,Z7293,(R u71 Z328 71)⟩,⟨Z1105,(R Z4997 u100 100),Z1105,Z1105⟩,⟨(R u102 Z1961 102),(R Z5576 u93 93),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6833 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4309,Z7462,(R u76 Z525 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5241,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2202,(R Z5701 u100 100),Z2202,Z2202⟩,⟨Z3321,Z6914,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z4494 u100 100),(R Z7647 u28 28),(R u71 Z740 71)⟩,⟨Z1553,Z5346,Z1553,Z1553⟩,⟨(R Z2448 u107 107),(R Z6002 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3517,(R Z7030 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7183,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z4930,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1762 u100 100),Z5489,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2694,(R (R Z6763 u68 68) u119 119),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z396 1),Z4114,Z7337,(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6851 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,(R Z4369 u93 93),Z7515,Z629⟩,⟨(R Z1365 u28 28),Z5272,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,Z5777,Z2306,Z2306⟩,⟨Z3359,Z6937,Z3359,Z3359⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4567,Z7710,(R (R Z783 u8 8) u12 12)⟩,⟨Z1588,(R Z5382 u107 107),Z1588,Z1588⟩,⟨Z2489,Z6266,Z2489,Z2489⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3841,Z7219,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1003 84),Z4951,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5519 u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2842,(R Z6787 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z457,Z4226,Z7378,Z457⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5200,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u102 Z2058 102),Z5636,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3200 126),(R Z6871 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4402 u93 93),(R Z7588 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1392,Z5296,Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R Z5809 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,(R Z6970 u119 119),Z3417,Z3417⟩⟩,⟨⟨Z804,(R Z4618 u107 107),(R Z7749 u28 28),Z804⟩,⟨Z1633,Z5406,Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,Z7088,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7099,(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z4626,(R Z7757 u28 28),(R u1 Z819 1)⟩,⟨Z1640,(R Z5418 u93 93),Z1640,Z1640⟩,⟨(R u54 Z2567 54),(R Z6713 u68 68),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,Z7230,(R Z268 u8 8)⟩,⟨(R u84 Z1014 84),Z4958,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,(R (R Z5525 u93 93) u100 100),Z1824,Z1824⟩,⟨(R u120 Z2921 120),(R Z6795 u68 68),(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R Z462 u12 12),Z4247,Z7402,(R Z462 u12 12)⟩,⟨(R u120 Z1217 120),Z5207,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5645,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6881 u68 68),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z684,(R Z4421 u100 100),(R Z7594 u28 28),Z684⟩,⟨(R u84 Z1425 84),Z5305,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z6979,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R Z7132 u28 28),(R u65 Z26 65)⟩,⟨Z873,Z4666,Z7789,Z873⟩,⟨(R u1 Z1669 1),Z5438,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2620,(R Z6732 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3947,Z7269,(R u7 Z316 7)⟩,⟨Z1079,(R Z4982 u107 107),Z1079,Z1079⟩,⟨(R u102 Z1902 102),(R (R Z5558 u93 93) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2949 121),(R Z6816 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,Z4286,Z7439,Z486⟩,⟨(R u57 Z1254 57),(R Z5227 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,(R Z5681 u100 100),Z2145,Z2145⟩,⟨(R u126 Z3294 126),Z6898,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4473 u100 100),Z7616,(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5332 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z5862,Z2413,Z2413⟩,⟨Z3472,Z7006,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7160,(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4706,Z7846,(R u84 Z905 84)⟩,⟨Z1715,(R Z5474 u107 107),Z1715,Z1715⟩,⟨Z2663,(R Z6750 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z333 71),Z4090,Z7299,(R u71 Z333 71)⟩,⟨Z1116,(R Z5021 u107 107),Z1116,Z1116⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5589 u100 100) u107 107),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z3020 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4330,Z7469,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1337,(R (R Z5249 u100 100) u107 107),Z1337,Z1337⟩,⟨Z2209,(R Z5756 u107 107),Z2209,Z2209⟩,⟨Z3326,(R Z6922 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4509 u100 100),Z7671,(R u71 Z749 71)⟩,⟨Z1559,(R Z5355 u100 100),Z1559,Z1559⟩,⟨(R Z2453 u107 107),Z6030,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3525,Z7039,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,Z7193,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z4937,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,Z5498,Z1771,Z1771⟩,⟨(R u120 Z2703 120),(R Z6773 u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4199 u93 93),Z7345,(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z5045,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5619 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z6857 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z649 u93 93),(R Z4381 u93 93),(R Z7529 u28 28),(R Z649 u93 93)⟩,⟨Z1375,(R Z5279 u107 107),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5789 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z6944,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z790 76),(R Z4590 u107 107),(R Z7733 u28 28),(R u76 Z790 76)⟩,⟨(R Z1601 u93 93),(R Z5389 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2504,Z6418,Z2504,Z2504⟩,⟨Z3579,Z7071,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3654,Z7105,(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4642,(R (R Z7762 u28 28) u119 119),(R u1 Z827 1)⟩,⟨Z1646,(R Z5423 u93 93),Z1646,Z1646⟩,⟨(R u54 Z2579 54),(R Z6718 u68 68),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u102 Z288 102),Z3866,Z7243,(R u102 Z288 102)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4964,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1831,(R (R Z5531 u93 93) u100 100),Z1831,Z1831⟩,⟨(R u120 (R (R Z2925 u118 118) u119 119) 120),(R Z6799 u68 68),(R u120 (R (R Z2925 u118 118) u119 119) 120),(R u120 (R (R Z2925 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u76 Z470 76),Z4255,Z7409,(R u76 Z470 76)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2089 57),(R Z5664 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6885,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z693,Z4432,Z7598,Z693⟩,⟨(R u76 Z1430 76),Z5314,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z5827,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z6985,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7145,(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4674,Z7797,(R Z887 u20 20)⟩,⟨(R u1 Z1678 1),(R (R Z5445 u100 100) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2634,(R Z6737 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),Z4059,Z7275,(R u71 Z320 71)⟩,⟨(R u54 Z1086 54),Z4989,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u117 Z1914 117),(R Z5565 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2956 121),(R Z6822 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4291,(R Z7448 u28 28),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5233 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5687 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6903,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4479 u100 100) u107 107),(R Z7622 u119 119),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R Z5338 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,(R Z5962 u68 68),Z2429,Z2429⟩,⟨Z3491,Z7016,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7165,(R u65 Z67 65)⟩,⟨Z910,Z4922,Z910,Z910⟩,⟨(R Z1735 u38 38),(R Z5480 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,(R (R Z6754 u28 28) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),Z4095,Z7320,(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),(R Z5027 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,(R Z5593 u100 100),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R (R Z6843 u28 28) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4347,Z7481,(R u76 (R Z593 u68 68) 76)⟩,⟨Z1341,(R Z5253 u100 100),Z1341,Z1341⟩,⟨(R Z2214 u44 44),Z5762,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩,⟨⟨Z761,Z4558,(R Z7690 u28 28),Z761⟩,⟨Z1566,(R Z5362 u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6082,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z7045,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3824,Z7199,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z952 84),Z4942,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,(R (R Z5509 u93 93) u100 100),Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R Z6779 u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4204,(R Z7356 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5056,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5625,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6862 u68 68) u119 119),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4393 u93 93),Z7559,Z653⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨Z2332,(R Z5795 u107 107),Z2332,Z2332⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z796 76),(R Z4595 u107 107),(R Z7739 u28 28),(R u76 Z796 76)⟩,⟨(R Z1605 u93 93),Z5395,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2535 121),Z6502,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7076,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,Z7120,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4647,Z7771,(R u65 Z845 65)⟩,⟨Z1654,(R Z5429 u93 93),Z1654,Z1654⟩,⟨Z2596,(R Z6723 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u102 Z292 102),Z3881,(R Z7254 u28 28),(R u102 Z292 102)⟩,⟨(R Z1046 u53 53),(R Z4969 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1842 u44 44),(R Z5546 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 (R Z2930 u118 118) 120),(R Z6807 u68 68),(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4267 u100 100),Z7416,(R u76 Z477 76)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z5671 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3258 u119 119) u125 125),Z6889,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z700,Z4442,Z7606,Z700⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5320,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2403,Z5838,Z2403,Z2403⟩,⟨Z3451,(R Z6994 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7150,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4686,Z7810,(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),(R Z5452 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,(R Z6741 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z325 71),(R Z4073 u100 100),Z7285,(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),(R Z4994 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1955 102),(R Z5571 u93 93),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2963 121),(R Z6830 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4306,Z7458,Z519⟩,⟨Z1296,(R Z5238 u107 107),Z1296,Z1296⟩,⟨(R u108 Z2177 108),(R Z5696 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,Z6910,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),(R Z4490 u100 100),Z7630,(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R Z5343 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2437,(R Z5986 u68 68),Z2437,Z2437⟩,⟨Z3503,Z7025,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7179,(R u65 Z71 65)⟩,⟨Z932,Z4927,Z932,Z932⟩,⟨(R u102 Z1755 102),Z5486,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6759 u68 68),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z387,Z4100,Z7327,Z387⟩,⟨(R u7 Z1132 7),Z5031,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5609,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6848 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4362,Z7505,Z620⟩,⟨(R Z1362 u28 28),Z5269,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5769,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4563,Z7706,(R (R Z779 u8 8) u12 12)⟩,⟨Z1584,Z5376,Z1584,Z1584⟩,⟨(R u108 Z2485 108),Z6146,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3564,Z7051,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7210,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z4946,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5514 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6784 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4215,Z7367,Z440⟩,⟨Z1182,(R Z5196 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z5631,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨(R u108 Z3116 108),(R Z6867 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4397 u93 93),Z7580,(R (R Z675 u30 30) u46 46)⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨(R Z2344 u125 125),(R Z5802 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,Z6966,Z3412,Z3412⟩⟩,⟨⟨Z800,(R Z4603 u107 107),(R Z7746 u28 28),Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5401,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6550 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3615,(R Z7081 u119 119),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7127 u119 119),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4651,Z7779,(R u65 Z856 65)⟩,⟨Z1658,(R Z5434 u107 107),Z1658,Z1658⟩,⟨(R Z2611 u118 118),(R Z6728 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,Z7262,(R u7 Z309 7)⟩,⟨(R u117 Z1062 117),(R Z4973 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5552 u93 93) u107 107),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2945 57),(R Z6811 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4279 u107 107),Z7427,(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R Z5222 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R (R Z5675 u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6893,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z704,Z4450,(R Z7611 u119 119),Z704⟩,⟨(R u84 Z1438 84),(R Z5327 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,Z5846,Z2407,Z2407⟩,⟨Z3458,(R Z6999 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7155,(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4692,Z7824,(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z6746 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4083,Z7294,(R u71 Z329 71)⟩,⟨Z1107,(R Z5000 u100 100),Z1107,Z1107⟩,⟨(R u102 Z1963 102),(R Z5579 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6834 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4311,Z7463,(R Z545 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5242,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z5707 u100 100),Z2204,Z2204⟩,⟨Z3322,Z6915,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),(R Z4495 u100 100),(R Z7649 u28 28),(R u71 Z742 71)⟩,⟨Z1554,Z5347,Z1554,Z1554⟩,⟨(R Z2449 u107 107),(R Z6006 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,Z7034,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,Z7185,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z4931,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u84 Z2696 84),(R Z6764 u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4115,Z7338,(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5037,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),(R Z6853 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z632,(R Z4371 u93 93),Z7517,Z632⟩,⟨(R Z1366 u28 28),Z5275,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,Z5778,Z2310,Z2310⟩,⟨Z3372,Z6938,Z3372,Z3372⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4570,(R Z7711 u119 119),(R (R Z784 u8 8) u12 12)⟩,⟨Z1589,(R Z5383 u107 107),Z1589,Z1589⟩,⟨(R u108 Z2491 108),Z6318,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7220,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R Z4952 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1817 u107 107),(R Z5520 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,(R Z6788 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z458,Z4227,Z7380,Z458⟩,⟨(R (R Z1206 u8 8) u56 56),Z5201,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5637,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u126 Z3202 126),(R Z6872 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z679,(R Z4403 u93 93),(R Z7589 u28 28),Z679⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z5810 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z808,(R Z4619 u107 107),(R Z7751 u28 28),Z808⟩,⟨Z1634,Z5407,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,Z7090,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7100,(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z4627,(R (R Z7758 u28 28) u119 119),(R u1 Z821 1)⟩,⟨Z1641,(R (R Z5419 u93 93) u100 100),Z1641,Z1641⟩,⟨(R u54 Z2572 54),(R Z6714 u68 68),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3862,(R Z7238 u28 28),(R (R Z269 u8 8) u38 38)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4959,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1825,(R (R Z5526 u93 93) u100 100),Z1825,Z1825⟩,⟨(R u120 Z2922 120),(R (R Z6796 u28 28) u68 68),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R Z464 u12 12),Z4248,Z7403,(R Z464 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5208 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2076 120),Z5646,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3211,(R (R Z6882 u68 68) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z686,(R Z4422 u100 100),(R Z7595 u28 28),Z686⟩,⟨(R u76 Z1426 76),Z5306,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5822,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3430,(R Z6981 u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7135 u28 28),(R u65 Z27 65)⟩,⟨Z881,Z4667,Z7794,Z881⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6733 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3955,Z7270,(R (R u7 Z317 7) u8 8)⟩,⟨(R u54 Z1080 54),Z4983,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5559 u93 93),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2951 121),(R (R Z6817 u68 68) u119 119),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z491,Z4287,Z7442,Z491⟩,⟨(R u121 Z1265 121),(R Z5228 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5682 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6899,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4474 u100 100),(R Z7617 u119 119),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5333 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨Z3473,Z7007,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7161,(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z4707,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,(R Z5475 u107 107),Z1726,Z1726⟩,⟨(R Z2664 u119 119),(R Z6751 u68 68),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4091,Z7300,(R u71 Z362 71)⟩,⟨Z1119,(R Z5022 u107 107),Z1119,Z1119⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5590 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4334 u107 107),Z7471,(R u108 (R u76 Z585 76) 108)⟩,⟨Z1338,(R Z5250 u100 100),Z1338,Z1338⟩,⟨(R Z2210 u44 44),(R Z5759 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,Z6923,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z751 71),(R Z4510 u100 100),(R Z7672 u119 119),(R u71 Z751 71)⟩,⟨Z1560,(R Z5356 u100 100),Z1560,Z1560⟩,⟨Z2454,(R Z6062 u28 28),Z2454,Z2454⟩,⟨Z3528,Z7040,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,Z7194,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R Z4938 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6774 u68 68),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4200 u93 93),Z7346,(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5046,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5620 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6858 u68 68),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4383 u93 93),Z7534,(R Z650 u93 93)⟩,⟨Z1376,(R Z5280 u107 107),Z1376,Z1376⟩,⟨(R Z2321 u61 61),(R Z5790 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,Z6946,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z791 76),(R Z4591 u107 107),(R Z7734 u28 28),(R u76 Z791 76)⟩,⟨(R Z1602 u93 93),Z5390,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,⟨Z3589,Z7073,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7106 u119 119),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),Z4643,(R Z7766 u28 28),(R u1 Z828 1)⟩,⟨Z1650,(R Z5424 u93 93),Z1650,Z1650⟩,⟨(R Z2584 u58 58),(R Z6719 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u102 Z289 102),Z3868,(R Z7249 u28 28),(R u102 Z289 102)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z4965,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1834,(R Z5543 u93 93),Z1834,Z1834⟩,⟨(R u120 (R (R Z2926 u118 118) u119 119) 120),(R Z6800 u68 68),(R u120 (R (R Z2926 u118 118) u119 119) 120),(R u120 (R (R Z2926 u118 118) u119 119) 120)⟩⟩,⟨⟨Z472,(R Z4259 u93 93),Z7412,Z472⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5213 u107 107),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2095 57),(R Z5665 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6886,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z695,(R Z4435 u107 107),Z7602,Z695⟩,⟨(R u84 Z1431 84),(R Z5315 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5830,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3446,Z6987,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7146,(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z4675,Z7800,(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5446 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,(R (R Z6738 u28 28) u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z321 71),Z4063,Z7276,(R u71 Z321 71)⟩,⟨Z1088,Z4990,Z1088,Z1088⟩,⟨(R u102 Z1951 102),(R Z5566 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2957 121),(R Z6823 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4292,(R Z7450 u28 28),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5234 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5688 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6904,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4483 u100 100),Z7624,(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R Z5339 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R Z5966 u68 68),Z2430,Z2430⟩,⟨Z3498,Z7019,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R Z7166 u119 119),(R u65 Z68 65)⟩,⟨Z915,(R Z4923 u93 93),Z915,Z915⟩,⟨(R u102 Z1743 102),Z5481,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2669,(R Z6756 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z369 71),Z4097,(R Z7322 u28 28),(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),(R Z5028 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),(R Z5596 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z599,Z4348,(R Z7491 u28 28),Z599⟩,⟨Z1355,(R Z5256 u100 100),Z1355,Z1355⟩,⟨(R u108 Z2280 108),Z5766,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3341,Z6930,Z3341,Z3341⟩⟩,⟨⟨Z762,Z4559,(R Z7692 u28 28),Z762⟩,⟨Z1568,(R Z5373 u107 107),Z1568,Z1568⟩,⟨(R (R Z2479 u44 44) u64 64),Z6094,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3547,Z7046,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3825,Z7200,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z958,(R Z4943 u107 107),Z958,Z958⟩,⟨Z1790,(R Z5511 u93 93),Z1790,Z1790⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z6780 u68 68),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4205 u100 100),(R Z7357 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),Z5193,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5626,Z2030,Z2030⟩,⟨(R u108 Z3105 108),(R Z6863 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z654,(R Z4394 u93 93),(R Z7568 u28 28),Z654⟩,⟨Z1385,Z5286,Z1385,Z1385⟩,⟨Z2334,(R Z5796 u107 107),Z2334,Z2334⟩,⟨Z3386,Z6963,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z797 76),(R Z4600 u107 107),(R Z7741 u28 28),(R u76 Z797 76)⟩,⟨Z1606,Z5396,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6534 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7077,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7121,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4648,Z7773,(R u65 Z847 65)⟩,⟨Z1655,(R Z5430 u93 93),Z1655,Z1655⟩,⟨Z2602,(R Z6724 u68 68),Z2602,Z2602⟩⟩,⟨⟨(R u102 Z293 102),Z3882,(R Z7255 u28 28),(R u102 Z293 102)⟩,⟨(R Z1049 u53 53),(R (R Z4970 u93 93) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1843 u44 44),(R Z5549 u93 93),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z2939 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4274,Z7418,(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R (R Z5672 u100 100) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3259 u119 119) u125 125),Z6890,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z701,Z4443,Z7607,Z701⟩,⟨(R u84 Z1435 84),Z5321,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3452,(R Z6995 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7151 u119 119),Z35⟩,⟨Z895,Z4687,Z7815,Z895⟩,⟨(R u65 Z1698 65),(R Z5453 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6742 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z326 71),(R Z4074 u100 100),Z7290,(R u71 Z326 71)⟩,⟨Z1103,(R Z4995 u100 100),Z1103,Z1103⟩,⟨(R u102 Z1957 102),(R Z5572 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6831 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),Z4307,Z7459,(R u76 Z520 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z5697 u100 100),Z2187,Z2187⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),(R Z4491 u100 100),(R Z7633 u28 28),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5344,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2441,(R (R Z5990 u28 28) u68 68),Z2441,Z2441⟩,⟨Z3505,(R Z7026 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3776,Z7180,(R Z87 u68 68)⟩,⟨Z935,(R Z4928 u107 107),Z935,Z935⟩,⟨(R u102 Z1756 102),Z5487,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6761 u68 68),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4102,(R Z7333 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),(R Z6849 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z621,Z4363,(R Z7512 u28 28),Z621⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5772,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3355,Z6935,Z3355,Z3355⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4564,Z7707,(R (R Z780 u8 8) u12 12)⟩,⟨Z1585,Z5380,Z1585,Z1585⟩,⟨(R u108 Z2486 108),Z6202,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,(R Z7052 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z7212,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1000 84),Z4947,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1814 u100 100),(R Z5515 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6785 u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z446,Z4221,Z7370,Z446⟩,⟨Z1184,Z5198,Z1184,Z1184⟩,⟨(R (R (R Z2054 u8 8) u38 38) u56 56),Z5632,(R (R (R Z2054 u8 8) u38 38) u56 56),(R (R (R Z2054 u8 8) u38 38) u56 56)⟩,⟨(R u108 Z3117 108),(R (R Z6868 u68 68) u119 119),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4399 u93 93),Z7581,(R (R Z676 u30 30) u46 46)⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R Z2345 u125 125),(R Z5805 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z6968,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z802 76),(R Z4614 u107 107),(R (R Z7747 u28 28) u119 119),(R u76 Z802 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5402,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6566 u28 28) u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7082,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7129 u28 28),(R u65 Z22 65)⟩,⟨Z859,Z4652,Z7780,Z859⟩,⟨Z1659,Z5435,Z1659,Z1659⟩,⟨(R Z2612 u118 118),(R Z6729 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3915,Z7265,(R u7 Z310 7)⟩,⟨(R Z1070 u93 93),(R Z4977 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1897 u53 53),(R (R Z5553 u93 93) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2946 57),(R Z6812 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4282,Z7432,(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),(R (R Z5223 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z5678 u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z6894,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z705,Z4451,Z7612,Z705⟩,⟨(R u76 Z1439 76),(R (R Z5328 u93 93) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2408,Z5852,Z2408,Z2408⟩,⟨Z3469,(R (R Z7000 u28 28) u119 119),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7156,(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4702,Z7830,(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u119 119),(R (R Z6747 u68 68) u119 119),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4086 u107 107),Z7295,(R u71 Z330 71)⟩,⟨Z1108,(R Z5001 u100 100),Z1108,Z1108⟩,⟨(R u102 Z1965 102),(R Z5580 u93 93),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6836 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4315 u93 93),Z7466,(R u76 Z573 76)⟩,⟨Z1320,Z5245,Z1320,Z1320⟩,⟨Z2206,(R Z5753 u107 107),Z2206,Z2206⟩,⟨Z3323,(R Z6916 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z745 71),(R Z4506 u100 100),(R Z7650 u28 28),(R u71 Z745 71)⟩,⟨Z1555,Z5350,Z1555,Z1555⟩,⟨(R Z2450 u107 107),(R Z6010 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3521,(R Z7035 u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,Z7188,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z4932,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,Z5493,Z1767,Z1767⟩,⟨(R u120 Z2697 120),(R (R Z6769 u28 28) u68 68),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4116,Z7340,(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),Z5040,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),(R Z6854 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z638,(R (R Z4374 u93 93) u100 100),(R Z7524 u28 28),Z638⟩,⟨Z1369,Z5276,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z5781,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z785 76),Z4571,Z7712,(R u76 Z785 76)⟩,⟨Z1597,(R Z5384 u107 107),Z1597,Z1597⟩,⟨(R u108 Z2497 108),(R Z6362 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7222,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z4953,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R (R Z5522 u93 93) u100 100),Z1819,Z1819⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6790 u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z459,Z4228,Z7381,Z459⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),Z5202,(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u120 Z2064 120),Z5638,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3203 126),(R (R Z6873 u68 68) u119 119),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z680,(R Z4404 u93 93),(R Z7590 u28 28),Z680⟩,⟨Z1421,Z5298,Z1421,Z1421⟩,⟨(R u126 Z2380 126),(R Z5816 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z6973,Z3424,Z3424⟩⟩,⟨⟨Z811,Z4622,(R Z7752 u28 28),Z811⟩,⟨Z1635,Z5410,Z1635,Z1635⟩,⟨Z2560,Z6646,Z2560,Z2560⟩,⟨Z3633,Z7092,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38663 ok38663)
