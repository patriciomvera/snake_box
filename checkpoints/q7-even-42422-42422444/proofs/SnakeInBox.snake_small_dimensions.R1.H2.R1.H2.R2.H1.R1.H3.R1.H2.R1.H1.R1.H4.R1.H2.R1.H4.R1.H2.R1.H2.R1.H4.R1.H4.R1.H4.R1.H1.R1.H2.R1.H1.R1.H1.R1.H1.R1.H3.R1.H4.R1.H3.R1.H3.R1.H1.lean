import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s41620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7674755343157132083220) (lf 90117)) (node (lf 6644129827) (lf 8264898035527627112476) (lf 6644129827) (lf 6644129827)) (node (lf 4362575905) (lf 8855401031261475225664) (lf 4362575905) (lf 4362575905)) (node (lf 1585320401457315872) (lf 1103486373450989606) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 352267) (lf 1105931) (lf 7674638252865355120666) (lf 352267)) (node (lf 92919873962120) (lf 94569274638376) (lf 92919873962120) (lf 92919873962120)) (node (lf 729169) (lf 128657491050586) (lf 729169) (lf 729169)) (node (lf 9224444023324234498250) (lf 1130517868967493702) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14027202705) (lf 12080734260) (lf 7305766428382346068006) (lf 14027202705)) (node (lf 12819243183) (lf 8264979109117012951084) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1103503963624030216) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 14228217940) (lf 8781623061066245931070) (lf 85232590831888008332066826)) (node (lf 319511) (lf 8855401024664405458996) (lf 319511) (lf 319511)) (node (lf 9076798002144061472918) (lf 1103486372377247766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 7674566187574735667212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3473755) (lf 7305658333195195957270) (lf 1138823)) (node (lf 99517145063587) (lf 9150395794262824747036) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1130511270018580522) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 10469212171) (lf 7453223284083444187168) (lf 112710479126669)) (node (lf 102816082649251) (lf 8264979106917989695528) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 131956831289446) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211023) (lf 1130534362313244752) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 981886982677020730) (lf 7969930279830390702118) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 9150539918246993887276) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6107619411) (lf 1103478675124649996) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 7674737322161552801800) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944730714125) (lf 1117010363385823243) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399003) (lf 9150639001836842729524) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272279) (lf 765696606900404250) (lf 15101272279) (lf 15101272279)) (node (lf 3244321) (lf 7231979437793722482700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3539307) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 9150449837458353291292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 8634058127770183745620) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 1130517867491098672) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 981877087072370728) (lf 7674728328156437577760) (lf 253963)) (node (lf 11068316686594672508964) (lf 116559507521576) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724082885) (lf 138002266234954) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211025) (lf 5903624711100845686792) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295670933) (lf 963875879145439243) (lf 8781559999676346351658) (lf 14295670933)) (node (lf 106114751733905) (lf 8855473077860397006892) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308436063486509076) (lf 1130534357749841932) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 6124985642184786214924) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 15033491552) (lf 2214846487) (lf 2214846487)) (node (lf 1126002723126591642) (lf 9150503897146556252218) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120410684874907) (lf 1130500274231050272) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 8191264172823892541452) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3391869) (lf 7969714100451206758426) (lf 73735)) (node (lf 26940786647049) (lf 8634058096983858167836) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436399685) (lf 123159664394326) (lf 5436399685) (lf 5436399685)) (node (lf 925737) (lf 1103512763341062206) (lf 925737) (lf 925737))) (node (node (lf 5435957261) (lf 864785690750451719) (lf 7453340379872779288612) (lf 5435957261)) (node (lf 1062946280693907596) (lf 131952670539816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1130496974085505032) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 7010483398720960593928) (lf 811059) (lf 811059))) (node (node (lf 14563942549) (lf 1116998270033264704) (lf 7305793463174249873470) (lf 14563942549)) (node (lf 12550824099) (lf 8633941016587685855284) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1103492969312894996) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 8781325796003048243212) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 16644137080) (lf 10805813393) (lf 10805813393)) (node (lf 4228341807) (lf 126456320278586) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 1130500274499485732) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 7010483405318030360596) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 8191291198819703324692) (lf 548871)) (node (lf 15235063971) (lf 6862963500321660567580) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 8486484164185122619456) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025179345) (lf 1130512369261789222) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 774704900767711243) (lf 7969849208440028119066) (lf 1400971)) (node (lf 32438747504683) (lf 6862999535715749363752) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101460473105837752328) (lf 8855473103149164445786) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 9224444022773874507946) (lf 1130525565549002822) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812127763) (lf 1053941275965161483) (lf 8781505954281794551846) (lf 1812127763)) (node (lf 16040452267) (lf 7527136367765052981292) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 1103463281961631756) (lf 132506252353741) (lf 132506252353741)) (node (lf 991349) (lf 7969786148149640167432) (lf 991349) (lf 991349))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 7674755369545411149892) (lf 102814874558611)) (node (lf 532533) (lf 9150566944242804670516) (lf 532533) (lf 532533)) (node (lf 5973401685) (lf 1103490770423824406) (lf 5973401685) (lf 5973401685)) (node (lf 3195163) (lf 7453232280287582666764) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7010528442413815775254) (lf 1204363)) (node (lf 99517145063557) (lf 8043618171436002656284) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624729795) (lf 128656551526476) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1130514568553513002) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552835717) (lf 1053928084040663068) (lf 7453250305681208459296) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 9150422822457658785832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981896882577490058) (lf 136355548954736) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927727) (lf 1103512765085892696) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981046450943836164) (lf 12482723851) (lf 7305766430581369323562) (lf 10182981046450943836164)) (node (lf 97318524526761) (lf 119858310889516) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916739) (lf 1130507969470382092) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 7674755336560062316552) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 14630469639) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 32439015923739) (lf 7896071256936496496698) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 1130507970409906202) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 7969849200743446724620) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 8191246163922941165590) (lf 4630683653)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 116561924366468) (lf 9150593983432754987092) (lf 116561924366468) (lf 116561924366468)) (node (lf 1108016365720846502) (lf 1103503966308384816) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 11275427880) (lf 7453376406470775062560) (lf 647215)) (node (lf 97318390292645) (lf 8634040089182418419752) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107217) (lf 7010438362724686807048) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957683957892) (lf 1008911876090232843) (lf 7453340386469849055280) (lf 7822230220957683957892)) (node (lf 7084346957107568115856) (lf 9150666019036560490540) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1098997070630109332) (lf 1130491477332590612) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 1053965465221333003) (lf 4228112411) (lf 4228112411)) (node (lf 4094124077) (lf 8855392020763685584954) (lf 4094124077) (lf 4094124077)) (node (lf 1126020317460381850) (lf 909815093511405600) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3506557) (lf 7453232287984164061210) (lf 1122439)) (node (lf 2751766537) (lf 128653330300956) (lf 2751766537) (lf 2751766537)) (node (lf 5973352519) (lf 126458199326806) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 1103492972534120516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 11543863340) (lf 7674728330355460833316) (lf 3288604689)) (node (lf 3288719403) (lf 9150620980841263448104) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 7453223270889304653832) (lf 2056437) (lf 2056437))) (node (node (lf 972865490509791368) (lf 1008918476045942860) (lf 7453376422963449479230) (lf 972865490509791368)) (node (lf 4094074901) (lf 8486421107193269551156) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 1103503964429336596) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 7231817308207136849932) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 1117019160754192486) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341791) (lf 8634112156672061128762) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195735) (lf 1130512369127571492) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 7674566191972782178324) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 8191048005539336503318) (lf 548883)) (node (lf 12013887651) (lf 94568469331996) (lf 12013887651) (lf 12013887651)) (node (lf 12953452704) (lf 9150593972437638709312) (lf 12953452704) (lf 12953452704)) (node (lf 123709958062288) (lf 1130517866820010022) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 42334217805837) (lf 837755296490422283) (lf 7453376403172240179226) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8043591156435308150824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50032947060803) (lf 126458870415456) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 1130522267282505802) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 1116991672963498036) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 131956429430988) (lf 1103466580496564236) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007253) (lf 7674701293364533772296) (lf 2007253) (lf 2007253))) (node (node (lf 837755303000948874) (lf 1008923973335646294) (lf 8191327254005001420868) (lf 837755303000948874)) (node (lf 991297) (lf 9150593965840568942644) (lf 991297) (lf 991297)) (node (lf 8120901719) (lf 1130517865746268182) (lf 8120901719) (lf 8120901719)) (node (lf 3326235) (lf 7231889365801174908940) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3440993) (lf 7231979443291280621590) (lf 1597587)) (node (lf 774711505958748292) (lf 8855274910680699322396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235375299) (lf 9150666036628746534988) (lf 15235375299) (lf 15235375299)) (node (lf 6912794663) (lf 1130534359763107882) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046280383705464964) (lf 774711497837576203) (lf 7231979448788838760480) (lf 7527046280383705464964)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 1053962173196812426) (lf 9150666053121420951658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192058031) (lf 1130534363252768862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 1053944576446644282) (lf 8191210146121038413866) (lf 14295408787)) (node (lf 132503030849705) (lf 123156845821996) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 909804098395127820) (lf 14430134419) (lf 14430134419)) (node (lf 25502318652) (lf 7969930263337716285448) (lf 25502318652) (lf 25502318652))) (node (node (lf 86322065875085) (lf 1035947770391609434) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584825526706189451290) (lf 8486367067296275890234) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 1103492969715548186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7674728317161321299980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 7969930271034297679894) (lf 13221568645)) (node (lf 2751782949) (lf 8634031075386093895708) (lf 2751782949) (lf 2751782949)) (node (lf 56630151012419) (lf 136353669906516) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 1130512370872401982) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 1080956277062172679) (lf 8781559994178788212768) (lf 1433745)) (node (lf 130303739125925) (lf 8486484150990983086120) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990160) (lf 7969669054559328321544) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117657878806662) (lf 12886040640) (lf 8781532981377116962864) (lf 117657878806662)) (node (lf 8855301943827363070096) (lf 102266661453876) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1761367) (lf 1130496974890811412) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 15436177510) (lf 6375858207) (lf 6375858207)) (node (lf 4362575901) (lf 8265123232001670463546) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034767) (lf 1130517866417356832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260721) (lf 6125012668180596998164) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3408255) (lf 7231889373497756303386) (lf 1122313)) (node (lf 335881) (lf 8855473069064303984668) (lf 335881) (lf 335881)) (node (lf 5973270537) (lf 8855491115348650704982) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 1103500669115629636) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715085) (lf 837768490630152203) (lf 7969930278730879074340) (lf 10805715085)) (node (lf 3154468903) (lf 7896017206044386557996) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1130512367248523272) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 118757994430600) (lf 1053954470104891403) (lf 8781541996272953114686) (lf 118757994430600)) (node (lf 134152566751396) (lf 8265096207105371308084) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804653068487) (lf 1130491477466808342) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 7969687071156861091852) (lf 3260687) (lf 3260687))) (node (node (lf 15101075617) (lf 1117021358502264843) (lf 15101075617) (lf 15101075617)) (node (lf 105565935583406) (lf 9150666026733141884986) (lf 105565935583406) (lf 105565935583406)) (node (lf 15034212566) (lf 1130517866685792292) (lf 15034212566) (lf 15034212566)) (node (lf 3227975) (lf 7453232284685629177876) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 6125057705276382412822) (lf 1138821)) (node (lf 29140078370853) (lf 7084360458003596869660) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 1130534359494672422) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81000834017453136196747268) (lf 963856091493089308) (lf 7969903251635556663322) (lf 81000834017453136196747268)) (node (lf 102816082665643) (lf 9150395800859894513704) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 8855491120846208843872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1103500669920936016) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 918836583665713163) (lf 7674755353052736733222) (lf 14161207443)) (node (lf 62125695672337) (lf 112161729380396) (lf 62125695672337) (lf 62125695672337)) (node (lf 131956429430928) (lf 1130493675819008012) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 1035945571099918422) (lf 7969930297422576746566) (lf 981886983751221386)) (node (lf 8120606761) (lf 136351522422836) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 1130534358420930582) (lf 8120967257) (lf 8120967257)) (node (lf 3490077) (lf 8191120057635816423436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3391851) (lf 8191210135125922136086) (lf 872488965)) (node (lf 6912532515) (lf 8043645193033766928412) (lf 6912532515) (lf 6912532515)) (node (lf 5704884293) (lf 8855401042256591503444) (lf 5704884293) (lf 5704884293)) (node (lf 131407143526599) (lf 1103490772168654896) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 837761898996252712) (lf 7969849211738563002400) (lf 253969)) (node (lf 24741897609229) (lf 9150449844055423057960) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 138000118751274) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436268718) (lf 6124949611188743929864) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12147990677) (lf 1116994970222805003) (lf 8781541985277836836906) (lf 12147990677)) (node (lf 132503030833321) (lf 128654404042796) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933972254741) (lf 1103500665357533196) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449862207) (lf 5534689831825006821388) (lf 7449862207) (lf 7449862207))) (node (node (lf 87971467575436) (lf 1053962168901124186) (lf 87971467575436) (lf 87971467575436)) (node (lf 102816351084699) (lf 8043699252721969889338) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 1130534358689366042) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 8191246158425383026700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 2751782921) (lf 8855401011470265925660) (lf 2751782921) (lf 2751782921)) (node (lf 117661100425350) (lf 9150666041026793046100) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121016361) (lf 1130517868430622782) (lf 8121016361) (lf 8121016361))) (node (node (lf 1187857) (lf 1116985075893731368) (lf 7453250307880231714852) (lf 1187857)) (node (lf 130304007577741) (lf 8634085125178692206632) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1103472077786349576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506990543024) (lf 7010456377123196321800) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10805764233) (lf 1053947873035026443) (lf 8191264192615101841456) (lf 10805764233)) (node (lf 483379) (lf 7896071253637961613364) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 1103486372243030036) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 6272568601973985820684) (lf 3211529) (lf 3211529))) (node (node (lf 10625612834976808796176) (lf 16107044875) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1130534359092019232) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 7305604288900155785236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756683911430455428) (lf 3539327) (lf 7969759136447480545306) (lf 756683911430455428)) (node (lf 97318121808009) (lf 7084324435803647606824) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436383241) (lf 8634085152666482901082) (lf 5436383241) (lf 5436383241)) (node (lf 131407411962059) (lf 1103512763743715396) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 981883680853491723) (lf 8781415882289246978086) (lf 11879456905)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 7583965263) (lf 1103496267042521096) (lf 7583965263) (lf 7583965263)) (node (lf 2056419) (lf 7674593206973476683784) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 981901276328181844) (lf 8781560010671462629438) (lf 50031738724379)) (node (lf 417831) (lf 8855392017465150701620) (lf 417831) (lf 417831)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 7010483400919983849484) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 1117024658312331376) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260913) (lf 116561118134336) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690018337) (lf 1130534359360454692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 7969849205141493235732) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7969903248337021779988) (lf 155653)) (node (lf 11208532131) (lf 92369446043676) (lf 11208532131) (lf 11208532131)) (node (lf 35738221944865) (lf 9150548936441364922432) (lf 35738221944865) (lf 35738221944865)) (node (lf 1585320401457250336) (lf 1130507971215212582) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 128651921014795) (lf 7305766421785276301338) (lf 614411)) (node (lf 96768366002312) (lf 8486276985408123666472) (lf 96768366002312) (lf 96768366002312)) (node (lf 5973352457) (lf 131956025983066) (lf 5973352457) (lf 5973352457)) (node (lf 9224444023324234498218) (lf 1103500669249847366) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1204243) (lf 1035926879402246196) (lf 7453340380972290916390) (lf 1204243)) (node (lf 16040468655) (lf 102266124582956) (lf 16040468655) (lf 16040468655)) (node (lf 7584096337) (lf 1130525561388253192) (lf 7584096337) (lf 7584096337)) (node (lf 1728691) (lf 7453250292487068925960) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1035944471588290644) (lf 8781650082664010203198) (lf 85232590957989897477251082)) (node (lf 4228276263) (lf 9150548929844295155764) (lf 4228276263) (lf 4228276263)) (node (lf 9076798001593970114710) (lf 1130507970141470742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3490139) (lf 7453232285785140805654) (lf 1204359)) (node (lf 99517413499043) (lf 7084387479601361141788) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130512369530224682) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 10470121500) (lf 7010510433512864399392) (lf 112711552868493)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 136354877866086) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 1103503968992739416) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 1008908577555300359) (lf 8781623047872106397734) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 1130500272888872972) (lf 6107586627) (lf 6107586627)) (node (lf 16712122612) (lf 7969885227341442498568) (lf 16712122612) (lf 16712122612))) (node (node (lf 18143888187405) (lf 1117010364661170262) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064422427) (lf 9150666023434607001652) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 1130496975293464602) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 7305766414088694906892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 7969876227838769135638) (lf 2483134469)) (node (lf 1035920284480454790) (lf 8633995046589074866204) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112163408068740) (lf 9150566961834990714964) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143297191) (lf 1103500667773452336) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 1008898681950502923) (lf 7969876233336327274528) (lf 385035)) (node (lf 11068316686594672508940) (lf 9150539916047970631720) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 130306155323595) (lf 138003608412254) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584210993) (lf 6124985639985762959368) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 963875882702389312) (lf 7969930282029413957674) (lf 99516339626117)) (node (lf 132504104607913) (lf 9150620983040286703660) (lf 132504104607913) (lf 132504104607913)) (node (lf 117112149942421) (lf 1130485979774369812) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 6272559594774731063308) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 15033171979) (lf 4228128799) (lf 4228128799)) (node (lf 9224227823600260169882) (lf 8265096210403906191418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331868874) (lf 1130507970812559392) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309867) (lf 8781559983183671934988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3416479) (lf 7453223280784909303834) (lf 188423)) (node (lf 3288670245) (lf 9150566931048665137180) (lf 3288670245) (lf 3288670245)) (node (lf 5973270597) (lf 8634085150467459645526) (lf 5973270597) (lf 5973270597)) (node (lf 991273) (lf 1130534361105285182) (lf 991273) (lf 991273))) (node (node (lf 2214731785) (lf 864785690750451723) (lf 7674701308757696561188) (lf 2214731785)) (node (lf 1062944631225090188) (lf 136350717116456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 1103478674856214536) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 14563844233) (lf 981896874993221643) (lf 7453367415764194721854) (lf 14563844233)) (node (lf 12550824083) (lf 8855301945472603127860) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1130514567077117972) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 6125012663782550487052) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 1053968765702455398) (lf 12953329821) (lf 12953329821)) (node (lf 4228341791) (lf 128655343566906) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 1103486373316771876) (lf 6376054863) (lf 6376054863)) (node (lf 3440955) (lf 7231844334202947633172) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 5903651740395191353366) (lf 286731)) (node (lf 11476983971) (lf 7084324429206577840156) (lf 11476983971) (lf 11476983971)) (node (lf 12953567408) (lf 8634058116775067467840) (lf 12953567408) (lf 12953567408)) (node (lf 123710025179297) (lf 909818392046288934) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 810733703893778460) (lf 8191210137324945391642) (lf 1663115)) (node (lf 58827831877675) (lf 7084360464600666636328) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 9150621008329054142554) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 1130534361642156102) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422773267) (lf 1080962875676033076) (lf 7305793449980110340134) (lf 3422773267)) (node (lf 12819226791) (lf 7822284272944942678060) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 1130484879725854732) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 7231979435594699227144) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 1117009265149542484) (lf 7969903274725300846660) (lf 120407060603027)) (node (lf 434217) (lf 123157382692916) (lf 434217) (lf 434217)) (node (lf 66526426882133) (lf 1130512368188047382) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7674593209172499939340) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3342687) (lf 7453250300183650320406) (lf 1335435)) (node (lf 99517413499013) (lf 8264979100320919928860) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 131955086458956) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130517867088445482) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 1116978478555529244) (lf 7010555469509138186272) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 7896071247040891846696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053954476615417994) (lf 8855491124144743727206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110620845065368920025317422) (lf 1130534362850115672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981059645083369476) (lf 12483387450) (lf 7453340383171314171946) (lf 10182981059645083369476)) (node (lf 106114751783085) (lf 8486484153190006341676) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1103489670241091596) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 7969903241739952013320) (lf 2056411) (lf 2056411))) (node (node (lf 10478020867438799912972) (lf 14630469643) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11584834534455804051498) (lf 8043645209526441345082) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117015867454570708) (lf 1130511268944838682) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227941) (lf 8191210129628363997196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 7674755344256643710998) (lf 9463472261)) (node (lf 26940786663461) (lf 8265096193911231774748) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1130525564072607792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 1035920282600914984) (lf 7674755349754201849888) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8855401018067335692328) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1103463281693196296) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107185) (lf 7305586267904576503816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 1008911878976176192) (lf 7969849220534656024624) (lf 1237015)) (node (lf 8855234388183685070992) (lf 7084387492795500675124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 7305577262904345001996) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1080987063388209163) (lf 6375596059) (lf 6375596059)) (node (lf 4094124061) (lf 9150539925943575281722) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1103492970118201376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 6272568606372032331796) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3539325) (lf 7969741122048971030554) (lf 1237127)) (node (lf 3288670217) (lf 131951865233436) (lf 3288670217) (lf 3288670217)) (node (lf 663623) (lf 128657222615126) (lf 663623) (lf 663623)) (node (lf 58830516477995) (lf 1130514570298343492) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436088337) (lf 1035922481624170540) (lf 7453376408669798318116) (lf 5436088337)) (node (lf 3288719399) (lf 8855491090059883266088) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 7969732104954111623176) (lf 2007267) (lf 2007267))) (node (node (lf 118757994446996) (lf 13690830859) (lf 7674737351848366751806) (lf 118757994446996)) (node (lf 3557072917) (lf 8855355988668131672116) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 1103512760522489876) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454621) (lf 1080992560946429959) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405487) (lf 8855473085556978401338) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269373654) (lf 909817292534661156) (lf 123160269373654) (lf 123160269373654)) (node (lf 3350935) (lf 8191075026037589147668) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 6272613643467817746454) (lf 548899)) (node (lf 15235113123) (lf 8486276978811053899804) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 1103500667102363686) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 80999653353768227677749252) (lf 864776899422322716) (lf 7969885237237047148570) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8264952085320225423400) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 128657893703776) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 999910175803162698) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 864793387331960839) (lf 7453376409769309945894) (lf 14161191059)) (node (lf 35737416605737) (lf 105564659515436) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159329734800) (lf 1130488178260787212) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007221) (lf 7969849198544423469064) (lf 2007221) (lf 2007221))) (node (node (lf 981870491076804746) (lf 1008923970718318603) (lf 7674755370644922777670) (lf 981870491076804746)) (node (lf 991273) (lf 126455917625396) (lf 991273) (lf 991273)) (node (lf 6510288981) (lf 1103500666028621846) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 7305676342096147333132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7305766419586253045782) (lf 1597603)) (node (lf 810740302977712260) (lf 9150422815860589019164) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 8043744303011894837332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1130507971886301232) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7527046286980976582794) (lf 774711504212951080) (lf 7305766425083811184672) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8486367057400671240232) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 137998105485324) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 5460866824533992112136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626131) (lf 1053944574500093963) (lf 8781505956480817807402) (lf 99516339626131)) (node (lf 132504104607919) (lf 8486511174787770613804) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 1130514566540247052) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 8191291192222633558024) (lf 2056429) (lf 2056429))) (node (node (lf 88521223348365) (lf 1053962166686400519) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834533905444192282) (lf 8633941019886220738618) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 7969876222341210996748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 8781623039076013375510) (lf 10000375941)) (node (lf 3288670247) (lf 8855392004271011168284) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 9150621005030519259220) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098343) (lf 909831586185822270) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433739) (lf 1080956277062172683) (lf 8781623044573571514400) (lf 1433739)) (node (lf 130303739125901) (lf 8634058103580927934504) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 1130488177992351752) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507124990128) (lf 5903651732698609958920) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805764245) (lf 1035933476472012864) (lf 7453376415266868084784) (lf 10805764245)) (node (lf 1466419) (lf 8633913994989921583156) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 1103478675661520916) (lf 48934106587159) (lf 48934106587159)) (node (lf 3416479) (lf 8191020978444014092300) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 15704342539) (lf 1318945) (lf 1318945)) (node (lf 4094074925) (lf 8486484160886587736122) (lf 4094074925) (lf 4094074925)) (node (lf 6510338139) (lf 1103500666699710496) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 6272586620770541846548) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2751602697) (lf 3441023) (lf 7305676349792728727578) (lf 2751602697)) (node (lf 97318121824421) (lf 9150638988642703196188) (lf 97318121824421) (lf 97318121824421)) (node (lf 581641) (lf 9150639020528540401750) (lf 581641) (lf 581641)) (node (lf 1630361895557480490) (lf 1130522266879852612) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 864790093561856052) (lf 7010528451209908797478) (lf 11879456909)) (node (lf 4228243499) (lf 8043591158634331406380) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 909801899371872264) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 7231871349203642138632) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1080976068271767563) (lf 7674755366246876266558) (lf 1269787)) (node (lf 134152566751380) (lf 116560312827956) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976533143) (lf 1103472078725873686) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 8191048000041778364428) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454609) (lf 1117021359777448042) (lf 123708011454609) (lf 123708011454609)) (node (lf 12886466734) (lf 112163071557696) (lf 12886466734) (lf 12886466734)) (node (lf 14967062742) (lf 1103500666968145956) (lf 14967062742) (lf 14967062742)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 7010501420816051503126) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 7822230220953321111580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570650179) (lf 8634112159970596012096) (lf 5570650179) (lf 5570650179)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683))) (node (node (lf 86321394720901) (lf 981870490002604060) (lf 8781559990880253329434) (lf 86321394720901)) (node (lf 102815948431523) (lf 7084387486198430908456) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 9150639026026098540640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 1130522267685158992) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013756563) (lf 963872580610506763) (lf 7969903258232626429990) (lf 12013756563)) (node (lf 62126769446953) (lf 9150503889449974857772) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 1103473177566429196) (lf 5839167571) (lf 5839167571)) (node (lf 136356019618006) (lf 7674728314962298044424) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1286173) (lf 1035945568885194763) (lf 7969930299621600002122) (lf 1286173)) (node (lf 8120705065) (lf 8634112153373526245428) (lf 8120705065) (lf 8120705065)) (node (lf 136903762043093) (lf 1130491477735243802) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522845) (lf 8781415867995595816972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 8781505945485701529622) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 105563585773596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130512369932877872) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 864783491727163403) (lf 8191210140623480274976) (lf 385041)) (node (lf 33538124898317) (lf 8265060171711282511912) (lf 33538124898317) (lf 33538124898317)) (node (lf 1495239061920104460) (lf 138000521404464) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235950) (lf 7305541231908302716936) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295474325) (lf 1116994971498381370) (lf 7674755355251759988778) (lf 14295474325)) (node (lf 106114751766673) (lf 131952938975276) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486623812) (lf 1103503963892465676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 25636487262) (lf 5682263784414951669772) (lf 25636487262) (lf 25636487262))) (node (node (lf 86321998758028) (lf 1080983764853276683) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998078634) (lf 112162668904506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558295504352788506) (lf 1103472079396962336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162411) (lf 8781541968785162420236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 7231844337501482516506) (lf 13221666949)) (node (lf 335911) (lf 9150548916650155622428) (lf 335911) (lf 335911)) (node (lf 126457193447558) (lf 119861129461846) (lf 126457193447558) (lf 126457193447558)) (node (lf 843817) (lf 1130522266477199422) (lf 843817) (lf 843817))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 7453277329477995986980) (lf 1140957193)) (node (lf 130303739076749) (lf 9150593959243499175976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1130493675550572552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958563) (lf 7305604282303086018568) (lf 958563) (lf 958563))) (node (node (lf 14563942551) (lf 1080969471201902599) (lf 8781560002974881234992) (lf 14563942551)) (node (lf 12550840499) (lf 8043645206227906461748) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130507970007253012) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 7010438364923710062604) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 16107266160) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592315) (lf 123157785346106) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938767) (lf 1103473179177041956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227961) (lf 7453178241490100633620) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138699) (lf 85770966892555) (lf 8191120065332397817882) (lf 1138699)) (node (lf 792726454291169416) (lf 7895981175048344272936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 729157) (lf 8855446081551400173658) (lf 729157) (lf 729157)) (node (lf 131407411962027) (lf 1130534361507938372) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1008905281637974068) (lf 7453277330577507614758) (lf 14026940553)) (node (lf 7449600047) (lf 7084387488397454164012) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 1130517864806744072) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 7969741112153366380552) (lf 2056403) (lf 2056403))) (node (node (lf 32437673615379) (lf 1008922873824018516) (lf 7969930293024530235454) (lf 32437673615379)) (node (lf 417815) (lf 9150539922645040398388) (lf 417815) (lf 417815)) (node (lf 8191327264458147414166) (lf 1130496975025029142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293461) (lf 7231844329804901122060) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 7084306414808068325404) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 8634031095177303195712) (lf 4362592305) (lf 4362592305)) (node (lf 53332689952801) (lf 1130496976098770982) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260747) (lf 8191210134026410508308) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 8191264177221939052564) (lf 286725)) (node (lf 11476967587) (lf 8633832917002489233436) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 8265123235300205346880) (lf 4362477601) (lf 4362477601)) (node (lf 12986944728738332016672) (lf 1103489671985922086) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1155211) (lf 756690501989793803) (lf 7453340374375221149722) (lf 1155211)) (node (lf 96768365985928) (lf 8633850937998068514856) (lf 96768365985928) (lf 96768365985928)) (node (lf 663561) (lf 136354072559706) (lf 663561) (lf 663561)) (node (lf 9224444023324234301610) (lf 1130522267014070342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 1035926879670681652) (lf 7969849215037097885734) (lf 1543675923)) (node (lf 11745452199) (lf 8486340038001930223660) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 1103512759717183496) (lf 6510223377) (lf 6510223377)) (node (lf 9224480056518695862450) (lf 7674611221371986198536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 1053958868151468043) (lf 7674737355146901635140) (lf 85232590957988797898440714)) (node (lf 4228177943) (lf 119858847760436) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 1103489670912180246) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 6272640659568023879692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3539291) (lf 7969741119849947774998) (lf 1335431)) (node (lf 99517413531813) (lf 7527109337371195686940) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 909820591069544490) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293049477) (lf 1035913685262712860) (lf 7453232291282698944544) (lf 95118293049477)) (node (lf 129205167022243) (lf 8486340035802906968104) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 131957099724906) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076833871) (lf 1130525566756962392) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801122309) (lf 1008908580441292858) (lf 7453277332776530870314) (lf 46732801122309)) (node (lf 91882494649641645491191824) (lf 8486466138791496826924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430150867) (lf 855760902866583564) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437720) (lf 8191246156226359771144) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10478020867438799962132) (lf 1008926169741606923) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576115739) (lf 7527136375461634375738) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 1130500273828397082) (lf 15101272277) (lf 15101272277)) (node (lf 3293473) (lf 7453340366678639755276) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 7453376400973216923670) (lf 4630618117)) (node (lf 1035923583082487942) (lf 9150503880653881835548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 116561454579844) (lf 123159530176596) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805189808295) (lf 1130522265537675312) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 11275395112) (lf 8191237162221244547104) (lf 385055)) (node (lf 11068316684945203691532) (lf 8265105207707556298792) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082829) (lf 138004682154094) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 7453151213295266594824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 981890277923356683) (lf 8781623050071129653290) (lf 117110136348821)) (node (lf 132503030800529) (lf 8855491092258906521644) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 6493920523659648335884) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 15033524320) (lf 6375612447) (lf 6375612447)) (node (lf 4362575931) (lf 116560715481146) (lf 4362575931) (lf 4362575931)) (node (lf 1126021967331868826) (lf 1103489671583268896) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375405) (lf 7969930265536739541004) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3441021) (lf 6272640667264605274138) (lf 319495)) (node (lf 2751766537) (lf 123155772080156) (lf 2751766537) (lf 2751766537)) (node (lf 581701) (lf 8855446079352376918102) (lf 581701) (lf 581701)) (node (lf 1925227) (lf 1103490773510832196) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 7969849213937586257956) (lf 3288473609)) (node (lf 1062946280693858444) (lf 8634112146776456478760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 1130500272620437512) (lf 5302214727) (lf 5302214727)) (node (lf 1666395640378834994) (lf 7453205256490795139080) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 14563942537) (lf 981896878281670732) (lf 7674728344649111994430) (lf 14563942537)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1103496267847827476) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 1053968765970890854) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 131953878499386) (lf 516155) (lf 516155)) (node (lf 6376054815) (lf 1130507971080994852) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 7305631310497920057364) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3473749) (lf 7010456384819777716246) (lf 548875)) (node (lf 12013854883) (lf 7527046286976412385308) (lf 12013854883) (lf 12013854883)) (node (lf 12953567392) (lf 123158187999296) (lf 12953567392) (lf 12953567392)) (node (lf 123710025113761) (lf 1103492970520854566) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 810733698323546123) (lf 8781505947684724785178) (lf 1155085)) (node (lf 58827831894059) (lf 7822230227550390878248) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 8855491117547673960538) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 1103496271471706186) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570256915) (lf 1080962875944468532) (lf 7453367402570055188518) (lf 5570256915)) (node (lf 16040452263) (lf 7896071249239915102252) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 1103464381473275916) (lf 132505178579089) (lf 132505178579089)) (node (lf 958517) (lf 7305766411889671651336) (lf 958517) (lf 958517))) (node (node (lf 120409073885339) (lf 981902372551442443) (lf 7969930296323065118788) (lf 120409073885339)) (node (lf 991285) (lf 8634085131775761973300) (lf 991285) (lf 991285)) (node (lf 6510288983) (lf 1103492969447112726) (lf 6510288983) (lf 6510288983)) (node (lf 3277083) (lf 8191102043237306908684) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3375457) (lf 7969759134248457289750) (lf 1597579)) (node (lf 6641602578041397330052) (lf 102265050841116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15235342531) (lf 136353133035596) (lf 15235342531) (lf 15235342531)) (node (lf 7449927751) (lf 1130522265135022122) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 1116978477548142603) (lf 7453277327278972731424) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 8043645199630836695080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053962173263995018) (lf 9150639029324633423974) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132507192090855) (lf 1071978764957499486) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312403) (lf 1035930178205564986) (lf 7674701312056231444522) (lf 10537312403)) (node (lf 132503030849709) (lf 8634058105779951190060) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1103490769752735756) (lf 14698602707) (lf 14698602707)) (node (lf 2056379) (lf 8191264170624869285896) (lf 2056379) (lf 2056379))) (node (node (lf 88521223397525) (lf 14630871130) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834534455804051482) (lf 8265006138411358617658) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 1130512368456482842) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 8781505939988143390732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7969903249436533407766) (lf 10000343173)) (node (lf 2751782949) (lf 116558702215196) (lf 2751782949) (lf 2751782949)) (node (lf 6912860231) (lf 128657088397396) (lf 6912860231) (lf 6912860231)) (node (lf 1108012517094375590) (lf 1130534360165761072) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187979) (lf 1053934678895296523) (lf 7969903254934091546656) (lf 1187979)) (node (lf 130304007577771) (lf 9150548923247225389096) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1130484879457419272) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 7453160220494521352200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777031044682629126) (lf 12886007872) (lf 7453367408067613327408) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 8043618184630142189620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098995421161226388) (lf 1103473178103300116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 4362575925) (lf 8043744288718243676218) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1130514567882424352) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7010438369321756573716) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3359103) (lf 8191102050933888303130) (lf 1368199)) (node (lf 401449) (lf 136349911810076) (lf 401449) (lf 401449)) (node (lf 5436399625) (lf 131955757547606) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 1103496271069052996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 1053936880133685292) (lf 7674755351953225105444) (lf 5436219409)) (node (lf 4228259887) (lf 9150638995239772962856) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130511267736879112) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251))) (node (node (lf 118757323341960) (lf 13691347020) (lf 7969885257028256448574) (lf 118757323341960)) (node (lf 93091568025196665124454420) (lf 9150503893848021368884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631495) (lf 1130534358286712852) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 12953329809) (lf 1080992562489983082) (lf 12953329809) (lf 12953329809)) (node (lf 105565935583406) (lf 8855491099955487916090) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269373654) (lf 1130514568150859812) (lf 123160269373654) (lf 123160269373654)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 7010483406417541988374) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8633850931400998748188) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 128655746220096) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 1130522264866586662) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81000833945388945089052676) (lf 864776894657298443) (lf 8191246166121964421146) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 98967321215016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 131956428636256) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1130525565817438282) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 864793387331960843) (lf 7674737338654227218470) (lf 10403111059)) (node (lf 62125695672361) (lf 8486367059599694495788) (lf 62125695672361) (lf 62125695672361)) (node (lf 131955422757008) (lf 1103469879031496716) (lf 131955422757008) (lf 131955422757008)) (node (lf 16712130791) (lf 8781505937789120135176) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983818403978) (lf 1008923973604081750) (lf 7969903275824812474438) (lf 981886983818403978)) (node (lf 4362510377) (lf 128654940913716) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769429) (lf 1130522263792844822) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 7453250294686092181516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7453340372176197894166) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 7527136358968959959068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 1103489672657010736) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980775231620) (lf 810740295393411083) (lf 7453340377673756033056) (lf 7527046286980775231620)) (node (lf 33538393350187) (lf 8633941009990616088616) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 137999447662624) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436268774) (lf 5682227753418909384712) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117110136283283) (lf 1053944576715079738) (lf 7453367404769078444074) (lf 117110136283283)) (node (lf 106114751766697) (lf 9150593961442522431532) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 1103496267310956556) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 8781587002582412951560) (lf 2007277) (lf 2007277))) (node (node (lf 720662262378037388) (lf 1053962168632688730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276715) (lf 8855301948771138011194) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 1130517866014703642) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 7453376395475658784780) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 6125039693076896153626) (lf 11074117765)) (node (lf 26940786663433) (lf 9150539909450900865052) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 8855491114249139077204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 925799) (lf 1103492972131467326) (lf 925799) (lf 925799))) (node (node (lf 1433735) (lf 1080956278874701864) (lf 7010510435711887654948) (lf 1433735)) (node (lf 97318390243469) (lf 9150566937645734903848) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1103469878763061256) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1085498367919390896) (lf 6125012661583527231496) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659209) (lf 1035933476740448320) (lf 7674755358550294872112) (lf 10134659209)) (node (lf 434227) (lf 9150422829054728552500) (lf 434227) (lf 434227)) (node (lf 52232775721031) (lf 1130500273425743892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793629) (lf 15704612970) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094074909) (lf 8634058113476532584506) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130525562998865952) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 7453250302382673575962) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 9150666010240467468316) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973352517) (lf 9150666042126304673878) (lf 5973352517) (lf 5973352517)) (node (lf 131407546245323) (lf 1103503967650562116) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940557) (lf 864790088797028363) (lf 7305676356389798494246) (lf 14026940557)) (node (lf 7449468971) (lf 98967589650476) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434573) (lf 1103492968507588616) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 7305658325498614562824) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 963886874261880843) (lf 7969903271426765963326) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 8486457135990288580660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 1130493676490096662) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 8781343810401557757964) (lf 3178773) (lf 3178773))) (node (node (lf 1008911880453062800) (lf 1117024658043895920) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12819316910) (lf 7896161332227578953792) (lf 12819316910) (lf 12819316910)) (node (lf 1843297) (lf 1103503965503078436) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 7453277320681902964756) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7453223278585886048278) (lf 1335429)) (node (lf 10773132748219717271556) (lf 98966515908636) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6644392003) (lf 8855491103254022799424) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 855777395541000234) (lf 7181492323) (lf 7181492323))) (node (node (lf 112709673787525) (lf 1008892087498440732) (lf 8781623041275036631066) (lf 112709673787525)) (node (lf 129204227498147) (lf 7896044225443127574568) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 9150666047623862812768) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211047) (lf 1130525566220091472) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 981886982408585274) (lf 8191264187117543702566) (lf 14161240211)) (node (lf 62126769446929) (lf 8265096202707324796972) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 1053959969609433174) (lf 8191327257303536304202) (lf 18143888236565)) (node (lf 1405189058732654632) (lf 8855473082258443518004) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 14564384981) (lf 1130493676758532122) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 7010555458514021908492) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 127005338443943) (lf 8486367050803601473564) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 8265123246295321624660) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1130514568956166192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 864783496760524840) (lf 8781505950983259668512) (lf 647185)) (node (lf 26941055082509) (lf 112161460944936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 138001460928574) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407344877742) (lf 7453115184498247565320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925125) (lf 918839882200645643) (lf 7969903260431649685546) (lf 12147925125)) (node (lf 132504104607917) (lf 136350985551916) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486623764) (lf 1130525561656688652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25636487230) (lf 5903624713299868942348) (lf 25636487230) (lf 25636487230))) (node (node (lf 87971467526284) (lf 1117012562409111563) (lf 87971467526284) (lf 87971467526284)) (node (lf 1126004372998078618) (lf 8486421110491804434490) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 1130494776672829472) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 7674755338759085572108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7305631313796454940698) (lf 13221798021)) (node (lf 2751782921) (lf 119857237147676) (lf 2751782921) (lf 2751782921)) (node (lf 126458200121478) (lf 8855419057754612645974) (lf 126458200121478) (lf 126458200121478)) (node (lf 991345) (lf 999903578733396030) (lf 991345) (lf 991345))) (node (node (lf 2214731789) (lf 837764092583575563) (lf 7969786163542802956324) (lf 2214731789)) (node (lf 792728653582860428) (lf 126455112319016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 7453178234893030866952) (lf 958547) (lf 958547))) (node (node (lf 14563860617) (lf 1080969471201902603) (lf 7969930285327948841008) (lf 14563860617)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 12617996333166656897094) (lf 1103489670777962516) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3260681) (lf 7453160222693544607756) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972919820304) (lf 16644104312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592315) (lf 8634085135074296856634) (lf 4362592315) (lf 4362592315)) (node (lf 6376087639) (lf 1130494776941264932) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 7969687075554907602964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106507) (lf 98965106622475) (lf 8781415875692177211418) (lf 106507)) (node (lf 96768366002340) (lf 8043555127638289121320) (lf 96768366002340) (lf 96768366002340)) (node (lf 5973254153) (lf 9150593986731289870426) (lf 5973254153) (lf 5973254153)) (node (lf 131407411765419) (lf 1130514570432561222) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 12080701492) (lf 7969786164642314584102) (lf 11879587985)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 6510223437) (lf 1103500665089097736) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 8781397851398063046664) (lf 2056371) (lf 2056371))) (node (node (lf 50031738740763) (lf 14228185172) (lf 8191291221909447508030) (lf 50031738740763)) (node (lf 516135) (lf 117659824472116) (lf 516135) (lf 516135)) (node (lf 9076798002144061571222) (lf 1103478675795738646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 7822176177757792567324) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 9150539929242110165056) (lf 4362592289) (lf 4362592289)) (node (lf 53332287299617) (lf 1103478676869480486) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 7453367392674450538516) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286727) (lf 3375445) (lf 8781559987581718446100) (lf 286727)) (node (lf 12013838499) (lf 9150341751067296202780) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 119859653066816) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401054597152) (lf 1130511269750145062) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1269899) (lf 756690508633669660) (lf 7674701303260138422298) (lf 1269899)) (node (lf 1400875) (lf 9150359772062875484200) (lf 1400875) (lf 1400875)) (node (lf 729097) (lf 8634112174264247173210) (lf 729097) (lf 729097)) (node (lf 9224435015574619766954) (lf 1103503967784779846) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1812111379) (lf 1053941277911760948) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 12819226795) (lf 8633913990591875072044) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 1130534357481406472) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007157) (lf 7453277314084833198088) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897410068490) (lf 1117009264881107028) (lf 7969885260326791331908) (lf 85232590957989897410068490)) (node (lf 1396149972701069334) (lf 8634058110177997701172) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 53332287348821) (lf 1130511268676403222) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 7010510422517748121612) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3277151) (lf 8191102048734865047574) (lf 1597575)) (node (lf 95119098552453) (lf 7822257242551085383708) (lf 95119098552453) (lf 95119098552453)) (node (lf 15235326147) (lf 126457528238156) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1103492970789290026) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 7010528447911373914144) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 8633913988392851816488) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 136355146301546) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960527) (lf 1071975466422616152) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931262867980292) (lf 12483354682) (lf 7231979454286396899370) (lf 10182836931262867980292)) (node (lf 91882494649641645491159056) (lf 8855401020266358947884) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698586323) (lf 1103486371706159116) (lf 14698586323) (lf 14698586323)) (node (lf 16712106200) (lf 8781541966586139164680) (lf 16712106200) (lf 16712106200))) (node (node (lf 10478020867438799962124) (lf 1008926172627337306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638576050203) (lf 7822284280641524072506) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 855768599447978010) (lf 16711885013) (lf 16711885013)) (node (lf 3178789) (lf 7674701295563557027852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7674737329858134196246) (lf 2483200005)) (node (lf 1035923583015338118) (lf 7896161312436369653788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954875284410613892) (lf 8634085149367948017748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720846534) (lf 999895882152001584) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 11274616843) (lf 8781532972581023940640) (lf 647199)) (node (lf 11068316686594672459788) (lf 117659019165736) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 112713566560397) (lf 1103458883646619656) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 6124994647185017716744) (lf 7583965233) (lf 7583965233))) (node (node (lf 117110136283269) (lf 981890281211904064) (lf 7231979457584931782704) (lf 117110136283269)) (node (lf 132504104607889) (lf 9150638997438796218412) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098997070630109380) (lf 1103469879568367636) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3219847) (lf 7010429357724455305228) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 8634031091878768312378) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967331803290) (lf 1130512368859136032) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457325) (lf 8781650055176219508748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3473789) (lf 7010510430214329516058) (lf 581639)) (node (lf 335909) (lf 126454307012636) (lf 335909) (lf 335909)) (node (lf 4765294601) (lf 9150593984532266614870) (lf 4765294601) (lf 4765294601)) (node (lf 61030076801099) (lf 1130512371275055172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957257) (lf 11543085067) (lf 7453367401470543560740) (lf 5435957257)) (node (lf 1433647) (lf 8855473075661373751336) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1103486371437723656) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 6125057697579801018376) (lf 2023669) (lf 2023669))) (node (node (lf 87970997764232) (lf 1008918473160097803) (lf 7969876249829001691198) (lf 87970997764232)) (node (lf 3557187605) (lf 112162266251316) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 1130517865612050452) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260685) (lf 7010456379322219577356) (lf 3260685) (lf 3260685))) (node (node (lf 106113677893777) (lf 1080990363735162982) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341807) (lf 136351925076026) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 1103490771363348516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 7453205263087864905748) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7453178242589612261398) (lf 286739)) (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 106115624206496) (lf 8634085138372831739968) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 1130514568285077542) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42334217707533) (lf 810733704162213916) (lf 7453367395972985421850) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 7896017203845363302440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 9150639022727563657306) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726061) (lf 1130517869235929162) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 1116991671687872523) (lf 7674728331454972461094) (lf 10134659219)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 1130485979237498892) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040053) (lf 7453340364479616499720) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 981902375839809622) (lf 8191291225207982391364) (lf 120409073868947)) (node (lf 532521) (lf 8855446060660679245876) (lf 532521) (lf 532521)) (node (lf 66526963769431) (lf 1130514567211335702) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 7010528436916257636364) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3408225) (lf 7453277321781414592534) (lf 1335443)) (node (lf 810742502202319010) (lf 8633913981795782049820) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14161633475) (lf 9150639015030982262860) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 1130525563669954602) (lf 7449927719) (lf 7449927719))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7969786161343779700768) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 8265006128515753967656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 9150666050922397696102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 1103512765488545886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 1053944574500093959) (lf 7969849217236121141290) (lf 12147925139)) (node (lf 106114751783081) (lf 9150566939844758159404) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134467) (lf 1130512367516958732) (lf 14430134467) (lf 14430134467)) (node (lf 958525) (lf 8781559980984648679432) (lf 958525) (lf 958525))) (node (node (lf 88521223397517) (lf 1035947770123173978) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455803985946) (lf 105565599039546) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905947) (lf 909811794976522266) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 7453367388276404027404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 8781559988681230073878) (lf 11074084997)) (node (lf 22542605918217) (lf 8486457122796149047324) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912925767) (lf 131955623329876) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720617126) (lf 1130511271360757822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187975) (lf 1053934681110429736) (lf 8191264183819008819232) (lf 1187975)) (node (lf 95119232770189) (lf 119858042454056) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1103464381204840456) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 7674521149379438624776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 12885426187) (lf 7674728336952530599984) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 8264979113515059462196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098997070629994644) (lf 1130494775867523092) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 15435874315) (lf 6375596055) (lf 6375596055)) (node (lf 4362575917) (lf 8265105217603160948794) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034775) (lf 1103496268653133856) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 7453160227091591118868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3383707) (lf 7010528444612839030810) (lf 1630343)) (node (lf 3288670217) (lf 8634112140179386712092) (lf 3288670217) (lf 3288670217)) (node (lf 729159) (lf 136353804124246) (lf 729159) (lf 729159)) (node (lf 1630363545429098538) (lf 1130517868833275972) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 1116987273641295883) (lf 7969903257133114802212) (lf 9731940489)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 118757994446984) (lf 1035940073810214988) (lf 8191246185913173721150) (lf 118757994446984)) (node (lf 99517816152213) (lf 8043735278220454035508) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1130488178931875862) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 7674539165976971395084) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 1117021359509012586) (lf 15100813457) (lf 15100813457)) (node (lf 12886466746) (lf 9150639005135377612858) (lf 12886466746) (lf 12886466746)) (node (lf 15034212570) (lf 1103496268921569316) (lf 15034212570) (lf 15034212570)) (node (lf 3457347) (lf 7010510426915794632724) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 7453205264187376533526) (lf 1106053)) (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 131954281152576) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 1130525563401519142) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81000834017446539126980612) (lf 864776899690758172) (lf 7674755346455666966554) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 8633886966795087544360) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829979607107) (lf 136354475212896) (lf 58829979607107) (lf 58829979607107)) (node (lf 1080994218401956012) (lf 1130534361910591562) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013723795) (lf 864793392365174842) (lf 8191246172719034187814) (lf 12013723795)) (node (lf 62126769446957) (lf 8633941012189639344172) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898653840) (lf 1130491476795719692) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712130775) (lf 7305793433487435923464) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 14362402902) (lf 8781560015069509140550) (lf 8043618171440365453450)) (node (lf 8120705077) (lf 131953475846196) (lf 8120705077) (lf 8120705077)) (node (lf 8120901717) (lf 1130525562327777302) (lf 8120901717) (lf 8120901717)) (node (lf 3473693) (lf 7674611223571009454092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3359083) (lf 7969849206241004863510) (lf 1089541)) (node (lf 810742502202318980) (lf 7822284264148849655836) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 46734412128323) (lf 8634040113371674230868) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 1130511270421233712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 837761893560287243) (lf 7674701306558673305632) (lf 139275)) (node (lf 26941055131661) (lf 8855301938875533361192) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 137999716098084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796782) (lf 5903588682303826657288) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537312389) (lf 1080966172666970123) (lf 7453376411968333201450) (lf 10537312389)) (node (lf 97318390276241) (lf 126455380754476) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 1130517865075179532) (lf 1744981) (lf 1744981)) (node (lf 16779215084) (lf 8781623031379431981064) (lf 16779215084) (lf 16779215084))) (node (node (lf 87971467575444) (lf 1053962166686400523) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1130525562596212762) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 7674737324360576057356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 6272613645666841002010) (lf 13221601413)) (node (lf 3288670247) (lf 117658213859356) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9150639019429028773972) (lf 127008023044291) (lf 127008023044291)) (node (lf 991335) (lf 1130514569895690302) (lf 991335) (lf 991335))) (node (node (lf 95667176423558) (lf 1116985074618007563) (lf 7453232293481722200100) (lf 95667176423558)) (node (lf 130304007577765) (lf 123156577386536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 1130491476527284232) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507124760752) (lf 6272586614173472079880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563860629) (lf 1053947873035026439) (lf 7969903263730184568880) (lf 14563860629)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 855765300913094676) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 5682272791614206427148) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 16107233392) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094009373) (lf 8855419042361449857082) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 1103512761327796256) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11342585993) (lf 3506559) (lf 7674611231267590848538) (lf 11342585993)) (node (lf 97318121824393) (lf 6641602578033813061672) (lf 97318121824393) (lf 97318121824393)) (node (lf 663621) (lf 123159932829786) (lf 663621) (lf 663621)) (node (lf 130307900137643) (lf 1130525565414785092) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 864790093830291508) (lf 7453250308979743342630) (lf 10805715081)) (node (lf 4228243495) (lf 8633886968994110799916) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1130514566271811592) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 7453232278088559411208) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 981901273039798283) (lf 8191264200311683235902) (lf 50029725442067)) (node (lf 134152566636692) (lf 8634031088580233429044) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804116066455) (lf 1103473178237517846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 6272613637970259607564) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 1117024657037197323) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 8265096213702441074752) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 1130525563267301412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457353) (lf 7453340371076686266388) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 7010510428015306260502) (lf 1597573)) (node (lf 95119098552483) (lf 8633886960198017777692) (lf 95119098552483) (lf 95119098552483)) (node (lf 97322144410151951708749891) (lf 9150639008433912496192) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913024067) (lf 1130507971483648042) (lf 6913024067) (lf 6913024067))) (node (node (lf 95118293082253) (lf 10470088732) (lf 8781650062872800903194) (lf 95118293082253)) (node (lf 129205167038635) (lf 8043618178033072422952) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 128658296356966) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 1103512764549021776) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 981886979388424203) (lf 8781559997477323096102) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 116559775957036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933443) (lf 1130496974353940492) (lf 5704933443) (lf 5704933443)) (node (lf 991321) (lf 7453376393276635529224) (lf 991321) (lf 991321))) (node (node (lf 18143888236557) (lf 1053959969877868630) (lf 8781623070961850581072) (lf 18143888236557)) (node (lf 1531963) (lf 8855491096656953032756) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 1130494776270176282) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 7453277316283856453644) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3506539) (lf 7453367393773962166294) (lf 4630585349)) (node (lf 783718705347707014) (lf 8633941003393546321948) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 116561924366530) (lf 119860995244116) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805726941383) (lf 1103496269726875696) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 90119) (lf 963862688562855976) (lf 7453367399271520305184) (lf 90119)) (node (lf 33538393350157) (lf 7896161319033439420456) (lf 33538393350157) (lf 33538393350157)) (node (lf 1495239061920055308) (lf 138001997799494) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1974385) (lf 5682263782215928414216) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 954868683447631936) (lf 8191264189316566958122) (lf 14295408773)) (node (lf 132503030833297) (lf 8634112148975479734316) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 1103512759985618956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636356158) (lf 6051198665889813790732) (lf 25636356158) (lf 25636356158))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 1126004372998013082) (lf 8633995063081749282874) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 1130496975696117792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 7969903243938975268876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3375485) (lf 7453205266386399789082) (lf 1105927)) (node (lf 3288670245) (lf 8486484144393913319452) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 9150566962934502342742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098281) (lf 1130525565012131902) (lf 8121098281) (lf 8121098281))) (node (node (lf 3288473613) (lf 837764098019508268) (lf 7231979450987862016036) (lf 3288473613)) (node (lf 1062946280693907620) (lf 128654135607336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1130494775062216712) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969687068957837836296) (lf 811091) (lf 811091))) (node (node (lf 10805747849) (lf 1116998268757737483) (lf 8781623053369664536624) (lf 10805747849)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 12617996333166656897046) (lf 1103490770289606676) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449))) (node (node (lf 10625756967207516225552) (lf 16643981323) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 532543) (lf 9150593969139103825978) (lf 532543) (lf 532543)) (node (lf 6376087631) (lf 1130496975964553252) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 6272613642368306118676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 123154362793995) (lf 7453277323980437848090) (lf 221195)) (node (lf 792726454291169416) (lf 8264916056523206393896) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 565257) (lf 126458467762266) (lf 565257) (lf 565257)) (node (lf 129207851638955) (lf 1103496271203270726) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 12080021515) (lf 7231979452087373643814) (lf 14027071633)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 1130522262853320712) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 7010528434717234380808) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 14227767307) (lf 8191327250706466537534) (lf 85231410240267290920763402)) (node (lf 516119) (lf 8634040095779488186420) (lf 516119) (lf 516119)) (node (lf 9076770979996205891734) (lf 1130500273559961622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 7453205258689818394636) (lf 3211543) (lf 3211543))) (node (node (lf 3422904355) (lf 7895963154052764991516) (lf 3422904355) (lf 3422904355)) (node (lf 35738356162593) (lf 117660629778496) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315920) (lf 1130500274633703462) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375437) (lf 7453376399873705295892) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p41620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8604580d6a5bf215c3c052dd81d2101493552db880a371a96cc06d00f14b5e3c088570edd0c9606586c50ee60c943a8c7510fa54b5696a8db7039e35ba96ac1c70396365a003c2ef0e561ca418f926b0f96001c03180670e8635ec6c587bb23f60a443348d8ea5a701fc0408da2a4a7494c06b52d19b4a071c6bf52cf9b46071c6bd5265810a06cc93252cd8ff2126a965c85b0ef9499e03a80cb24ce1d5a964c72d08220fba963c8470f194b1692984112587078c05652c187e24afe0f18410a4a71cb40789252954b1cb414586a315494abe3948a850d462a0a955c30b2489490e18383f480134aac042924300123934180928da4be035a004d2af00121ccc18882df0e5a0c1c39492ab010a4a3415752bd85d6019439692bba4d64ae61fb83eea56f092411f52b386160fd2958c1af25314abe955800905aa39349588d0701ca4abc6ec82cf1c620ba4158872d07de0fd41fb830b1c3209ac18f87cf0e961d6c1c092b31b314ad601d8074a56701840a98075007635b2958d2af1bb24ac470c815907023662958d2ab00aa01a4921827500f14abe0e99296a55b216c3d752ab80124a0c952c30124894a36921802501ad4a2642e8788a5071ccc396872905c20b94044830724e5490e00487330e5a1ca406680d107e20cec92182e105ca49ce10282aea487002439680d107e20cec078841080134a1c7189243252e4aa472682b71a8203c49438e31252e4aa47269243056e350404282b31bf2015405681af1b72066c946928324864a1c71892972552393415b8d41010a0acc6fc8055015a02c4395800924e63a5c2d88eb123963a8494485671d5611a42b98e8aa5131cac2f952738e561ca48fd84c7098a3a2c73d84611d41002672682b71a8206cc6b6810705d20204395872900123a5c8fd84c51d163a8403384df24e63ac40e5818124df032c3fdc7890e9b21743b640099c9a0adc6a081b31ada041c25982e9010a0204399872b0e524a2475086d509ba00249378eb1254a1fec3a6878d030a0a2c64681e3062e302a952c0810e56126420c8e8b03ca47c2004c1810f121e343a3874d0eda1fec065800909314a26259872b239613347588e7b24c6072c9525283a52e4aa494492831b314aa63968301254f101c1f85283a5063932944c72d25114a9620b818109321e3442387faa5470204174840501d24a8292ac72d24a94a860ec929f8196499c3ce529d82aa06da94dc04b00f14a66396872b010e065294bc72d07de0fd41808410a52b1d0c3ab8074a52721743bb529181b2035a947c4b309314a363968d9925134a241fa528b81fe035a944c30b07023862943c72d0e5249d60449274a50b021406b528381ca05646835281898a12b293fc08b096149f639683eea4f71d443db5279833200c4258483990e2218c41c52778f6e032c3a88772a4db1cb4395926ca4eb0c1c15552738e5608de0f285ee845f08bc00e8236a4e3021c936526f8e5a1cac0e781cb1b3236e4936c115033149ae18f926981961f2c933c85b0ed5499602980aca4c71cac39484eb09ce498674591fb1d2d497e39680d507e929f639586fb0de229f42ee85d314f629fc2d0857ca4bb1cb492dc0d107e94966036830b24af080c11f525581a203e4929c41107e1494602891cea49f03bc03c524d8e5a1cac924c0870331490e9219248a49721c439e52498e562ca459885d30bde3ac2923c6f90de21922921c72d07de490c922c72d07e9490e180924183e2104291fc30f0d79166e388859b0e4948f6106820f0e0948ee2d39218a4731c4439b523783da035a91ac43509b548ce07f81f4a4631c3c39147558eaa217e42f8730a44b48bc2ff4861889e1572301c7310c064894430522f905e1d4e3a988610e6148b68f48034a4570c6c59d522982721c3c1ad8372a44f2024912c863105d488e1c88b12a443078409d81b6a43f1c44292859d0276152290ec71106b605041b9521b8e2e168c90cc70f0e49214e42986e48f2b1e54405c8591015485e38787150e45485641188350fcd484e403881b90de206a908c55d100e204e4378812a41f1cb41de83bf06c20aa2906c3470666035a905c1e7014206e2904c6f90dd61cda903c307054d481618282a8a4071c2c2c4851b0a7548061de83c10112081418382a8a3ff15cc2b6811ea3fb10a425451fb811610a425851f98e260dc28fbd1f71e6211ac79151f7890211bc79051f586461ebc8f9c85b0f950f0639683c0a3e315cc2f651ef80de116c38c8458a3db211c3c151eb86b60dc28f4c20704121c128f3c06f08b547960378458a3c701bc39087150e2e117a8f0c6d10db2477e18180d6a3bb137428351db8b5a472c8e951d9819e07d2393c70f0e4d475e3068518a3ab01a407c827900f116060978223006912a604584a88af7160437a857aa3a733dc2d88d02a38f022c21191c6a3a301bc210845aa39f01a48e6c0fb00f1472e30685eea39301a422d51c7898212a28e2c6ed0e6d470e24991c18b6a46fe398881b237b21bc42f51bb86120aaa8dcc20b054d46de16091b58e621f1c4268866a3671bec37691b18d2a1cda8d7c4930b7546b632191a2a35721bc43651a98dea1bb42d48724a34f04740c951a58a5214ac01a518386b20f6c1e283aaa2df460c8b78637220d468e1058305048d46862e785210b69309627f85031849) (q (ReplayFast.packedGroup 6 0x1ecc9688e111b3e377407a85b100aa146460580ad167f07ac2084a5f810a1cac394876f0196072c2ec81c50bc236746da8c791b36302c02a80f503d602b24f5c0811a7a37dc70b8e9d010a015403280f501624b4425984cd0f6239dc3a384172599211697992f505de092452f84e90cd21aac422874b0f6627ac70b8b3380ca4b424f5c2490e661b4c395872913d632349688b058b62367a52fc2b705660ac404092f30e521cac8fd92f505de34cc6d98e0f1bda3a5403292d100aa13bc0e587b10f661d1c3a587890ede211406586ab01da0a2c74780850e521cac8fd92f51b660bbc07a80ad25e6066c74a84ef0396032c0bf80e9020e37349328d6283ab4bd4004925325561ccc37c86f10ca2297c0ea8b05167e1b4c5994b3f85660ac404092ff05de092439587290d8a4c8418b83190516306c6438b3f0d4203d49408b41019605f42f08db71687472c2084b41810a020497f876d0ede1d1c3a587f90f664b447048e0f1bba106424d805526012cfe04092ff1c223a046da92d109da4c643d94b338e5a1ca49368caa960b075452f808125564bfc37886f90ca24bd4004925305de09243998b051b3e07f496887af0f621d0c3a387cb0f7a0a443348db325021b546da80ed0d8a4c0a582c73314be2c140ea808125564bfc37886f90ca2002492982ef04922ccc36a8b3f16822d0c3628e1103fa4b443d887470f7a1a6c1484b43810a1cac394931f015612b25a0c0810e5a1cac747931b1c1e03b436292bd191205f45f54b3394be075404092ab25fe1bc437c865125ea002492982ef04924a045998b3f1c1e07f496887b10e8e1ef4148869b263e4a745924b3f8e5219a43618caa96671ccc3694b259c1e33dc96880e523e92c160ea8a5f01024aac37886f90ca24bd4929824900121ccc396872b0e522cac5828b3f168219a435386d52502383c6d9817d02f24af450980e901ca4a748ed8dcc83ab297c04092ab25fe1bc437c865125ea002492982ef04921ccc396872b25062c940dc8b4325e20adc06f8b2b160a2d0450986d502f23a946cf8d9b1666075495e52f1810234746898d1725a203a40df92769d4b1cb4395872925e22cac5828b3f1682284c334850902f212b46d94b438e561ca427184ef09da4c6c6978e811d12022c25682b70bde14245a04b25a4a600243958b43164a138c27784ed1d02472c7444b4381ca037c0ac8cc8964b4a0c52f92ab0de21be432892f524a609240048733164a1b545a082b71a5e344c69b86c508da4c7c94e8cc896831ca459f869b16812c9697f92f505de1cac37d86f10dd2472c98782b71656056c392857916862c942ee85911d494c3e0408d1d1a2634f498a92d094bf4aac97f86f10df2194497a800924a60bbc3959327261e388c67084ed01ca4ca468f803908da11c42338e2b1c5a38848e38e2902b6347c6d192d30e561ca40dc8dbf033e4cb4537849314bd4cb60df819f01960254995c76b10b61d82994d329264e4aac9878ce11c46021423684671c56388407a84cd00ae02c2994d32725564c3c6708e2325ea1ccc94182df010a0154236847108ce38ac7168e2101ea133422480af0a8a144c30781b6a61f1cb43948089060e0aac9879282a64f1cb4993830707e205642085327a5561bc437c865125ea002492987331b464a7436186d3263d4c9606f82bd06454c8e042804b01594c8639687290d362fa298fc72d0e5632245f5817914e14a760ac929ca63b012c02681baa63713a42768e7ca6331d2c0be9310a62f01ac06b53158f66072c989c74b26231dbc065530f810a1cb4394830705560b3c13d530d90ae1fc2984c7af25a14c0e396872919562fac1458322a5ff01940338e08a5a307f411d5253a5560024968925325fe4c0c0ac9296a60737fc9858e1b03fa4bd46d2806b01b202dc17c806504921cac67280e301ce370472091cb04f6392c02a93030e8e1ec411d862b0c6e38ec8e8845d1c6e15ac23e8e44a607021497c87bd0ff24a0471e86690b620a4424e82b1260312cc0585281810a1cac3949280a5ff4aac9818dfea4db0a2c5f55253a5a202149558dff00124c249858e1b24a6035498181fd25f20be403282490e561ca497a8da524da08ec31586371c7647ec9808e3d019619a43b687470ff24bcc72585b1093e104c22d52f38e564bfa936d2f51b4a4be417c80650e561ecc3a5876f019649b40e592f31b81494e968808524be494a985c72d24854c26396872900fe02046d28e1b249a0c1c983c02f055d4c0e1c08d7ea5fb0c1c15752fba5623702968c00925f24aac6ff82f900ca1cb439592831a464a1c03e8e1b07de4bec97e80cb07ea034c9368dc1260635fc96881cf2532392c982c1eb0bdd4c0e39592f51b4a072c979ce4b23964bcc720526d837e07046d2926d1afd4c0639592f51b4a072c72592ff8ae617ca97ec1fd05f20194124876f0e961ecc317823aa5f7348c9558dff00121ccc39486f10dd2037406d8dc119ca491c39186d302ca18bc722871f195a1a6c65752f98e561ca427484ed25ef38f48fd8e3aa5eb021c93652f38e5617bc2f9860b0ae639142348e3a96831ca45a086a316894bc639488ed0d4623aa977c03901b6499a003c081056e037c00352eda3f63a22975cdad23f636ca192c0ed09c60c92974c04f00f14b9e049831f25cb1d8c971c85d0f99) (ReplayFast.packedGroup 6 0x21743d987cd25a20f7c31583270d7e1ad2962c2b1250e4e0c6d18da505660adc6ce8d1300aa4d7439683ef0e521cb449a92c4a7074d74394872d126a1cac960d2c103294dfe2ea873ea6cb0f949bf92f526fa360c9c7938326c94e3e9be938da5ea4e2e1c08d82a70f395c2748e62a6f7021c394872d26f54d9697a937d1b06018c04382b10dd21bc4394872d1c064e1c6f28275040609cc67482ad0e4638cc9b18e1f01ca0adc03a8d290eb24d8442e8d5b0eee04149b2938987120e3460f5387a49a1bf4374821706e24df437887290222356c1b58b6107224e163918ba0a7074df404382b10e521cb41c0840d0816380c197827325620aac6f28d290572387a9c0d2b11a514df6396937ca6ff0f943968da926fb4d741fa537b855a4de6017924ca6db0f949b6537785621ca41b58c151a8a4994206537587b2102c139937386fa367a9b8c40d26df078c0ca536d87924dae1ac83aca6d349942085367856636729b2c0870e561cb49b08d5b024e066c0ca5361810e1cac3969360a6c7021c395872d007200ec6948d5b26c304440d88196a6bf078c0de535d861e0c04003535b86b20f941d6526581e249929acc7e90fda20942db47df875a1d563aa87dea55f1ddc42e8758a4ab1be4378934d26aa00249559255255d4d5e6d186691b654956955934d24be094c12f826b1bba337c027807901ee49529aac72d26954d4e1298d9ea3a7474c66945e182fa17846db53518e561ccc39491cb269f1b6435c534d86221cb4003934b861e0fd29a4c6f90de21ca49a3c64d0d794d1617482eb1bf54d0e1b5821aa68311cc711421f89d6139c10f533f84c2377299ec0ef26454cee088924c9a93352499d8d0b033a344a99dc1a3033e35126a4cd491b36068468b53399b9a07046c753379b7e06fc0e08da325ea35ea99ac2910e9b032c3a687bca60b216c3dd52c9a5924c1468f526d89da13a42718069258634cc025924e8e971cac3948e2923f6388a3a1c06505de032c3b7874b0f661dac3a187cb0e5a49b496852bd81120c1c396872905560ac495e533387ee0c9a993c72b0e5212b496184b30072025298fc8570f654abe32492aea5930af415b8ddea56b1e84929c8570eb5491603282552569361e3348e0e965b1cac39484e909da087e70791fb1c110756395821e800f4aac004824924a607545968d87000e383a10fc5510ab617cc70b40078e521cac8fd8e0909da35e4031931f05de1cb496483ef248a0fdc183821f1bf6001c0408d1d01964a043b58e110e861b143e583269b0f0754395872925924914069932723f612c421183811b16361c233846319a205946ca532783aa2cb41c08d8ea61f1a6c19352d590de1f7a966c42309b532ae31b8caaa5871cac394808b23f612b469784c51d014ae60fe872d05221eec3a187cb25720c7a95dc7bd24bb4b8c1914b2da576002427481d524a6092439692c907de497492283f701a60c1c9938d7b165a001c68792cd05620acc6ba805525854b36334808305de09249668d62965b00240ea92c9248a0c1c9938d7b0cd21cb41f792530e561ca496a9299256207ac9418d0f0bde0adc6cb85e116594b5605c800903aa4b249228307264e35ec33492bb09d2020c92982ef04921ccc3958d6f25aa472c36a8d910d8a4c3a993c38125754c161598d18a577002492992ab0e661ca49858dfb0cd21b4c3618ca4843f1cac0e381cf1b3e385c982929883ab4aac3968729043e0752752ce0f0c6e39f20eac1d525563a9495d93271c1d4cc69728096a65f21743b15329a4d20c8a993d2ab00121ca439591fb26314c7e07680df1c224a0468e530f83fa0194396872b0e52323498787430f964ae419353158e561ca46cf8db30c6e47ec6d64ea5a5ea075495580091d4a18bc6cf4ea580123a940ea92ab257619a498a8e1725e64c663168e08a62b1cac39485b1190146f63728731237a213a987c76b0f76032c0be8294a6071c24980c73f10db1cc48de886ca5e33a049798e9ca59b07f433482ef04921cb414887bb0e861f2c1f783f70d3a0c8295dc1d50c5e0022432c8650e613a9697a92d303aa002492982ef04924aac396872b0e5237ec6d180650c6e388c8fd92f31d4a38a471784e90396032c3b587430f9649b61f783f70d3a0c9a4f5c0f5108b015405641d5a5ea002492982ef04924aac395872903aa47ec979884513d637ec7178da31c5213bc582c0831d4a01949798e2f0e5a072c58292ba9d4b03a40728dbf02b23382582d2f31c5e16c40e5808300ca4bd415887470196036407280df19c2347c94e93228e8f0ac404180650e5a1db43b787470e961e243fc87b30476003c009925d07ea060424c80d3033612cc04880b31a3d27ae3968729043f022418382ab055e087c13e484583aa4bcc97a800924a60bbc12492ab108a27ac3348d631b3e2c1470b4d63810201940fe92d105221ec45a0c85d0f792c1600492ab0492494c0ea884513d619a439587290df21bc42d88a5f8c92321a4f5c08125e61ca439591fb25ea36cc7078e95039613bc95e80e901ca37340ac8cf6908b020497987290e5647ec97a82ef04920ac415982b7108a1afc3628317063227ac6d98e0f1d2a072c03292d109de49da4f5c2490e561ca4274866913d6297c0328b051365297e12484e90cd227ac040872b0e524c3c0428a5f0e96))) (q (ReplayFast.packedGroup 6 0x1ca49f2449785e60e9c0088013030e125c14a541d8e72392aa0dd1fb1d2950661d491bca6374c6c74584e51d2d505e3b580caa82b4a0472b541388e63942a08c3ff074e2beaa07d3e905da387aa06c0cb26521dac42d87cb27b6387c1598de4a817032c3b5885b0f96101419352eb8e561ca427384eb25d550261d38bd0a80f097420e54058e561ca427384eb1cae500e8fd8e50a803500417c82fb1c05500670c82f71cc54ffe2338e7aa5db4bb474a53fd88ce36aa9fdc7391c3d4fe62368e50a7ef19a45ea849f08370e8c1d4841a87070e0c8de52778cd22f5220ed2770475106e20d841d23794f4e395872909d213b49e948638cd2387a428c86310a21b929fac72b0e5a0f945d553f380c2093c01e8074a7e3494c3e753ef884211629f6c62b0d794fae71893b91bf14fa617982e91c654f9e8fd84b11d12108c2338e76a7cb190c35e53618cd23a526a7c039007634749b08d4ea7c7119c703421f8e561ca410f53e188fe399a9efc2fb1c614f769dd87330d7e1b4c3218e231c76371c72882f301ca4f6e1ff8326a7b30dfc72b53d7827206f29eac37f1c3d498e2779262a7a737348fd8dc6a7a31ce471853cf9c660e146bf53cd86020fd29e5c3df17654f2641487c2a4e71ca43968de11c36022493953c786061af29e2d3c51b714ee610293b8a78b0e9c71853c3840a0b823fac7eb0fe94f0604287290e5a0b2c155532ba656032a9dfc76d01951fee1d380cb0ff605fa957d2af024d4ef670d83a71c654eee0449394a7731ca4396808905920ab295ad2b503b14ede9298764a76b0e9c14753b38a42173c2db4b7f80da2dfa9d8cc7f0926309a9d7c081051d4eb61e383cd17654e56394872d27294eae43887e190c61f829d4c8470f814e9e18583f0a74b11b46da419584e206529d1c2912743024c9cfc7c310521da29cec0f305aa0d229cdc08501e60b544225399a55236929cbc1f10c314e561058305055d4e4e37486fd06e54e3e0e9840ca4bb0bfc11f4ac9a4ba0f9456453818b06056c2bc53538036012c0de8196a53f4a7c0ee534d87b2103292ecac907be4d941ec925d26a635bc9a6937782a610329b7c6cd0d714d4e99d934d8e5a1ca437486fd269a0dcc5a9534d8716065292ec37f15912dfe17f925695932dfc0ca86e90e561bf4396925d1b52021c564819902220dca92ec2490e5a4a5c95483f5061649749a98da4a4bb4aa437486fd267649349588373005e006c941822c96ff1ba437e837115930654374872b0de21ca41c9838b170e2e8439285a30b522dfc5c685210bba4dfc55ac5b7119f21c440ec86310390656374872b0dfa1ca4396925d119e065455a8ac9033204441c48373152d2b26394925d0e5a2a9c0ca8ab507ba0fbc6d44195832a1cb49a68ac91b520fd41c0830b1b3d2b26564872b0e524974467872d26dd4d36394872d24ba0f9455341958e5249740ca8a970dfa1ba41b98121269a2b229bac77301954d360a9934ca58336a497a8d82832b0d9456487290e5a497455388cf0e564b046b792b103320654017801b0222350c1b58d75045a078c55a83dd1b064d769549282a5832b2492e86e90de21ca40ad8725071a2bb2564c7290e5a49745538ac907b20f74960534d9ade4cec6a14ad9903220d443b480990c62022564c7290e5a497455386e90dfa2b2443888630fc22b641e583c7140a2a5c09c837295b31ca4396925d26b62a9a564c72b0e522b4c39f85cd0ba6177456c8ac9258b168430952c1881a2ad292ed2c524fa4b049a692f526ea360c9bb8dc30382018c719935d0e561ca43968199032a00bc0118031022206f49c08e1f24ba4e14731938f09d24e462588e56a71f0ba404092dca70b1ccc39480d70d724df607a86d8a4bb38cc70f82e9010203a49ae872b0e5212c472b937d061a380c6b181fd0c560a4435a87bd0d7e49729bece331c3e0ba4040937d1cc54e0697a8d830382018c39587290e5a4dec15780ab05ce0c242568e631cae020c9bec4e925b94dde9ae937526ee4bd46c180631c661cac394872d03320654958802f006204440cd8d291ab601f406f804101261d8c42e876d0f9a4df415782e7061212c41918e631cae1b142748e590196472c0e78e5ea6fb1ba437e87330e520b8458b837307122bda9bbce330e561ca439683f7081e06640ca92b1005e04440cd8d291ab601f406f804101261d8c42e87cd063e0b9c17482af1c3d4dd61ef840b26c947ce3dd91f3063d4d96394872d26c94dc63628beca6cb0f945d9534da4fa4b04205934ca6bb1ccc3948089010a0b84476534da4fa36949608da90e521cb49c792c107ca36a2960d27d25824d346d252c1a6ba1cac3968087258149f6962937d26ca36a41f2927ca6cb4bd4043872b0e5a4dc43948c1524fa0f746c186e90dfa1bc4394838107120e44701827306e24e1293ec6e90dfa1ca43968b07066a2ecc93e936525ea0f7c6c183810712380c5a9827306e14d961ef8da8a58b4df49629365270236a4394872d126a0ac437486fd07be2ecc19782ab1b464dd46ce837105722d4c9bb8d12a7031ba437887290e5a4e045d983910e462fba9c0c7290e5a24d43959370a58b4d94962939105624dec394872d08162ecc1ef8e331c3e101415b93811b854e469b292c50e521cb46d48da508164e3e1fd8bb2a7070a543df87bd10ae) (q (ReplayFast.packedGroup 6 0x12549c14e7780c2107431591d108fe39da660c4e50c6210723b9c7730b5e3a546fb807f0e521cb435c86cd1c9650f4717925f05d209bc07287290d7a18ac03084731d124f9470b81fd25a210743d9849510ae1efc14a47738b5e3a542d98cc31bee01fc03087291d3a039c26e877305ce0c0c186830f0612392c70b8e5f1c5e09540fe81c9083a032c315876d0d6a217435f87bd26520a5415a866b07051dce2d78e9d0e5a1dcc7178cc124bf0724a3c4cc18e521af431585af1d2a1374073807f00c211b474493e51c2e0bc40fe94068ee71ca435c87330e5a022415582af004a035c19f86d88b5f16bc3b980d30b62072c03f872b0e5233048fd84ad098211cc9f04e6b80c213ac9898e069c6f039406d8d229c0f01843d984671c0e38dc0fe8255047538862d88e210e953306184830d06060b9c0308e291c7a383c072825519821ac42398e7d23a211fc7354cc183fa1ca435a862b0bbe10722d7c773061e16bca1f846d1cb116be3b9830d06060b9c06985af0b62072c6fb807f0e561ca492f8cc123f612c4211938508da11e47335385a9023a02996c25508393306030872919823a3c71e8e0f01ce13840fe8255019610743b5876d0c56216c42e86b50f961ef435f8323052a0ad430e8382a4bf1dcc18480d50b624cb23b9c5b1039601fc03087290e5a508492f86b90d7a1afc366862b287a4d2472b8e291c7a0fc407282e904de0fdc19387cf0fa6215c41487b30ee64b440658e0f09d64f9473e53498e561ca49a4525f8e561ccc394925f01164e12a40c4671cdd497e39486b91bee50842d8872d1cae3a3c1f894812552497c30a8dcd124b17ec49254818e661b6292fd25f241951c69548e3ca84316c46fb872b0e52508435c86cd287a51c446f9349811612c4013947691bf1ca435c86cd287a520446f80d700da01bc9a448df9c7a1ccc39688dea8e316c4239874aa87b1ca43968089055e0094a1e54218e561ccc3949421011612b425886b9004e108ca3880d6a84350842d894531d1e11b473e93e5290b0e1470754838116009c25854218b6237dc39987290e5a01aca1086b90d9a50f4a3b8e291c7a520406b88df810a34cc17082b711bd520671e8e2907b21ccc39680ff01ea3734207947f9a660b84a3ec2b7282151de395872901165184256543d8e661ca4396808905560abc06b820528ed5086035872b0e661ca4a1082f3287a022c25684b101ae1ae4211947189b6517e07986d8a87b16c40e5807f00c21ca474780e709c2032c3b788570f661af4315846d1cfa4f94707825d25a150862d881cb00fe5084a3a932d8e96517c99654218e521cb47148089272a0abc0fb820528e137de0be9421287a03541878df71cbd50f6396943d28f30fd472f543d8e521cb41d38df71c5e009401082aea84305e40be807f00c25084a1e84f128f20b9c181830f0612505470f94051c66036c01c82b72656024aa3cd43d0e561ca435c9479011612b4258850d28f7009c06b5479a84216c4396946f87ea395aa1ed4210e561ccc394943d011612b4258842309b60234a37830f282a11b4a1f546f8e661ca4a1e808b0e564e1625684b10846136c01380d701e64e12a1ed4210b6251eaa10c5b10e561ca439683a7287a0094010802701aa0abca104df780fe1ccc394872d074e38bc044939506120aaca3a82af1c2e3a540fb820505ee37dc127946f28f23a72a37c0610e52039c26e946ea8f71cb49a58e56a8c3143406b543d8b6205f403f87330e521cb41d39461287a02249ca830905560abc0fb820528ea51c4a3cc6b901ae1b34a3bc0f505c951d639680890e520c2415780330e5612c2a38c0610e523a3c7078ded01ce138417b824f28df1af4315841ca8c30e9c2d8817902fa01fc030872b0e52112c275932d28be13c407f94731c52518404584ad01b600e406b84b3012a0b9c995545f8b621cac399872928de022c25684b10846136c078846d01ae0c24715532d89d6112c2d8807f00c21cac394947109e251cc7148dbf28c2022c25680e3007212cc99682e705da517c35c54738df21bc43948089272a0c249a354718b621cac39987290e5a51bc04584ad096200cc21184db011a11b4a308309055d51be2368e8ea8db15440a6546b88fe393aa34d3bb28ad519e39486b927ca38ec3668e80a8cb3ac42ad8d98a8c735049408ea0a8ab515474b54159cbe396469485b1282951867178d1f1c5616c49408e28a8bf386c3668e2aa8bb3a2c6e3931b09c6067c961545b9b06363ca2cc49728554d8639c9360a8af509c70f54558e723a52a18c3a70cd216c42d98293052a330c1eb9430a8a7365c2d88d8ea8a33ac42d89260a89f3a2c39c8e88a89b36642748d8ea8974eec71193e528895126a2482f305ea39449f28e62a8934eec70f8e2327ca4f7aa23c55108b151163a584e91c6150ee9ef943aa7ab4f546bd54438e521ae49f286cd1d12138474052618e561ca493054418e521ae49f286cd090a3a02a1fc72b0e52394472f91fb0b62395aa1ec74b0b6238baa1dce1f05ea398aa1cc4670846393aa1bc55b02993a6e0b08e9aa84f509c7185435896612b2a19c061029950c610081ff237950be0ca942da6ae36e2a15c669093d50a639c8e96a84f1ce471753df85e64f7a710c4671c4150962a8942382120532a10c4b11c51507e1eb91bca7cb) (ReplayFast.packedGroup 6 0x3a0265fc0890e561ccc394872d05560abc158802503ee08141728cbf0be617bc06b943d0ac603c430c4cbf8ede215c3d9876b10b61f2c3d382fb00c232fc71d8de904aa00f410d823b063e0d541e68e769a330bec03f81c900c2032c3b788570f661dac42d8757089634647078ea51c7a095411d800500e9346603f872b1a3217bc238846d1c0f38543048e109a33106403080cb0ede215c3f8872b29111246044807f00c2032c1fc87290e5a0bf49dc85e105560abc158802503ee34646f684911cf937b639585f30bde035c2b1810101fa1862248c76d10ba1d143b5885b0ec201fc0308de91a5e00f42484d1980fe0184065876d10ba1d143b5885b0ec2346401e8ded1c1e347420c8e069bdb018431b824f083934663b6885d0e8a1dac42d876100fe01846f68d19083200e4703ce070125522e17d807f03920184065876f10ae1fc47148dfb2916388c97984aea91701843958419291318dca43c4550aa217caa31c3f927da38c404493951c32518ca40ce8b25e651be1c28d98a8c71cac238846d1d563a84a1cc6090bdd4fae3b5885b0eae38c404493951c324fcc9f553eda7da4d069dd830d27ca4d029f6d3c128424fb4a1c9431a82a51cc711541588961394a0a542185da0bdc6ff53eda782072403f80610e52032c3b788570fe21ecca1094391c4650c418493eca8734bcc6fb94358e661ca418486b9287a1b62a18c0610e521cb47048e231c76022418482af04aa07dc11d54218e5617cc2a885ef00c21ca4a10841908aa18ac238846d0d7a0c24716ce2b0c1238b2a10c44b282b51cc71453c18e5617cc2f786f90de21ca418186b90d7a1b34326806f25e6158c30c80fd01ae02246fbcdfb095f0e146bd43f9895e0fe42d7c7290e5637da1fcc5af095e3ac403f87290e5a3a541fc80d901c6039406d8dd51c9634f495480851cbe17847178669074e24c49e093e785fe035a9e0c0e51c96036c69e85e11c5e02ec7588e1703fa0a543df88570f6618bc05d806100e64b4292fce171d621be437887290e5a3a243288e6b8c6e2fa22f0c2fd27810fe62d784af1d623a54274872d07f2397c9858e2f0cd217849598e168bc316bc2578eb1261638bc03f81730e521cb49528e4b000e09543a185e1154d0fe62d784af1d6213a403f806103920bec065876d10ba1e243de83f9277638bc33483a72862388614a800f02fd0fe62d784af1d6213a403f81c900c20bec065876d10ba1ef470b83f91c5e19a41d381fd05290fe62578e170b5e3ac4274807f0392018417d80cb0b663884725825507061afc3628e9d287a034428a84b307f118ce33391bc87f313a4065876d10ba1fe434d869d0936004c20e438381120bec065876b10b61f2c66187290e5a0c9c99483f905620ab40fb841d0c660e0a710c0890eda21743a2876b10b61d84257807f00c21ca439682fd27820aac1578d3d056207dc01c8491a706024c2488e0782ee0052257c5af24be38842578e071cd6036c07392ab282939ae71085af24be12bc7038e6305ea022c93181cb00fe0184395872901961dac42d87611cd64aac719943f08da4d24a0a4e6b8b5e498c03f81cb1c42497c2578e071cc60bd403080cb0ed6216c3ce872d05fe4ffca4594869c0f072c03f8e0705fe51bc70382ff27cd381e7038e6b27cf1ce493182f300c2032c3b5885b0ec21ca439591fb1d163934236808b0e561ca4a319349856e50d49c14e6b8e7250e2257d25f0b5e12bc9a48e6b01ca036c073941506025082735c5af24be388425793491cc6022c39587290962108c17391fb24c6072c03f93e70602523c73593e38c6e4f8a9f3d481287d4d26045872b0e5212c421191fb27cd381e06d80e70e72518a257d25f095e381c07180e501b6039ca0a942127fe4aa46e84e079c4216bc2578e6305ea1ca4395925f23f6498c0e5807f00c2032c3b78857291a523c17a808b0e561ca42e9846d2912471c9a484ad0962009c06b8e070a161a8c34e8c98a91f398c7288e09262638eaa46c5af24c601fc0e58e21095e398c17a806101961dac42d879d24be4ffca44948b8e521cac8fd872d0ba611b472883f125520fdc0ef8dc6a7ff022c395872927fd5226396948787ea3962257c5af24be38840e5807f074e1ce4257547b884651e607984da895f12bc06d80e728c512be70c81fd05e61ca439591fb0116498c03080cb0eda21743de828f287239349c282b70846350426384aea8731ca439591fb1d16022c2368ea127ff0404a3d84b09c434ffc92f808b0e561ca47109479060e12c4a1c943ea903119c72754799c42497c045872b0e521cb4a3bc2af006612c2a38c7290d361a74990817914dd398e0048e629c43497c045872b0e5212c42118e20a8df039407394219c6e4a0472053ff8b5e1ca4395925f23f6022c258842327cf1ce49c2d3ff1d154e0e01c8096a4bf16c42d79263039601fc74b938524be38a49f38e5706160c049f09382a7cf16c42d79428a4bf4e142d785b124bd4f8607180e528e237329c2c5af0b621cb4a14946ea707383c71e931384aa1d0a92fce97060e1ce472b4e778c6646f23b9c37d1c1d16be39587290b5e1dcc6fbc08b27cd3306045872b0e5212c401394770d711dce2d78df700fe01843948e950ee60b9c181830d061e0c247258e171cbe38bc07281fd04aa07246608e891cee)))) (q (q (ReplayFast.packedGroup 6 0x1cac3948e511c6647ec5df940f270e524a94bc7430e5a0bfc1fa831108e61d0c24282ff28ce39dc0bb938729311d0e24284730e560fe42e69345292a526c3a191cb252d527e3ce81dea93b0424a19474380fe1cac3948e111c823a04748825523f6071c74784e90e864af4715549ba54a52569a2869908e605dc39587291ca252548fd9386a68b121439583f90bde17cc0bb8e6329364d14a488b439cc60c3c39683f10e562d0a9a2c3f902ee1cac2f985ef090a526c23985f50aa201fc3948e031ca238cca4291fb25e650d49a281bf1cae360c70f9493092a04240fe94330efa1e0c42d88470f3a1f040ed81790529526e39484910606518c2b186b90d9a1862a4cd4492925525e2d0857ea92b5004a49c47307f21cac2f9855102ee01fc0308e5125e6360c08481c725af032c96b814ca9231ccc394830f269d52163958e592396370aa3cc72d037e0fd46e154718b421862a31c72b23964aa472c4e078e5617bc7038413083232cca2ec72b0e5249fa703c4ed0e5617cc2a885ef00c2115423886371c0d2bae35f869d17d52b9e57386a315d52fb65f5869d17d92fae396932117d5501e17782f91bfd05de1fc872b02ee036407180e501b6039c9939395010a11cc9f394072396371c6de9441a5e60e146b854078b9a3a441c28e10a7cf01b49f353958e5634dc8e58d16a64f1cac6e091cb1c8139ce3958e15239636fc2f08d169c2b34dc2f08e2a893738c42f08d4089231be437887291c2912363c487bd0ff2126a0bbc3f90e561ca424883a7091a122c04591fb095a17bc0bb8e73264e39dc9f2939527c61a9c93053e58e661ca427884e324c24cc6186934ea64f022c395872907f212c421191fb1cce17bc013828702e61ccc3969327266238ec23c92c31d02023415b91cb05c2371c0dc819f14114c9e394808b0e5612b48fd848b02e61be4378872d24c2194427192c31d0202348e5850928ba06e4a388a309ce705dc1fc848d09be1c86045872b0e5212c421187210bdd39be304847108ce39ca0bbc72b07f212342f7808b0e5212c421184ad096647ec24882f3039201fc03080cb0ed61dbc42d88570ec21e047378e67007e05dca448e771c7611e496182b7012d39de045872b0e5212c42118027095a1ccc17f93ff28f2035a0bbc48d01161cac39483f90962108c8fd85ef082617cc24882f300fe072403080cb0ed6216c7378e67007e1db442e87450ec207f41c280151b1605dc2b3932709063a12737c46d0e4311c42338e730c1239ba246c491074e07241fc807f00c21cac39085f30bde15442fa92f1091a39f403792f31b1e04240a6877d0f02216c42b879d0f1605fc4988bbf1d2e138c74791cb1b9a077c0cf83ff1a6638f404282ff1bd92efe18693e4926352146c7448d87f2124439092f10e5617bc2fa83a705e6072403f87290e5a13a426e848d092a2efc49889351cee4e545e08ea10efa1e0c8e585090a16216c4238dd917da035c3ce87c105fe077c14983171c994e56186946706224e5273bc7290e5a24d4498872b0bde501c9988e77284b0e1470c540787b21ca439683df176607c420753e387b21cac394872d1d0238ec8e58dc7081e4f761ff8bb2a72b1ccc39486b9268f142436c53318df21bc439483030d7a37b432652f18e5617bc2728cb28e43124417981c907f201fc030872b01961db43b7885d10ae1e243de87f90f0211cc390849b1cfa4bcca128d8e8e4311cc24882f300fe072403080cb0ede215c3c0876b10b61f2c1ec83f917824774a44872129214776394830d27ca1ae435e8bbd1c764d4413793dc97831cac2f9855100c2508c73b4bbd85fe5102390c72b07f217bc2fa849105e601fc0e4806101961dbc42b87810eda21743de876b10b620141d385cd0dd21bc4394872d291207f414a8493070a39dc65b86b50d7e477474886090a121c845de865717813a469788d90996f018465b4e779d164bcc6cc4e2d80c21ca435e8cb78c56501a659c47108da3a443048e8e89370e9c17981c900fe1ca439685b3092e19a424d8295126a0a4c259800f03f608040ff82b102fe066c1eb8091237a32cc65b80550169385618193469c1318242388eaa892307241fc807f0e561ca439684910916022c8fd84ad096212cc01984231c5a32fc9ca9475055e0ab417e82b11cee49847048e3b1cce138c12a803f25864cc470a4e778e521cac8fd84ed270938b639585f30aa2022c39484b10846104c01991fb07b201843968cbf272a51d4157940105fa032c3b788570fe24e147168e771c1138b603093e308a932fe2458cbf0e9512461fc93ed28c61244276931b288a4bcc0449395289a34661c28b2c8923518c17d81c907f201fc030872b01961dbc42b878109224eec68c8e2325e650946bd4d19a77632fe39585ef08e211b47164491a8c60bec03f81c900c2032c3b788570f020fe4a4584911a32522465f94919cfa4bcca47c3851b1d32fe1fc81c905f601fc03080cb0ede215c3c094890b6632faa44c0610e5638249798d79284b50942f94cbf81120bec03080cb0ed6216c3e583d90e521cb465f80d51cee4bcc9e782552912523615682b107be0c7aa44c76f10ae1ecc030803303ee08ec315845a9cef02243b5885b0f961d5c394872d1c76095470a82b1055a08149f98de89c2b0bec395831f06460ffc3628dc72396) (q (ReplayFast.packedGroup 6 0x42c03f806105da032c3b5885b0f9650d43a58dfb04aa3914930c6bf07be0c9a722c07f00c2032c3b6885d0ff205dc39486b90d6a034465b851500264a3a6eec1c9037e521463c49eb9a3a27ac6ee4d55893212cc28a4b2b88361214394872d1c2238ac72c82f701120c2415581c90cd70ac4998441b890a042c0bb872b0e52390420d866b1c9a4aac0038dff16564bdc65d8e1b0cd209645694cbb860e50f2595d2ab1bfe001c726872b0df21bc439987290e5a112c31b8651190e2f4c568824f19760a1c334828b1c7a2cac94082e09977386c18392728cd74d5420dc10b02ee01fc0308e330392106c72682fb01961db442e87890f7a1fe43358e3b25ee32ec9dd94591c3532ee7198e4d24c237fa335c10b1c66072403f80610836393417d80cb0ede215c3f8876d10ba1fe42428e410e5619ac9dd8d5508e216bca1c8e448cd739347038e848837121420d830d08e6519a20dc10b1c66072465d817700fe018439587290e5a50846ff80cb0eda21743c487bd08364bdca1a8e1b277a19aa20dc10b1c6607240bb807f089651cc9de818708e2041c084841aa5ef1cac39492f6a72b15aca37536f8e72385a998c07f00c249de12a83df24d54986a0e872b0be615cc9e751dd8d36321a742ce33283a393273bc7330e524cc25ebc69b17ad39be3958729191a1a8c6444d559c661ce47264bc1a802501c004441b9afe39140ab8d54821705dc39587290622042c03693bb05fe106c5e08e6f2896519c73b8e6309d2382408080d70d4e26e273bd26302ee1cac3968bbd074e38b44908dec9cdf2f0417f844b09ca38249ff84972635382673b8e8e9783137c27184dd24c22efc73b8e7c8837042c17f841b17820724a3c92a928c631e25e0c10b05fe1cb41fa84730836042c17f93bb00da0c440bb807f00c2519ca2480cb0ede215c3c08cbd178238247374cbd9cb2398c08093ff197a035a704c72b0e5a3822737d3fb1c61399e39c8bbc9c130e9c490873901ae0404750441b82160bfc395841b0392071ca3c92a918f2360c2f9857327f1106e08582ff0e5a0fd420d47438bf6269a20dc10b05fe01b40bb807f00c21cac394846d2892032c3b5876f10b6215c3e5878108361d0c5e08e631cbe39448fd8ded197b218c72b4bc185fe4eec03681770e561ca43968bbd0be62f0473b8cbd074e2f5449086691bda39f265ec55100c2388c2b994231af52ef639587290e5a3a247178eb123f60e9c93b8e948e872efc8ee8e88883701fc030810b05fe11b4a2480cb0eda21743fc93bb02ee1cac394872d177a1d0c65e8e1f1cc639448fd841b1cad2ef65de810a8b5f05dc03f8eb11c5e16bc68c8e948e87042c17f93bb00da05dc0b9872b0e5a1d0c07e80d712421ce49e247438b9a1ce43a14965896a259268cc41928552f36395872d17a217545e6441b8cd2502420d8bd498f307240e58e5e851b13c40e985fb0c2a0a321f3cdc305e636fa146c72b0e521cb45e88c79051a0f9c70f410b8e5a4f340bb872b0e5212140858e590202346424b93871362500a68cc48502163964080817700fe01843958d191cbe52140df84970be650044d88551019639443b792f310ae360c3c0949c9a3312140858e59020232f40bb807f00c21cac394872d0396125ca008e6301961db442e87f91362394403791fb1cae218c06b82fd27ee387a431c72b0e52022443189b89363398c701872b0df21bc4394872d089618dc32889af1362321c5e980d70d360bf46448e1f065a0a2c59544978e520c0c9b7410b890a05dc39587290392042c24b85ef294217d47048e2d23f64bcca2683df1a321cac7508bc123961df46ec885b293d38b639585ef26363a048e386091cce11f47424e098e5617bc22584ed26363a846f4d1c71cdd125e3958729092e498c75884ed09d2506ca2744978e561ca424883030d7247ec3668e9d09ce3a3a085c1c9090a05dc03f806102165284a0080cb0ede215c3f88781092e381ca44810b090a072403f806102ee5284a0080cb0ede215c3f88781092e381c3b5885b0f3a1d5c39585ef0bea17341c28e91239637a49798d7107be077a6f4cdc703b64fcc0cd819f1bd24e6c69744978e5617bc7508e091781042e0e4848500fe38b49ca81c900fe01842428e2d2802032c0bb872b0e521cb4085844b23f6125c9f583a726c22f529f5c06f198b1ce474e8e2f0c6b0404a524497839201fc03080cb0eda21743fc87bd0f1205dc395872d1d424fac9308101074e07f424b84991242060c14784b30122066c15880b31a81042ea0081770e561be437887290e5a1944a27810b0c6e26bc6438bd3074e1ce434d8e2f29323222085c76d10ba1ef43c481c902ee01fc395872d198a4fac1d381fd0306061c1478bd3021a042c1eb8635237938b6394849106061ae403786cd292a384471582f703fa38b2335c1fd17aa060c0c3828f0cd60434085941ea94f21743fc54a581120bf406b54a3811612b2a50c72b0e5a1244181806f1bda4f04a4dc3a71241526617e94958e521cb404482ab29270cfc06b5409a856126470f84b50bc234a29cace170e7238629a2cdfb0bc234723a1c4f10c2a05dc395872d1d6237649f585fb28110fe669485e11c3d05de1fc81770e86036407180e501b6039ca429327272a0c0494bc08525191d0e3a192ab252e1d0c9dd847302ee) (ReplayFast.packedGroup 6 0x106e20b810b02ee1cac394872d0836123c9318499093a19ac1d38bd50d4e3ac48e5840f1bb20ffc5d5466b882e123c93184850e561ca49c38e631cbe47ec2768e2c891f106c20b8b050cd601b45df830d1982123c72884e51cad123e39486b9198205dc395872d074e237c5ea8921091e035c2868bb88cd719ac20d8417018e0324030872b0e422caca028e031cbe394412a85f30ae615446c1810928661df43c1885b108e1d5c3da807525a200fc3158c88965705dc0858b25881627aa390cb050cd6106c20b872b09ca13ac3908e5f1cae37a42f74721882e13ac2728485021605dc1d38b250e424bc2592c2870e561ccc3968e9525020b8469e82b715fd2c1620b848502161cac3948e591cee38445828e8123f63a3c27383851d212c1620b848509ca13ac74787211d3919ae0858e33090a390420b81770e5619ac97b84e71c962b468e5840f13d70f7c9fa466b882e121408584e509d638f43908e4a8837105c242810b02ee1cac394841b24c6126424e874709da13a43a591cb1c5a103c9e991fb0cd6395a3a5c72b0e524bb23a3c72b1cc63ac48e5840f1bb219ae1ff93f4893b105c93184850e561ca47508e9d09da13a471691fb1d1d126697c8e4c8837105c08594351c3e106c3a5848b09ce4fb4717441b89d6505465f8e2e882f042c0bb841b082e126400492ab000e2f0424e826b0b5f0184038872b0df21bc4394872d153e2b4c351828b0cd21a6c5688b2523f6194224ec10b082e12649558bc1000e002420d848502ee01fc0b980610e561be43788729093a32ec6fd825515a61a8c34d8ad10ca2112c3a58b05259e032c3a39328893b4c2c7154499a6aa105e20d8485021605dc03f80610e561ca46ee84172776503c065876d10ba1e243de87f9093219ac2d789eb1cb2398c72891fb1cae218c334942b093a004400984b303020a440cd82b1056e34a407a80b293d7503c6ee807f0e561ca439683a717aa24840c3818313d6003c083810903360a3c15882b705664b0c595945b0e7219a45de92f31cf916be3358499090a377403f80610836042c20b93bb281e032c3b6885d0ff21dac42d876102ee1cac39485af1cb2398c68c8e5701164a049a48d288b5f19ac24c84851bba01fc030841b0216105c9dd940f01961dbc42b87f10eda21743fc87bd0f1205dc39587290e5a0e9c5ea8921030e060c008800f020e066c14782b1056e0acc4f58b2b0e721a8ca4385ae965735b46a08df900b235524f5c72d0e561ca45ea87330daa2f5c750466b893212146ee807f00c2106c08584172776503c065876b10b61f2c0bb8e311c3e503c395872908160fec135930f181512662428ddd00fe018420d810b082e4eeca0780cb0eda21743de8789268212645df941289330c34036810b02ee01fc395872d074e24840c3800f051e0adc73b80d701ea2efc2398d2e882f12146ee841b02ee01fc030872b0e5227aca0080cb0ed61db43b7885b10ba215c3ab87890f7a1fe43d98b2b093219ac7288e031cc647ec12a8e5725a250ac315841719134744727466b82ee1214a008ddd00fe1cac394872d074e2f540c3800f051e0adc961866b1b0e3862335c4851bba01fc0bb83a7030e000c030825500e9126659584851bba01fc03089eb2802032c3b88847104e1db442e87f90836042c0bb872b0e5219ac72c8e511c06387c03791fb287a095472b80d1191247447278417093211f4259845d1cb6144c2a885630bea179c72f4c898112032c3b6885d0ff21ca4396862b083a07dc00982ad09320ac425993290d7e1452335cb2b090a377403f806113d65004065876f10ae1e043358e1929124dba335cb2b090a377403f806113d65004065876b10b61f2c20d817704aa381c3358c8901aa18ac733872b0e521cb4351869d17aa0f741934e679d16474473d847d08ba4e547554e07965627ac0bb8e310e96122ca458e6699130224065876b10b61f2c394872d083a07dca46466b8112106c394872d0cd52cae2428ddd00fe01844f5940101961dbc42b87b30eda21743de87890836042c0bb844b1656322470383a71c06398c12a863725a1381e37886f90ca205dc03f872b0e521cb45ea8921030e060c5e9800f020e066c351828f1ada4e1415882b700b635046aac0f50159322637889eb0df2112c3289401090a377420d817700fe018439587290e5a32247018e1f1cc609540448637190e10740fb869b055a0ac49944c89890a27ac6ee807f00c25004065876f10ae1fc46448e191c0e4dba644c177021612144f58b2b0de21be422586511bba01fc030940101961dac42d87cb08360954644943d01a2498437886f9089619440bb872b0e52355431b91dd1cdd35560bb810b090a2cac225807f00c2032c3b6885d0ff21cac9c291c71d2e10646aa4c898e561cb4718863707ca2f4a335c66b05552cae37886f90896194439587330e52384436a8ea10c6e477464449eb890a3774085807f08e62cac9f4928f13d6394470181fd196e4744a3549eb80fe0184065876d10ba1ef43c4841b02ee1cac39683a71242061c0c1800f03360a3c15882b7056627ac939c06101961dac42d87cb0e520954939528f890a377403f806102162cac9f480cb0ed6216c3e5841b0e52384472c825503fa49ce65b92610d692cae0858b2b1c8b50d470f4b2b965612146ee84730836))) (q (ReplayFast.packedGroup 6 0x24c68e8075059e4cfa3c1c08300c20ac493b47219afe0e146ff44afa5ea1c844d7441b80e636e452f8da51b6636b46cf808309d2106c0e6810b25e635ba20dc0e500e60184065876b10b61d5c5a6825501ca01cc20d810f248a351220dc06f011201cc03093f300ea367401b803f040a00d42108daa83ab087c0bb8073032a07549dd8a5f25ea12c44b28a5f0e564f7c225931b083612bc65985ee895f1cac39680870332040c97a93df00e606540308083095a032c3b788570f0251b42f9441b94be1cac39680870332040c97a844b263601cc0ca80610836020c065876f10ae1e0425684af0cd251940a644af80c250dc71744ad923a366220dc0611c52363c74a80810ab64b5a1fcce3d1c3619a472641d588960fe497a89b507f21cac37892f508961bec20d821f280205dc1fc808725ea12c4395872d0332040c225931b00c21e0c065876f10ae1e040ea821f02ee50041fc92f50f0612c4225931b095a4f3c9bd82b1095d1e0e37d86f10896160c37c865101063a5c6c78e951d4a156c4cd44af84aa112c37886f90ca20184569926b265218dc1ed9320895b0fe4258844b26360184256942715a638f404081fd1d4a4cb21fcc07326e5087e0bb80730e561cb4239821f00da39dc1868bbf1b5a021c94c819901ae0444582421f88e605dc039872b16564bd410f81cd03a2070c08589b51ae217cc2b191cb1b2a120c748421f82ee11cc595808725ea4a64258872b0e5a06640118111177a0c24081942100c2087c2f98551095e37ec6bc8e0f010205343be878310b6211c3ab877107f2032a257c72b02ee11cc595808725ea1cb40cc8023006212bc22d8c86895f1cac10f817708e62cac04392f5253212c43968199004604445de8309284201843158bc104aa12bc968808103fa1edc65b88290ebe523c1fcc17700e6065439584dd092a2b441fc421f82ee11cc5958087253212c4395872d0332008c0888bbd061250840308bd71bfe37ec6a78e170102087c065876b04de4a525ebc17708e62cac04392f5253212c4395872d0332008c0888bbd061200c4a1084af190e116c5eb948e990f0e146c54bd783fa020465b84e7070a365a5e0c177279d2ef639987290d72035c58286d896575084039872b1b6636b46cf8b2b0be615cc5a6c3851add2cae03994351b4607f40418da501ca042c6db92eb24e52c1607f80f5037926d6039872b0de21bec0e681c3021635c42f985ef0cd7182c2bf44b181c6039497d8e36895b1064272808328421cac39680870332040c97a806101961dac3b6876f10b6217442b87570e8a1e0424e84ad03ab35e40ea814c895b1cac39680870332044408192f500c207f400a803b070a350a24ec72b0e5a021c0cc81111c3635449228dfa883717cca4b85ee882f4fa4a078e1a87f3105c7088d67248a39020bbc073032a1cac394872d08360fe46d48e63010e066401881770cd24e420bbc3f902ee0bf470f43f988361cac3998729093a4eec17f83f9136a297c278808b095a12c4a3d93e6893b01cc39587290e5a19ac24e808b23f612c46d6803103311276335841b00e6065424e92f507f20bf44d78b050cd224c2582ce290e434bd403981950cd237da24ec0731b5a36e452f806f01120bf46f6849c8cd701cc39587290cd6022c2588031084649349fe466b8e5619ac2f985510bde112c20d94010de21bec39092f5292d1c86225931b00e601846dc8d9f1b66297c31b8419277211546ce87f303f2093c41487b7047519ae20d80730e561ca4390808b096200c4926866a8e43106c03981950e420fe417e942726c22b4e97a89ae87f31cac39683f894bf01cca1749b580e606546da8db927fe4d5a3a5c7390e9526bea128d9892cb07346cc8d8f123b19a46bd48df9c6218dc6fd472180e619ae6dc849d8e7236da24dc72b0e66021c042808b1a26135c4b28db2891f0bdc6fd441b892e0c0c039872b0e5a12146da83f9810e4a640cc802302220fe406b441780e6038c06d80e71ba234dc9588db487f303cc07e81bc82ef01cc39587290e5a36a470f8087260e0662085c1cd03a2365c97a8db680e71cac39481770216036407280e707f2105c71b8e41010a4a049f0841b0012001c65d8e1b0cd201cc569441b861e4a3220bc3f90216036c07180d906024aa494b8d1687f3042c07380e501c6105c24d81770216039c20b83f900da0bfc24e8cbc87f30fe40bb810b01ca036c0738417091e036439586f90de21ca424e8d291cc602149408e570cd226d406b841b15a60cc4646869d14bd16be7018e630e561be437887290ca2394431b8c86893b1cac08580d90e5a05dc1fc83a71242247406b841b0b5e2a7a1fcc10b01ca039c20b80e307f2126e9938e8487f3042c06d80e7082e038c73983f928d2042c06d934501c6039c7398417093605dc24e93eb289d16be19789ea893b1cac37c86f1089618dc32889af1989123e39586f90de21ca43968e411cb23a8470a83a717aa19a43518e8f17a647ec7048650882f105c24b810b01ca05dc5928e32882f042c07380db01ca038c0bb86e90e561bf4378872d1c8239646e88e15074e105c20d8a9f04e637c41b88723169a2f641b5871f1d36359a20dc0730215105e72c837d1c21042e0bb810b082e032420d848f00124aac0038499093a13b45968cbb288a09542d7448fa6aa) (q (ReplayFast.packedGroup 6 0x1cac39694531b22343c25a83e51771087e0038cf702fb001c66f8cfb19b6332417b8043096a0384085d32b012d01ce37c86f10e521cb4039810b095e07240e38c791cae380c70f8e631b064bcc33486511ca216bc31b817d17d1042e2468da9039a042c10f8d6e891b07240e38c791b06087e979849080e701cc0ea821e8837001c674844b00de1cac394943f00f20134025931d1a9229821d2c24900f107561be81d4846f16c4a2983851c2d087e9c58e0283ab0dfc6bc4177874a0e842d9863280e705dc10f84af046e05640bb821f095e106c979844b046e03e403580730e561ca42468e571b8650fc73188630cd2035c94e81d514c2067c694448da5e6112c25792d309361d2c1d392f301f201ac39587290e5a13a4334892f17aa24d42d8848d01ae375442e876d019603740ea8d3c89370e9c979844b01f201ac395872d1bb2514449080d7253a0754514819f1a81123e2478eb088371bc437c8651046e03e4394872d0836395c7018e511cc626c431b86690935106e37886f90ca201ac39683a70836383c73e8e970c6e2fac496920d07be2ec220dc3a70de21be4328872b0e521cb420d85f30ace12c43348be90c5e4c62258ce8b08de3aaa20dc3a7083619a439c925e88371bc437c86511d163ac42d8841a891f18542478ea0895f50b4564449d86fa386224dcbe902f24a74537448f8e561cb41d3873917a217ec6ec441b8e561cb41d3873917a618c470c4237800e1cac37c86f10e521cb466f8ce919ee341c1d3866917aa474c97986511cd633c210fc17700d6001c181821f01fa124406b92f302b2334c003872b0e5a474ca4d8ce8843f125c181806b000e1ccc10f8ac91b66334c6da8d9b01f2124406b92f3010a126c30a8db709ae124c2fd8968843f125c181817700e64b4c39484910d7a4bcc315821f1c2e3a546ea8e9d00ca07f426e825b01d6107210fc49725e61854225830300d6001c396821f23a650fc2d880f9074e3a3c6e6892501ad087e24b92f30c2a0c0c03580070e56087c1d38ce91cb2370c07c85fb134e035a10fc497060601ac003872b0e5a24845e88bcd01ae15ac07c8cff0bee33ea0cace5901d6370a0bbc00719c2056471481771c6213a46fd8065000e338407c806b00e64b4c6df81950196037468f808501ae075602580f900d64a7403c83292645065671884e91bf60194395876f10ae1fc4a2b92f30be6388c2a8841911be11520bbc00719c2056424b8e2b0606001c67080f91b4638a470f806b0e5636fc9e080d70c2a38bc2d8874280e701cc17982f11c0501ce2478e1e801327ac3b985b106fa385a003c72d02ee4acc39587290e5a087c0459279043e022c0bb80730e561ca439680071b460c1ca3b400783aa01cc6d28d9f04aa1ca4395821f23f636b42458177032a1be4378841b0012001c3289315154a2a0c94192812749087e0bb872b0e521cb411b8087033200bc97e872b0e5a08dc0438199003600bc97a81d502ee01cc0ca841b0012001c1fc84af25624a0c92a92c9045a0d9410f8669056e34ca10fc72b0e5a021c0cc81032532066c99d81d5043e02e46a8849d00764aba257c21f00e6065499b86692671106e9aa8176846f05dc396924302ee1cb411b421f843e05dc39692b302ee106c25792a5096112be07280e302ee01cc9cc8d9a883705dc396841b05ce0fd220dc4af02ee01cc0ca841b0d4e002220dc72b0e5a106c043819900464a640bb933b03aa0c3c06b8b05292112be0bb84af060e1c8404080831c511c86039819503aa05dc20d84af060e0c3c1fc800900c2032c3b5885b0eae127433493131c1d12be39683f502ed106e0ea817707b201cc6d28db31b3e106c27384e909ba36dc5a18db4883709540398db3010605dc39692bd046f4d2c52f41d5a54a05de039872b0e521cb40ea8da9010e0664018939100e607549608da90e561cb40438199004600bc0bb84b126c6065404182371c064eec70f84170cd2398c18684990836073c0e08e5f1b86472c73b441b80c2106c065449989ca2efc728441b80c21dac42d8757256e01d211bc08300e607549608da90e561cb404381990222356c94c819b02ee12c49b18e33248a1d6442e8763046e073c0e08e5f1b8652149588d29096a025211bc17703aa38cc03992c11b521cac3968087033204446ad84b1248a1d5c42d877d0ed60bac041810300c2032c0a684e70aa217cc72f41d583aa087e394872b23f601cca2e8031084649346d584671b5907560398195043e08dc9dd8a5f25ea259410f82372776297c395872d010e06640888103006205dc25892f527be07540308071083639f46c78e290102126406593e524c63a3c2578e94893301b4030876f10ae1e0424c441b843e08dc9dd8a5f0e561cb404381990222040c018817709624bd4039819507f24f7c0ea806100e2020c20d80cb2636139c27484dd1d623a84257c5f32396158c0b4441b80e606549dd84ad00da01843b788570f02106c3348e230933511c0a6441b8ed6216c3ab80611ada00ec1378074846f075410f817700e61caca00841b25ea4a6424c81cd0386042c11b8d70893305dc10f81d52802106c97a8931043e50040bb81d5083601cc0ca84af0e42126427384e9092a13743a38ea08e434dec15880832532066c25892f500c2032c3b5885b0ec21d5c39087831a9e) (ReplayFast.packedGroup 6 0xe9ca14800719ee3a546e6872b0de21cb437d8497177e185474785fb17a217745e7857902ba160a0bec009277605f420683e71baa38bc1d383fd07050f9e9e883a70e720e0c1fe8dd8846f1d3414a417d98f2002417f93bb25a61ba439586f10e5a125c0be80f9177e08dc24e83e704ee10341a482b10e461c842d980eb1b7e37541d385b117b22eac1cd8a9e8e431cac3968dd11d3a38ac2d883a707fa2eaa2d9c0cb0eda21743de87890b6611ac74445b38b6216cc2358e228b670e9c9da800f030d0f9e17983e71c5e38ac2d8828c893b0bfc2729442846f185439680671c463a247408dc7074e17ec491417d800e33841d3817c82ef02248dd400980124dcc6d4400982ee0024701800719d20e040ac8d82801305dc70180091c660bac0328e5700fe1cac6e181bf01d208dc9c380cb0ed6216c3ce849d080a1d1a24ece571cbe16c47318e330df21bc439986d30c921b0c73742379c66370c07481bf081e380c175806500fe101412987851cbe1c8411b80cb09ca394424e81fd1c8912760038ce91cb203ec1758065093a1afc2d9423781d20bac394876b10b61f2c19386bf046e1ae41848e1e8e4338cc6e180e90e421dac42d87cb0d8e0c9a3c2c07f0e561ca439684e70b6249ac4a38bab18160ac414591bb1c3d1dce18486bc8b6703a40df800719d21cac2f785f325e617d42a88d83021205343be885b0f3a1f2c0ed83230336067c15893231a5112760df80650e561ca435a862b0be64bcc11d85511b061edc08488290f0a053211bc76f10ae1ecc3b5885b0f3a03a40df872b0e8e0bac03287290d7e0c6c35a862b25a105de11b80090e661cac0bb85b323961b54205849d12ca0fec3b9872d07ca2ed23b9c69b26c91236394872d074e1232350c0070e521cb46708cfb074e19a49b845b3846e1dcca2a449b800e126a258c24b24d50e0e39587290e5a2eac5d985b10cd23ac20bbc009081e08dca1081c900fe001c395817719ee383c71e8e971b9a01941ff80e928523a541c1808d0bde12c43d188470ee21f44065926d0d4209249ed43839c7a3734074807f0e561ca469981b9033e28fc2f786a70bea4a7a0bbc009081e08dc46f8965070616cc1fd8dbd2882376465a8dbd0e561be437887290e5a19446e3863718122ec40bb8c1a8b6750840e4807f0e560ffc07485b31c322cb42f784b10f46211c3b880cb00c64bfc9798d788b6703a41ff81c900fe1cac03285b309d2218c0654747896217ba2d9c06501d20ffc0e4807f0e5617bc25887a3108e1dc406584e5290112c62fa81de8707002411b8969096226bc3f880ef009626c459281c900fe03a4032942109d2032c3b5885b0f961e743a383ff00d216cc1c180790492077c9ed85f5136b1afc28c438389d2019403481c900fe3a7436283a5070526c63a38eb092d3103c0dc8969135f1d1c6ea49698e561ca439683ff12d21d1c6618d3d1337067c51c8a2302ee28fa4b4c72b1d6235042d8819f147125961be8dfe9263001c394872d1a0e338466b8669074e4f721fcc7290e5a0fe49de93ca925f03c406b4237801250d411b47838e660b840038ce10f0633923b9c00906fa1fc211bc2370ee5249607684e101952476395872d17563a542ee85d317524b145d6428f9c5238f4399872d28fd08de004828f11be2474592872b2396056411b491d8e56472c004800723a62c9246fc0092842072403f872b0e521cb4207837d1bf637fc6de83a707fe03a44898bb3175612542d880cb1c2e218e3b585ef10b617d4a4f4783800e1cb466b947d19911d2e3b880ca8e4b1ccc39682e103721c941d3874b0f0616c46ea947d1a791e0e395872d17562bfc1ff82b71a2d1d2e395872d1b82348c725819f0b6228a2392c72b1c36347c6df8e2f033e0ffc2d88a38851f0024a1081c900fe1ba439586f10e5a0a3c1be8e111bf637fc26e80ed074e1e0c3f885ef0c16218c3a582b108161c941fd891324d60e4c5db48639bfe37ec70887330e5a0b8426b8d1d096a0adc57e47f18e8e385a3c1c37d1bf60e9c0048dff0e561cb42078dbd07fe2eac2d887431c2d1d2e07b81e526451d1e2d88b248e8717bca3885f28e43137406580ed01d637022f0c6150e56386c6df8e2f1c560ffc2d885fb18090a3ea1081c900fe001c66f8cfb19c2339403280ed09ba0e9c0fe80cb0eda21743c487bd051e0ac415b82b31992336c04280550bc249940788ccd015a041c0cd817e8bc30e9c003872b02fa17bc2f98619070a159c66844919cb2395c39987291a52135c0dc84b5033e290a247c01d00f1123633493ca843f16c439c848e82fb1854003872b0e5a474c6818cfb19ae17ec5e840738702380a004c07301121cb439482fd055e009400380090e42334a004c72d00e61ca404482fd055e009400380090e4233a2004c07f09221cb4039872901120bf4157802505560ac42f093b90392087c2258ded0b5e05f40049247091a1d2c74b448d8e661b442469425046e0e1473786c11c2105f6003817d19ed002603980890e5a1ca417e82af004a087c6f68159081a00220bec0071a0e13a466f806502f9087e03f81c909224c6c97f872d00e61ca404482fd055e009415582b10bc24ee42d7821f0e4303e406b45af8202035a258c0071a0e126e39c8d02892301cc396872901120bf41578025292a1ae2246c73309ae))))) (q (q (q (ReplayFast.packedGroup 6 0x220ccc7eb0ff901ce42d87868013002497a849d001205cc5648087000e1cac39682410332008c0ea8ce901ee01cc9dd8e1f0cd20fa47314073801201cc0eac00925ea087c205824125624a640d68173159227ac24a849303aa4eec20b837f06e10fa618680d686e31ccc9dd82e101061cb46bf8d431a1e35ec1fd804101be0adc1b88afb07d2042a120c083001205cc564821f0836090412483f92582370c719806303824e3470193bb04ea105c70f8de50cd20acc731849925b90fe612082490012087c20d81731592102c4f5849503aa4eec13a841706fe020c97a8d711afe0fe41ff83708483002420d8009048201a4043872b0e5a4a640cc8111249e06f220dd2f5000e33a41bf8cd087f34bd46b88d7f1aea070c07483ff24d60ac4159937b1af50dc69dd872900ce255c6c58bbf0959087e004817306e20fe4124927d04ee087a1fcc37100da0024043872b0e5a0664017925c843f0dc49dd800719ee338410f86691a0d0e0e018801b08890dc600481d500e705cc03992c0851f03e403cc06900f1090602680870e561cb49a941d580124bd40ea417d809e4752004c009277605f46d984af177e36b42728241051e001c6698da902b20dfc6b7428f9b4a2efc6d680671b524eec6d182f3000e334c9698d9b038603a41ff828f049209d49b3926a851f36a46cd8da507fe103c186806d24ae36949dd8da30e66367416f82b304c629e2120c17d00124eec2578bbf1b5a125c2358db482fb00249dd80070dd21cac37e86f10e6605f41c18ce91cae387c1208e33083609d4391840b1bca0b7c1b882b3091a16c472f83f91cc619a4147448d95e62cbc1cb8b0e88370e0c004817d048238cc9dd8e1f1cae001c67487330e52056420d8e630cd212346f282df0566097c542448d800e33a407b806d25d1106e71993bb1c3e01b4399830d047e080c6f282df26a20acc12f8a7d1cbd0906003824119d10fe618693508707106c1fc817d0012123c24881590706126c246849da7b2363a24dc37f1b310e0e18689eb26a20e0a248c3f90815123e20d83a707f205f400493bb000e1cac3968ce5091e102c24883fb1755124600391db1ced123e0038ce519ee1cac3998d070936472c36a86a087f300240be83f9083609041d382ff00da001c39586f90de21ccc394872d19ee341c24d8669239624d46f686d10c8e2fb220dc17d00124eec0038ce102b24f521fcc00902fa090410f438386fe514a120c27700da090400e925c848309dc07e92d8843f2efc0038cf1092e11ac67d419582724e4a0bec00927764b4c03680070e661ca40be819519d2395c7198e1f043e398c334824101f60a3c03c804d009e012c98e82df2592352450a428f9cc64eec70f8e33000e33a4399872904ea1b4c6f282df0d860acc5a24241832a395c00493bb1c3e4b4c0be821f1cc619a46e18e33081e1ccc39486d51cb21b142028c1c843f38cc6e180e9037e001c67493bb082e1ca41868bbf093239440338e770d721afc2328e4f00a2473c1248275281906560be840f00124eec00387330e521cb40ca8cf71c7a3734714828f07fe0e9c5d9891d043e3a5c34d86d31769087e02593bb00da1ccc394830d177e39dc35c848f239a09d416f419582fa103c00493bb00da1ccc39681950482087c07d8383074e124403c827505be0fe42468dd91bf20acca0843e7840608c21c1c0fb0392103c9dd841725a601b43998e1b1c6236fc27480e907fe0e0c0258079049209d436986c312b650321c1cdbf19721cac394872d0372266c68f421f801205f420793bb0482087c3958742843f178410f83a71c9637541ff8382848300240be840f032a07249dd841725a601b43998729061a2efc12084f101f61ae435f83e708360e9c24891cd049209d44f582df09ce16cc247849d0e42370406f8d168e4303a406e8d228b67139424a93e289cf1cb4033891325b638ea247c0fb0e561bc437d8085264602c40db929d0a12058c247449d81961dac42d8761093a37046f08d23033e010c15c8092893b4b2499444918e561ccc394872d009a012c98e80511a9213645148a2f0926289220dce1b1b7e50c471180e900ce032c3b5885b0f964f6c124826325d2377a1f3c30d01f6103c9dd806d250a1c92120c00902fa39da0cad3bb000e1cac394872d19c2339466b8783074e24c41ff8bbf17662eac73b8cf109262e94266846519d905f6004806d000e1be437882ff02fa06541f38ce904ee09041f38e5700124eec70f81951cc619a40038ce901f209dc6e1806d253612421f3c19502fa002417f806d000e1be437883e719ee09dc20d8241893a191c120801d239d106e1f3800719ee00240ca841a891f15fc2f543e7801205f40ca83e704ee0bfc036849d01f209dc17f848e893b03e403c80191bd9123e03686f90de2191c247824088371ccc36880f904ee0bfc206834e87cf001c683800727763384206848c832b00245df8497032a0a3607c827700da123c92e4195800e33ec2358cf082fb00249dd92d300da001c395872918f205f46748e571c3e370c72f827701f2139c2d881951cc650ec33489b30836394468c87f910ba1db406580dd253634a20cace5f09ce001c6748dc32776125c5df8e59032a394414685fb00ce032c3b88847104e179c2ad85551b06057472d417d80124eec0be8e951c52) (q (ReplayFast.packedGroup 6 0x1cc64358730904f21a439847ef90ce1cc2372c8550dc91d3e42786e4883f1fbc20f40158e9e00523a4c74900291d163a280148e831d0400a450781c60184283480580c206fc0728255007606742834785837e1e123fec06d24b9166e38b859a8ff3022490247f18112481a3e9c0fb0a3102d604280b48163021405843758e260dd23dec06d235908fe036823e8957022c25546838e521a0a123c06d048d090e0368242848b01b412242af81120aba153c089054d0aa604482a88557022415547bb811246e2156c08905590ef639683bc8a931c442a445c58e561712343c7290d0d171e39585c68b931cac2e445c38e56170a0a8c06b02a102be04280ae815b021405640b3810a02ca2a7c7110a9d152e388854a8a8f1c442a3454d8e221532342c7290d091a2639486888d031ca434043738e260dca1bbc71306ed0f0e39683c2877f1cb41df43bb8e5a0eea3dbc087234d064e04381928323021c0c84197810e065a2e5c72b0b951176037845c83ab122c0ea47af8e2a48623c7c71323d51e2621491e48f0f01b48d14781800e341a3bec0071a051dde0038cfa8edf001c67b4747800e33c222cc00719d9105e0038ce4874b001c6704325800e3322191c00719d1032e02580ef00d20e941b8906902ca446c02580ef00d202140e3806321f643dc17480811c1a0c8c15893230162066c0f28325082e215c3b780cb01ae0c3c88f84e30e9a446220bc0690212071c03187810e8e053402485510ab244349f79112864b059488d806920d204240e3806321ee0ba4192814d0efa216c3e58763064d0c962a885570ab2447488985ed0b9214cc22c432381de02140e3806321f60ba4040832507ee105c0cd81e50eee0a441498005073e1d1c1f68857061e1dbc3e7911f01960c8c27186bf0a3244623bbc0690f7a21743e687630645105e02580ef010a383499191b1015d0c960b2911b01de01a40428109038e018c87d82e901021dac18f841703f61f3c0cd90d710ae035c9918781061e0b6c0a6911f0aae0c9488e91190da6475a3b1c6c3223e1d6e18780d68e8f04243bc849b8712049a20bc109038e018c18f926b0f9e1f4c42b882901ae1e043c7830f029a060488f85510bb616b4192911d095a44621b8c41706e2440c8a4908522560bac03f81fd0e8e42d4074849b1f4a0adc12984050ed5126e8a48747216a03a484281bf225607f403f82eb00ca394c04287631e1e09542018ff700a6055c8ba84050ed60ac4241917301ea126c056875b0336215c3d081d88ed747cc148440384aa03a40df81fd00fe0bac0328107033a1e2401d924508061d5c42d87410f0e1ebc00a878503024b4430f852328311d8e8a48747216a03a484281bf225607f403f82eb01de05547fb8405033a07643d188470f820a4415881b726451d1e89581fd210a01fc8a482eb02a63fdc3a38fa501be0adc02081a127451d1e84281531fee041c89581fd00fe452417580651ca6021407881591e1e039412a803b248a1d5c3ac885b10ba1d043d787bb0eee005496882910c3e0de415882b3056a438402a80ad0e87066c273c1290837147c8de4371882e139c3a3874305da0dc420d90691dba3db483a905f04aa01f415b81fd052216cc2f0441b86fa106a283d2b500e9106e03f82ed21ee3bdc8528f89074e03940cf8039056e141a1b8c7b720ea3e540a98ff3034243dc781825501ca01940e4807f00760bb492287570eb21d6c42d885d10ae1dac3b187cf0196025420d8371064d106e25986bf09ea106c89d47b782a60bb404087b71fb641a476e8f6d03fa0adc14887c78f7e215c3ad876c8f6f054c17681c9074e0df43db47c39d8a068475e47b781023e247f882b7020e0684149848d02fd1d1e3a387428f0b01fc083819d02fd1d1e3a387848f67189c01a478d899a14523c4c0e5033a4ad4922478586fa43da3c1c68d0e6d1dc642687c68e8f139c20b874706fa0bb477b9069214a03940e483a707fe1dc47f88157090e446a3b8c19d0dd11d1e1be87468edb0394922474d899e1cda3a3c0f101020bb427384171dee41a403080e503920e9c0a98ff104d600ec08380750eae216c3c387bb02fe066c24b44e789ce1d0e1be90fa89cf105c1be84e68e4b1a5416f47238e46067c0ce8f4c8e473dfc0d08fe68e4302041d382950f8620a43b484910006024a2f0c2ed01d20ffc18f4491810207241d3849102fd139e17690f720d202040e483a702b2429407485e11f120adc0cf82930f8620a43b4878f09cd17861ff80e9074e072417680ef0bc20ac4991819b0dd30764350c0810f461e7c423885d0f821e2471045e185da0e9c07483ff0392020414987bd10ba1e7c0aa81d9033a3fc22d9d2e30f79141e9d0829289cf024c001817e895f020407787a10f7e0764148819b05624c8a256c60d0bd9105e10f84168937039403a803f22c6021415880b1096613348b9849908da120c8bb916922ea01bc2b1849a88bf019424d845f0eae18ac42d9308893b00cc11a449b80ea00fc9f791628933249427085fb0ed6216c3ce880503be0c5c283445b804600c422d44978102021414a829303f60ac442290d6892b01bc22f4491891a0a52247c5ef0be214b42e4448da7521e3220dc0ff0a2909061298240882f440c1fcc38120690dc61fd912484830964783421f86fa0dfc81141d5a54a) (ReplayFast.packedGroup 6 0x21bc7e74015819607f41748201002a3dfc77282b705224f243b48a9f1efe1c8c5428fe6802b07f403282e901022a9475e82b7108a0a4431587bf27924b7c3b48ad302a63b340e38109029a4dd42a884531e3e12542098421002a011478c4ad39d7a1f0c5428ec4954b057c0ac8ad1056e2a92568c3811eb92a960fe82e905224f243b483811f9e3d7402081a101252a1602080928403032c1008a851dca2a7e0aa88de950b057c4adc15307023b32100c20112b63b92541c2e925760a424adc95b1fce21bc85082db1b96373439b4a7d8d3e298606b830f21a1237e1c090168403032c1b880f104021dbc67a8ec5020e0e044378ecd1dd2015453082b1016229f40ad87371e563b1446f868d0d223c642a7853918a929f6762886f1dd20154078810707023b3453082b1016201ac042831714fa056c7958a831e52133c2668f190a9e14e45fd875b0d092a0e362875b1e5d29f602a80f103c602b2530c86f1dd233d43b780f103fa0ba404082910ed61efc3bc838914c2066c093804912463c62530c05519ea1dbc078891c94bf0c3c1f9420181e20dc404280cb0096080415880b102b205941c08a5f209a1c7c5308a6f9b1a363c39b4a618d1a1a443938cb094bf01a4361875b209d290e6c78d8d0e9a412a51fc3811f9d28e618783ec84030dc406581fd05d2020442282910ed61efc3bc820107020e244988107024e0124315863102b240fc8e89044926305647e7420185d2020495c804b01e2066c99e80af02b21a541c08d8d0e6d032e06590a5040224c4124825f21ae013c20280e9037e0ba44f58f89033e07643cf932f16820adc0498005052127ae0778078936704240df87610ece01cc3d1817f03b20e7c3c6c3f707d91d8e40d85d10b69080606590a501d2080477b876301d206fc202837b21ae01544d88ff113660ac44f5803f221a1e340cd80ad01ea25a488c4a298eae1d743af88350f461d44512c1df09f60c9a3c6c40501d20ba40ec87a50ea20c9c35f805512d21e324f5c06101d20ba404080750a0e1d5c3ae875f033620d43d18751015a077c19380f509f644624d9c2e901020c7c3b587cf000a12b24d8c1bf033a00ec28349af81ea266e26680b092d3120c236911b222621562a287db884211123c6d11901ea1e323eac1fb007a1562100c0cb214a03a41b882010ec73e240cf8405056e0ba40408855000a1daa2c7c68f05c1154e02181fb0527024c9cf82908403429407481bf1c160ba404280ef080a25a4090816302aa446c811820105624cf40cd81d90f4a1d443b1832684030424074840506f606fc1748081063e1dac3e787cd0fa207fc10092df0fb62d043d1814d0526077c2a983a30b1e1d3c1ce87d506d925a6852840501d206fc1748ff1033a07643d28751063e2596158895b836e4cf23b1c0690ec5255e158819b26790dee04082b303f61daa065c0cb1f120adc06f837b1262057c7f881a1020e010404987650ef20e2c093437b9f12037c15b82e906f63fc40d0804110aa3e247f8804101be068404987650ef2041c24d437b9f12037c15b8e0b05d2057c77b803902a6058403a902322361d5c0e3810925964c141bd814d05260a442a983a3040246f2498c26b1ded24963a680ae9247237c39b4427884e109438248df80aa0b6c26880b08bb703c41fb81e3063e0ac405640cb81963bdc13580cb1dee0dc43bf90d70bb63fc40d989228bb7435c02a80e501e2383c7068107007601d43ab8759260a4a4c491819b03c604a42ed902302b6446c29c910d11be0ac405884d10e6d237e17488df0525248e02a80f11c1e383448ec0ad10d70b6c39b45db8076039403a87592526041c093836902521d5c03992cb00c2382c1748081038e053441a81810a36176c8e0477f81ca0ba401e82b303f6156614887bf095b494c03a40cb86e2383c0af8ff1020e21ac0cd81592046071c06580ed2232059488d81e30efe05342a885570ab2447488984ad23ca14cc2e4477f8efe4a24489c17f11bf0e7c1f7486f85d20acc023886890d7383c706804b01e24cf48d880ae90d307ec1b5829104361eac3df486790da1cea431c1a110ad217641985fe90b703fc28948599006209a42bc1070921126607684988ed70ba43b5472185e61c8224ec01f0939215603e92e6821701f4085441d80ca10722c0c13d0b011246179849090a70bb49ed484f81063462426c70f23c5212e3969200909301bc2d7484780fa4e0a422c2f11ac501d6030807482ff01fc0bf409780fa025a04cc07d01310a460408290830301fc0c0418780fe061a049c07d012511560338454830701fc0c1423b80ca08ea0a6c0630299025603e809486db1c341b645418e16150229fc70b0a7d14f6385853c852b020414a449f8106127a29dc70b0a750a4e0408292830b01fc0c2484390b2214a40bc859102d1f6642c87d88e93215c3a447db90ae1f6a3d5c8570f551de642b8778906b216ca0b474190b61d023f6c85b10851fa63f687e88faf1fb43eb47c98fda1f223cdc7ed0f3520ce41a8832904720d44114819906a2062407c835101d200e41a88028f3320d43cc441f909a107a41ec84d1079200642688008fef21343fb474f90de1d3a41bc86f106d1fae3f5884a90571fac4154829905221223d6c8290f591f7642387dc8f47211c3d1474590ba1d123d4c85d0f51))) (q (ReplayFast.packedGroup 6 0xa441c082b1201e02c435b909702b629be24190988d6f36c46d9874c8a87054c1c0900e893315cc22e441b87020564807440381960dc400a841b1a622b4424c8ebd08063d340ab84871f7d126656881bf03a61264273c1550e45126612980e9080a074c1758065254607643d087a50f3a4c7c3a88b33064e1a7c7e1830f0822249220dc01501960dc4273876f0d6e095404281bf01d207f4040841b00a60e04202876b0562133c06780d101ea150c2418a25093201d401f846d14de055c8c5919d232a29f62108bb894df40fc82288552099150e825810f0a86055c8cd45439d1a09543bf90ed01d229bc03a803f08e246248c9842123de1f6c01a854323d129be0fe82eb14531d5c982829509f30e7c1fa44cf880a014c12a80e905d6019405680b103364a8c0ec85070f421e9401f931f0ea22ccc193844d0c5613e451484cd099e39a439b4a29a31247448c94a2581d2020417580651449106e12a877f037e03a40fe808105d601942028381100a1dac7e78fed056201ac02a8a6f01ea4004241900309324014514841a893307f407480810ed60bac03284990bf62d0c0ef4a6f880a021405680b103364a8c2838a7d007e13347fe46b781d2094c202837b1dd201540fe80810ed60ac40df82eb07023b3435b819b033a02b476280f51e52055c79585fd03be1e84537931f0d7e1b145998f2f0c562c1235bc40504a603a41758065254607643d087a5263e1d4459983270c561a7c35f8b051e5d139e00a80cb06e22f0457e8bcd04a6012c07781bf01d207f4175806515e6055415882b3203a4cf40588405254604e425781d9263e1e9459987510c560c9c35f869f209e0c3c27386b6979b0e040654bc1802a032c0cd933d0562094c5794afd81de032c1298afc8aa70ae42a942938072036c1494bbf820e1e140938bbd86ae0eaa065d069019643da5dcc57323c92ece07a82f103fa019401b803f229a133405882b1052221145a0862b277e47442269152965700ec07181bf00fe0bc44d8807507ee1d5c59580d112492ec6078847f090e45348ab84cd0c1e144a595c0e705e2019403a8757124a20d406a8b2a863b0c740fa4b0f961e137c0379136944b1d5c3ae875f106a24943d1875107ee28925d5c9250ead106e20d846d1ffe2e96210856323c92d362108440968b00cc2214b4381b2019417480810f3a29bc27a883489cf1a342734b2f8e1e1cda596c2eb0c5e1b0c8fa823a9657138c58b4b258c5e2c5e3ad915a961f138c06b830f22812c1618786ba95fb005406581fd03a6012c57e8aff85620c82579c0e903fa2bca57ec0e915e70204202876a94fb4004271875b200d29be06882e90f4a1e743a8933312491e363e087a30ab31e340ec44e78d0e18a411a40158196094c00a4201856202c200ac0cb03fa0ba400a80e50402139c2ac8f7e94c3054c568492583fa4c1448ec29512270e7c1f6486f81ca1db403a80391e99139e100801501ca032c0fe82e909ce054c5688559856e00e42ac4743890e12147df860f1f79139e100801501ca032c0fe806505d202041c08743056a0adc6988f4d020e00ec3b687570eb2494c95693050e824a4c59982950c3e0de4273862b082611448f38fb489cf4c440ba84e68f8f15cc24a474383fa0ba442282910c561efc9298742863b16b40cd81808403080400a80cb06e20c741c090170f8e03d48658157090643323e3c381202e043c0ab90cd0efe428402a80850702405c3e382b10162372c00384830e9a432a3e3c06b01ca07f403282e9010221141488a83279229f49ba81cb08e2433c864848d8ae60542229c17f091a0a5218ec201002a1dfc85080551b92032c0fe806505d202041b88fe7020e1db401d87570eb24ab4982874125262ccc14882950c3e0ac415a83a9063a139a190c1b701590c761cf819b24b602b2100c015019603c4003820100aa0c740d9815302c20e046c6904d124a120c229431d8402015407881fd05d20c843d8927b16821d7c148876d08360ac40588381099a3f3c800815b06390c86100805501e207f403282e901022ccc315838106f21d0c3ab8759260a4a4c14882b1056a02b4058819b0f8e041c01d81270e8204a438683208f8f001c6b08fcf02b6400c241874d20011d0e3b6874302b63f3a3a1c76d0836400c23891d11ffd08063bf81fd00ca0ba40408381203a056c0a990ef04023fb415882b5020e1db401d87570eb21d04956929316660de430f874300ae11f487347439bd603c43a180ac883703943b68075007e3ff2190c61f08350c762419002840303940fe82e90faa0a443e38fec802b032c00a80df04023dfc75e831982b22b4216dc1531e99080600a80bd01b2032c1748371010a0804772806905b6211459983190f721fac3558a6085b701a43178a60840303b406c80cb04021dbc67a8f2905b6015418e82b10e9a02c218ec3710196080416d805501da3ca467a876f017203640fe82e905221f045a092c70f9a0e0476681531d8a041c18e832107ee24940cd8912863b03b479480b901b21afc18e886f033607940f1817f073e0fb418785170156133c3428b1690df015467a876f12390b6e16d895b1d890b6e4378ee88403057c02580ed01b2032c100815908a629bc16d8aa5899e02c2537c38114dd2a7e0578a438702290a229c381209508060ac8381203a) (q (ReplayFast.packedGroup 6 0x1e1408784910f16435c0fb80050ef209e40244af3833a29f67f886e982aa087a34fc1bf0dd10dc600a90f720d20dc45128f8902ca05640af90231fe21a7c05d82bf14dd27ce39389f2857f010415f469f8342042488d830101f201a434f90d704f21c9c38f88d901ad1a7e02082b90d3d29be0be90d6944b0c0407c877e92af09e49ce486f816221361a688058d221cda3bfc06925090dc6881824182b2087a087c1fb05e6041c023849112ae21a2024c12705aa0d941164015802a41fc03f912521f60bc4032837100923c1c1208381205e213485681bf01c6043c7cf8039033e01d428387570eb21d741fb8835265e1e8c492809503b6034425985f509e6144c8aa410f810a043c07a91551656120c7fa815722ad043e04280e3037e01ac03f82f100ca043c8a9877f106a1d5c03a8bb308da4552087c08501c606fc03f82f100ca043c8aa8bb309ea01d48ad8757100a20d2087cb2b1fea043c24181510ad6455a42ac10f02a121368928381205e213407380db22aa2ec47cf484d83fa01fc1788065109a3e7c01c80750eae1d64982932f25260a4415c815321b63fd408381a10e8204a404a84130a6e12cc21b914d08830174220484d80d607f41788065010a03c4426862b10aa45643ad849922b618dc8a9485581e2021403f81cb10aa13bc58b4855a77e20d45a08757052201d4158803b24ca3fd2426c2f1108a2ccc158927b24ca1d7c7fa803b00e9201617880c709de2ecc8ac807509321d5c31587eda55a2cca27ac06b0eb5012600a90fb04b6005427a90ad21f644941b88381205e012406c80dd1f3e05540258085224a01a45928aff10891e7e0fe82f100ca011c1008775255a1d045998413047318ac8f34049a1f641fc1c0902f215a06fc0fe807f05e201940aa815d1fea455c083819d08a60e7c3cf81b5009205748ab80fb22aa17f423a846903b645348a9879d084220d411c91e4809305547fa815d22ae1e7c7cf804100d20bc43f6804908de454a3f6c065277e20d4949879d0252164c0ed4049a2ae1c7c024802d109a22ba3cfc06903fa0bc4032808501de1e7c8a98049106a10743ce862b03b612642fc9158809307f4178806501ae0c3c8ad84ef22b212642b9862b23ca2ccc20984210f621d14024914c8f3f07f417880650efe20d420e879d0c6e07648ad83f714711dfe2768b168bb7013c03c44f5802a43ec1c08159205d0afe15c88688473137c27091530ae64562100c04706d6049a065c42708890056065801504a641d41b88239215206fc20282bf1e0608047ca84ad8072067c283420185d6094c07481bf080a0e0481588051fe60c7489d86b704010c7624181572279080607480f5063a066c0ec85070f4a00fc3a89135063e1334100431d81ea02b405782b1099a0c7c89a87cf007e12b215fd0a920ea0f6418e9075215203a41758253080a0e0481581bf033e07643d087790f3e4cbc944806500fe1e7441a87a50ea20c9c18f82bf033e05540ae8ff3227a041c0208bbf012a04a43f284f50a72200425c44038eaa0eaa18ec2eb04a610141c0902b037e03a41ec837902aa3fcc0ce81d90f3e1e9494487510f0a0c7c1e483ab0fca1dc416280470bb508e60658015047203941bd8f0284730dc4065801504a641d42018f03070240ac11c8f95007201d43ac9293063a072c89f815b02a644f47f98107034204a429c91351e0629f423891368edb10848f2431d84a63c0c01c80750eb24a4c997875700e60bac1c0902b00fe01941ec883502b6054c89e8ff3020e06840c0817f024e04a404a851d078e0d9c29c83ab0fca1f9c4008823097213842da4239802a032c83a825308063c0c1c0902b00d60dc404280f10d6e0c7406381cb227e1d6c8a081531fe600ec3b687570eb21fb483a810700fe38a417582390d561b1489d860d091d08e6032862b047218dc3a2913708261f1a3b5c2eb0c5e1b0c35546e586d6087220fc41f0dc91ade01b805300aa01d47f990d90eb2176e0fc836b0f52087218ec0f1010a0bac1298381205601ac03f806502a63fcc083876d0eae1d7c03988350ea22c3c2ed80d722760c3c8a084ef09da44fc89b860d0ae60c742f6469f86d6024c09387790ec9150e1c0902a899f188432644af8d161a1a201c0cb002a0dee1c0832182b240aa00ac0cb03fa0bac19082b705221efc92980df011a020400a82530ed610141c0905f201e054c43781591db9005606581fd05d60c8415b82910f821e8c06f8015037e067c20281d88643032c20182531eda07f404083710a86074c074840506f61dac83182b100aa12bc0e0900f099e3b7419086b701ea1a7c84b46b79b6236cc058869f0e9a425a34fc15714dd0c8612981fd01d20204202876b05620dec83182eb1fb61db43ab9305052a0e7c92d805503a60c82267c155010225943b544af81d2094c202837b20c601540fe80810ed60ac46d984af1dba1a7c7ed84cf01a203d484b8a25090601d484c803f08da423c42a90908d3f03a4175806500761db428387570eba1d7c0cd88350f461d4405681df064e03d427d9096895f094c0fe80e9010210143b582b1010a0bac032806901de4cf4257819b263e4a8c0ec8b330f4a1d4419380d70d3e0c3c84d45438196100c82f854308063db482f80cb04a6106c76e877f20c6015407881fd05d63f6c3b68757260a) (ReplayFast.packedGroup 6 0x93485047ab849a40723bfc08500d20c0406b4763837e071c80b472182b2087a350c2f103fa020403293752792247215dc40706020bc40fe81c7021209064898452843f0c043bf8ad08093003c17881fd0102019400a804901f203cc07e81011dba3c3c7728ebd046e3ca41d3819f0d42114c14a8b2b03b6000c5a08761277e13cc04a4049801e01240c1c37d210904360aa8fda8093003c17881fd0102019400a8049043e08dc12087ab19e63c3c77283a709221c843508295021a0aec0ed87c116824b1c9df885f0ec6060a3d5c2f10aa61eac0be90e08f5707f443183850fd90906046819f0e463b9485a838502aa405a10fc1fd043e3c3c43183850f55087e12081fd10c6087a3b3c08d0342174478787c3070a054c76645d1843e057c7fb421f870a05640af8fce8093003c17881fd0102019400a8049043e08dc3b38f0f1d7a3b941d38385010a1a8414a8ecd03b61f045a0806b0bea4b1c9df81830b5a174479691f101ae3c7c18184ed1e5d1d9e3b38fa5162e3dfa3b3c00f002a25a40aa8237126242d417881fd1fee041c3b391790606255c4b2829092af1efc3e087790f4608040ec90e107ee255a3b3c9311fee041c025807905e2092413c876692d30fe4498c1fd09220e1408387ed8fda055458b8fe68fdb2c5c80b421f8092003c0fe821f1e1e12441c281070f573b340a98ec4845b08b41204767a1c2080431787ed0ee9125e1248078848305641fc422d83fa12441c28107126101260078049048208b41be90b5033a3fdc149c15507f10906024800f043e08b67878ebd010a0e1498b8ecc843f003c0ac821f07f101260cd800f002a0c0c02482411e1e3af41d3939b045a3ba416c8329077e1a141268aa6848309047d28723070a05547ae42418336125a11bc1c9037e42d2116c19b267a02b47728053033a3b12024c01506060bc40fe808100ca0a4c0fa80490c1a08b47878f2f1e5a0e9c0e484ef046d08b600a8159092e087c7d24049802a0c0c0408241045a125c78780491e5d125e99e804b065201e2120d17304823ca2149c32b05260df47d24293a67a0a261be8f0e845b02047d28fc300930e9c0e484e3046d003e00a906921ee012477b84971f1208b418087ab177e42945e0800f05120404587428985ea447c0df80db0072382c5d987570eb21d74039932f0f46024c0ed82b105760a241a6817f0306217c366810d103644642fd85b4801f005483490f700923bdc24b8f89045a2efc8528bc1037e1eac18080db0aa6435c00781012232036c01c896908f211b47f8910d2226041c02e842115e6110c3b084b30129003e87b801520d2012477b84971f1208b43d580db177e42940df803900c201fc00787570eb21d7441a932f0f4602540ed84b30bea13cc2899118801f2f040df87ab0602036c01c806100fe01d45d98249223e0d2415882930126003c3b0876700e620d43d1818109de13b40ed85ad223a444c2fa91f11366408a5e0c1bf0f5600e41fb82710a0d2efe00a8a6f04592ece03a8249069e1b34587c48522312bce0398b0e8f570c040cf87ab214908b60248ef7092e3e2406d803921ee41a400a910305e60e9c0e48af30aa62cac5a186a121ae1d841248093012a0ac4259822d1fe225a488c8bb3020242940ed85f50a252ece0248ef721ee440c17984971f12036c579855321ae00e48348b2b168609243b0809501260ac41168ff112d244642598e0f1c1a005407e851517631b3c39b496980b211e44b4910c845b2cac3ba810710c6049c09481f706ca10e4116805d22192bce24b90691f12067c85281a11fe22bcc8814b258c1a07d2579c153043d125e0248ef71c1e383400a80f3092e0924592830104ca435c02a8af2964b41a487b8bb1214a440c59280491dee038c58b4bb1964a125c124801501e6012477b8e0f21ee41a47068bb303663fc401d8bb122060c0420386e506912ec60838b2b09221dd40fb81fb024e435c1b28bb0964b125c00a80491dee066c5924bb380923bdc24b8015164b4e6c13290d6892f0054079808500923bdc8348e0f21ee383424b90a501c62c945a1910306022ecc01e803f21ae248c8864bb381c606fc283807507ee1d5c0399317204604245874b4396561d5c03a8003000a1242595c3a705e601cc9828b43001e0a52592c0f3033606747f88053015a0b647078e0d0e6d125e00a804921ee41a45958497164921be14083488f17101c18080f300aa0b54437449781e63bdc24b81b31fe2041c01d8491168607ec3c590d724a6015416a80750162039c88c84cd08fe44325d8c05505aa08b25a1c3a7039205fa595c015009243dc834819b092e2c968818a6f86021eae20383f2892f3bdc9cd90d701e6383c70682f3074e125c7f892650dcb0b6439b4497892e1efc3d5803d03f61b92024c0150092099c5374b1785e60e9c1fe869e961f244c0bf4aff8d260b8a3b2c0f9009601e21b8c2d70d0e1c0410483730465012683490f706e242940248f89002a1d945374a258056221c09c82328ecb03740cf81bf03f6010c15c80930eca1d9c3d587a304360e240ec4049802a41a487b8371214a012451291028b5f0c042d74afd80960c0407c827915e70b541a58805016129f6180878581f201a406b410f8c421a1a024c2f3074e0ff40248f89033e037434f404995e629f402583a7020e)))) (q (q (ReplayFast.packedGroup 6 0x4e6c05690d9056207e49a1412b86fa44aa04ac049001e0054781817502560c0478180f920ea087c7ca809503b20d241a7869305c605ec02790751f2a08dc1b88a0506f606d211bc1a1033e3fcc0af90a883b341d47ca830101f20fdc20390a9037e067c0ec87a10ef20e04815815512623fcc08690d8812b09e486c83812056025402181f906d60684086821d8ef61eb410e421f843e1d94781421f9e0641d410f8237037e071c19090a8846f3c0c7148e2715fa43642a18237012a0c04083820115e61dd211bc1592152067404a421f9e06101c19a933d036e05ee1c08155205504ae126812a82eb0124895837d001d04ae0be90d8821b041c100409582aa3fca024c00f002a012404a810d02563db412c80391b5e0f6417881fd00ea1d5c982829505220f241ac87de82570434079808506020e0498b900e821b096408681bf06020bc40fe812b02ea3dfc01c8a2900e905d60ba812b821a071c0038085025605ec11b806b0b5e121410f423790c636343c5421fa1da3a343c5417b81e6021418093170ec504ae18082f103fa28a49f9410d84b204340fe82f102560a541cf93cc82eb0c041788407124a1d5c03a803900760b6c568410d821a0964180808501e60bc40ba8757262e07f4982829105620a541cf875d0f46237c0bd845f147d05ee18080f300a602b40cd855882eb09649f98075006e03cc180817505aa02c40428485262e290a0bac0f3010a0c0498b8862821b0c041788407175603cc0428301000e4fcc12e80750076035c03588630f164e6c0d98d60812b02540c1800e812b01240078015012a03cc07e8101021a42d48b982590702117c24190351fee055c8ba410d846e0bc40fe83a7052a096409540958092003c12c8049001e0bc40fe808100ca00542a9810d039208dc10f8fa5007201d43ab8759260a4cbc9498295052205d40bd82b902a602543a090e11fee12cc20981290a6e10dc2209162843f0724729823705e207f404080650622023410f92651fee041c01d80750eae1d6495693050e824a4c59982950522187c1d483a302ea04a428f874f0f8a0804163410d802a003c024855305e207f40408065021a04ac14a83a70752394c7d2803900ea1d5c3ac875d255a20d499792930f462ccc1a88ff702a642d40cf809503b612cc2fa84f322e6145c366862f22f10d46039841e82570bc404080650f7e2d04929931f277e01d4599803f007211343158faf23a23ed2086c015001e01242a9810d000e0bc4040806506f2395410f812b216a117c7fb805301620d4424d8757255a20d4599862b0d3e45e427784ed22ee12648b4469f8606213224dce55000e01d401f892322c50d4600a800f00920de42a982f1043e04ac85a845f1fee014c056819b093602c408683890d3e0d241a883030d221a1409c8a968d3f01c4140449b85e2020403281d90a0e1e843ce803f263e20d48b18b33089a18ac8e8916888bf041c4d8803b033a01d43ac92930935114634686868257021403582f103fa020403292651fee041c01d80750eae4ab441a87411666104c22880d722d20c0c22f91790ae613bc8bb410d87ee04ac086837d1f4a12b485a410d87ee0bc41bc90b513623fdc10f810c86f30bc40fe808100ca0e9c5a1829503361efc5a0939b24a64c7c9df93f300ea2ccc01f844d0c56439c8e890ea82570bc40fe808100ca04ac1be8e531f4a00e403a87570eb201cc9568835265e4a4c599837902a63fdc20fc10703421d040c080950252187c2288523086e107a095c06b05e21a7c350837d0256438493282b10fa91a860f1939a82570fdc1bb837d1fee4384083803b06d64fcc3ac875d02b607c494987dd22ea2a4c095859507391a7e042832f01ad154e17881fd070240d41d38b43052a066c3df925327e601d480e803927363d7210fc2b105aa1f54870410d9caa001c02980ad0162066c2838737007e13448b14049801e0054024821f1dba154c1c0900f01f201a418082f101ae02147b6810d20c609e40ac81551fb6417c0428f6d036a068c443410d857e04322a9c24d02fa418a10fc301043e03e407980fd02023af47728f29033e0e0476681bf05e2154c1fb89250d421e7426f84e103b63c7c79685f50ae617c22a9c2f109f21a7a10fc25b043e29bc77281bf05e20e04766806b06024a1475e819f0aa6035c7748019005a244c3b0878d07ee24941a6879d0f3e076c0ab8f2b0e3e17f479486cf0d9a1a144f9478d837e0bc40ec87a1263e2ccc315863123ce3c7a3b0c19f037e0c0417881fd05620cd414889250f1a1d841cf80930006114a3cfc01900561dd43b08ebd0aa63ba47628ad3020e0104158812706ca08d2273c40706020bc40cd815302b63b143e18f2b020e4e6c774824d008e0dac49288690eea0ac409580ad0a72015c78c421f85e2087c046879f0fda139c2a9825b06022474498c06904f2013c48980d6923b01a418080d702aa05740da90ef0e3e11ec23788af21ce43ac3d791d089cf023427347ed8f3e0bc43f6855302fa218a489c887144a06d2431c38120391fb60cf88de8f3f0564203830105e224943b087210aa60aec80e827902be0d247e782b115091c860d0815f147d087e10f877f0fda1c843bf80690602020427380d702aa05740da8f4d1f7e221c08382791f061e7c2378fb48fdb09340be8f828f83) (q (ReplayFast.packedGroup 6 0x1fce37b83728fdb14b42e247d5822206423e4c69b0e791f161ec937e8f8720f435b47c1860e0fca3dfc83f1006106a3d9c5270a8d1ec61e287668f571a2c39b47a18852479a3cfc619082216bc206479d8e161dfc2a0444980b6110a21fc43f003e11223c6c4c50a211e2e07a80b08eff203c413477b8e2e48623bcc80109751dd629385488ed30d6c1e0476787ba0eba3b2c72b0e6d1d8e39487368ec30d6c1ba449b8156126a3a7c35b06e51d3634c873a8e93217c41b86708e8b0d0c36947438a4a152a3a0c7ef107a19ca391c5250a911c8641b87c48dd31c4c39b46e5853e0f0235bc69b0ce11a8637787368c7307ac206461f906e1ffa2e8c8090baa20bc2ff4559831a17122a9c5d30b71150e28e881f0a6f202c29e45238686104228fc30707e113ce3cd873089cf20dc42f44ad8b2a14f429d8121086a126e0de84db03a613c43034491865a524a22fc6e70e6d07a60f480d688a705141ba444d82761522220c317058510de09181a8883f1f24162441b810601f420ac4ff0975104e19e841088030cf420743f987620ece96a879287530a7c34143a3904616ea1bdc85f06ae4b541d84379853e0dc61ad83ba86cf0cf436a435186ae0ec2190c20505510c76041807d05b50c6619a840a85b7140425d42c183a6103a15fc1d7034d0aee417938f0c010a5628780d685271a3c39b429186b20f941d942898a3a16ea126c307076e0fd2120c0650fe64c3493d9311046f002c11d422d810613a441a421f810a24ba10ec057015d0806a5192cd24fd076607f8b2483670bbc17d8f9c830b1c4c11941838c421a020c0cfc30c6e3ed20bfc04b015d04ae08a819082531a5426c412782360d6c0c8410d87fe070c28340dd8a5a17a42e140bb82a2159c0b840b9822206b40c84099845e08c41ae837280e70acc0fd8a82809318a43d940478c7218fc3824015885a10ac382400f81020bcc3fd4007802a003c0248007008e3c0c07380db22763e54042812b060221242399136808f001c0248015008e42a4075913b01ba3e5471380d9009601cc7148736808f003c1bd80078092003c00a804701ce036c00390971eda02140c18301109211cc848409588fa423a003c049008e036c07180b9017603640078015000e3dfc5308f4d020e0df47d28407060207f404a819b04810256203874303e9001e024804701ce038c00380d9001e005404a8053021a372c04c90ca821b014c0d98153153d02560248047001e005404a82590602021407380e303fa02dc05d80d900ca29bc7f390cb020e00ec46f84f5109243448648637166621143d882b10e8a105485f805713350256023800f04b2012402380e7017603640078015012a0434083837d007607f4093805521c20dac43482b10252066c10e820082533954003874d0165049e0398e55000e1cda086c37d1fed02561be9172808f01240078015008e3b7404a8f6d01ba106c82f409586fa049c84240478092003c00a8095008e04340948ebd01ba256c772412982be0554094417b8a4a151a086c047024e33d43b7805301b20e0476681531dca03ac79480998e6e01ce16c8aa4808f0c040fe80b9017605fc0238ec50f863af408380dd08a63b941cf92a6808f0c040fe80b7017202ec06c806501321c8c0bd810708a60ea41d1825b1262061406e8d311f06011c086877500e64ab43a081811666148c30f91bc830b3dfc15f90a082532b4406e88de81330564203830103fa02dc05d80d900ca0614124834905620a443df93c90ef21da451f810715a203840d08041057604a43a48099209610dc928903e830b02ec568872105763f3c15f817d203905fe05d80d9010a049c762817f1dca03ac79483811d9a01ac2d7417f99ea1dbc18084070f163ba449283810eea3b34273810c82eb210c40f85b4824f03643bf4095801e025414486e90525025600781fd009202dc05d80d9002a0254093817502fe0df47fb90b5020e03ac8b9817d21c2093402581fd00ca011c434820105621dd405892ad0e821334599841322c618ac8e4841522d105fe0bd810709223e9406e90b482f73f9c06e8f4c82eb003c0fe8015009202ec04a822d024f3c3c42b8ec4812b066c04a81270e464e6c0ba819d0f8105d61268fec824f02540cd8767024e05d40ac8ebc82eb4e6c0ac824d1dd1049e093939b07f20e143d541279f4a0e147ae409583360a240938767012a4e6c18c412786fa05d204ac28903361d9c04a815910c6049c5688047267a0ac443441759fee067485a41279e1e0e1476640958ba23b12024c00f002a0c440248e2520ea02540ba8259024e3fcc0bd817f1f2a00e403a8759265e0e04049902b030a085c0a990a9037e12b420091b6830b012400a800f012a05d40938ff320ea09640bf8f95007201d41c0902b02f61d649978093056201c40a990a9037e12b41fb818502020c7489d4185860221ba0bfc301010a03cc1c09317205505ee0938ff320ea066c0bd8f95033e42a40a9854282f709647148e2701e61adc37280ac824f09641ec90750622041c01d80750eae1d64039932f252605ec086812702520da41b381d91f2a024c16087c525aa206c1d5817f030a072c28e85b483b341d412c803b00ea1d64949817b021a43641808e291c4e1e2c85489b107ee0fca0bdc259007601d43ac87a9033606847ca80f30d6e) (ReplayFast.packedGroup 6 0x34c04580890de61c544ea4cd38116021c4dc91a90b91274666b804101a602241fa89a7a1e60e0481448e991d227824cac61d23792266474889913c124464888123115d263e38589d0913333a44d3898f243622624c7c995134e335c0208cd32436021c4c785ed19c1334e90d8cd2932b022c04385cd0b8e269c678921b132933c690d898e932b174c4ca4ced8116021c2e34ce981a60fd46464cd781a600ac90b8246934f154402080d30056335c2f692310e2a091c1fa89a707ca339681c8381220d33860bc8cdfa0220e0483649a78baa17744d34cd78aa2334e918808b010e1bd42f885ca8eff1dfc4894cbd8b5248622cfc59f0ef527161a1924091d323a466989c493b707c420649798116021401680190d1a25e24b2c3e512c9260638489ac91d302140438cb311d2228a4b6c085010e32ca474c8e912da26024eac6870d121a2c35d49d186b226b61f2893e93030d641c689d1079226044ea87d9051626b40bc8cbc93a3022c01680190112260448087fb02821c0c38086870d1a110c2a6496d91d201042ca85f50e12034c066808b010a02241c988c919ae275466f89db0ca6274431086870d1a25b428b83f507ca02442808fa699af0f243aa8cd699bf034c1a18cdb87ea102a66bc35907920a2c49f83b106fe3d64816819f0342404c0b08fca99a7034c0f88cd187ea1032666c3cb0fbf05e43ef873098f31a4463c4979888a1362179c97907c60e9c1794cc9810a022419e8c0491370214043889a998b20a49ba4cbf8e621e6c0d442f3810a021c17983e298f3022c042850909ad25e6044897918f2067c0d08fde98f325e404280891e8606747bb48f781a6022c1fa8008913707ac0dc4811892616d23f1c51d0a791f6604580870fb11f5e3eb88108fb3149c2e442f3997e0e147e4900b03463d5a020ccc901a624ac63c82f311ee0fd40204387807201d2020c02902a2486c45783cb06b2226c1d687e30fb24ddc043814b07c63f540ad815921123b641c38085010e3d9c06d8041011241bc01682f104b207f403a8757255a08ec315847123ce420a44dc029198a0f2c44d8150999323dc1798c79125600a40a880d307da486c4578cc5115e0f2c1ac8cc90fd20eb444dc179137e21b444d4cc987961cc244dc08b010e226a662c085010e1c2c3868d251b4e262c48881a10282355a65fc085010e41547e881a31ec532f60448087076236843aa4c058d260b825f6c83d0fc925e60428089010e3d9482b81a31fa524fe1e48bd6913714b42e585cd0e7d225e1c988c8911f089417143e3810a021c1f0c3e3111d0bce63c892b01a6021404382f302ae056c1f0889b07da23dc44b8179111d23de1f2892a913731e4451892b05e60d641f0815b079605e420683d9075a1fa4384873087c300a40a88cb713590bce0148151196e31e449580d311ee0bcc44d8cbd07ea00a40a88cb70e460f9404283e107c607c44bc8ff903423ea21f1cbed1fc206847bc43e1810a021c8448fd51ece25e40d181f120b10bce014815111ee1c8c63c892b01a60f841f682f30722165c49f42f3912e02240438179197e41e4844815905e60f8c662488f980a41623efc7e926b50f8647b8c791256223c451835902f20f2c38487df02b20f841f1871f198b034c045808500f600ac0438fdd21323dc476f839306fa010403080db00ea41ac3ab8247045a20d484e84e50c86424a660c0db255e01d2447c8f718f2223c4954cbf810a021c6608fdc911f4d340b88cbf071a223c1bb8cc382fa104265fc359197d330683081a31ee123de06983f511ed32fe38483cb02f21f7a4a5c51909ad23de0a9840d1296050447b494b8052054465b8cbd02a6048463c892b112e1c241e58391127e147465f894b183532fe30985cd07ca4c0a65ec391128d225e1c888969977174c2db4cb9a11242e40cf8fa8996f022c0438cb58a5a1722659c1e3037125e64bc8595134d32360f1840c929724fc2ca894a991302140438c8783ca06e247bc391071a23da63cc085010e31e40a981ba98f3021404381b8983b147460dc53710c930263bf853a980b3f540d18f6697db06740cf8f4697d7015c0584be98d462f663a9924a97af0a2c2014bd38422084c3824bd18e0a084c1e04bcf81020ba49ba4bcd8c1617c25e0c10915052efe3f6927e97670bdc0e893109757093c0fc821a968704f41bb4b41968217dc2fe90c4968346442fd90c296570edc0c84b2581fa035a58bc2fd059208141534b0f8a5e15c4216870495fb14b42ac4af38d121a342544ad381fe03c47a74ad1890611e48214aa78c86091a049d3b701252a96044830701ad2a7e8fd91fd152f1a343414a8582364922541c06325ad16ce05182e0863f0ba418f85b3275d298600e807894871b141934a3f822a0542514c56308b928961db851e940b0edc3f8466f8cde27ce1ec89b3850e0eea4d8c82310ee266e34d873a92d303cc058496585161a6c899495b815606f24abcb971732197c54a4925924a1042498d37f10ee20cc2c68600925f169c393479f83e21e7a492c5af0c31248e2ea88608577218c2c385d512260f6440482ba923b0dfc81249138a36161c29e48df8b521c9a431c51b10c5221e2ea937f10df1804434c83310ed218e2c3937f0a7a202c43948578b52184a25cc4390971213609c8372908b1bdc3fdc14106e5))) (q (ReplayFast.packedGroup 6 0x37b2086c19b00fe020c83190db1dd23fb486b90e1035e095408690a09c1706342e34deb91fe106c127896b0966382ca5184ab003e108c21785c50f7e216405a81b10a9a23fc4b584b3016a380c46e8dea9c1725ac25987bf1c1302c4703c01f0955380e0c68dfb8b8a1c0c1e04deb92d637ec6f54dff8bf6270a6fdc43912fd37c610c88e69bd701fc041807d010212f483887ff031a379696a8ddf9252373603f808106a12166068841f855200cc255424f91fe106c6e6870d00fa02046f2824f1bbe085c398841f10b1377e040808321b201f47ca896b0f7e12cc6f580b500a6377a6f5c083010201fc83a807d1f2a06c46efc36b1fe5093e6f288ff0836377c3df808300fa1fe46f880d105520aac00e820504960d140798d831f060944463424b80fe020c03e824f1b063db47c18f9f076e092c6fb88c704ff03dc13f424f92d612cc03f808301de02d412781b1076e37aa6f8c8ff12d6106c3df87f91bca377c259808300fa37c46ff8dfb040a08d4027805d1d7a11fc7d74dff85fa0aa401294a49bf701f40418f831b0601ec7cf824b118e09fc0348df90dae2a944768df69bf30c2406b4df7810601f47d28f9f1efe103c1ff894e9be31fe44b584b300fe020c05980b1003a012c02a805305520c1c17e8deb049f093c8344deb8336020c0d78deb049f093c6f6c27f118d093e1278ee904aa436a127c24b049e3c1a6f5d0d722063fc487d90a51dee09840864de591fe106c4b587bf096601fc03e80810956528c019801f084610c421485bf1bca3d9483890730f16118483b4de98c3a1d026f2c07f00fa1fe415682a901a20c1c18480b1077a3dd47b58f630dee378631b8651139d377e4b587bf09661a5a6e6c3d310b3239c3dfc69313b1106e47f841b07a61efc6e6441b91fe1c3442c88ff083625aa46ec3c707a623726eec70d0fde22261ea83d3111137660f886129b9b239c34789d2882b020c03e84151b991efe6e687bf12d5105641f8803082937560c68da69ba31c3427347798ef21fba161d1b5058525ae386896b0d2a1a4434688e713b2274c1e984e71b9b020c04086b69b97074c18884109b930bfc1224dc78406090a6e1c7010c992bce57986828c0b074c302410d807604326e0c35b07792dfe1398b7e9b7f21540b84dbd856617826dbc3d507ae2be26dac6550cba328a6a4cd4923ed36c61e082c9109535262398d489b5f048c4314dab8cc2197457140938072024a2dec11d0b7905fe077817e9b5308141184da78a4e1712312c625006936961e083f48ff3082c3fc409381b6024c03a4d9d823a17049244d9b81c601d26ccc5bf0bdd365e346862709461a026cac3490d260d3a6c8c203048d363e02b80ac9a6318dc6984d8d8dda1b9c2c14d5583f235526c5d22f0c0d361e037806b0dda1c4437385830b55360e03e80831f1135fe0e7855b029935ee23f8485230935e623f8e648c9f193c78b84771e4135d6037806d0e321932327c46b0c9d35c601180170b4a052204bc2bd012d35be14591829adb0f7c39e4d678e061bdc2c14d6388de11ec78b4d6188fe121c8c34d5b83fa1072599c2f11665355e34987369aab092c69b4d51804e005c38884449a9f07543b74d49890a121c8cc464f88ca3c6a325c64f0de6192a5e0cbc120ba06847be4bc1834606747b549c7894a1a024ccc6950156136a4c8c1c71781260e4c18ec11d66067c75f498393063adc0d08ed29307068c0ce8eb492070f6c0eb81231fc122964529231120601bc034846b090a3c924a9c51b0a75240e38b85f0914b1c9c90b85a30be2161406a806d00d6352445283f319ca240c227899092070f7c4a948a58b4617c46a485a70b0a48c437b87151a9e264422789c7130617fc417840d1012078c0b08913114a0dcc0918902932326444cc85ff105a46ac316873a9a9f0f646a7844f1a8a26426a7cd45138d3526037806d00d641241c091169a8b1cfc42ec85d10ed350e16483489a830cf411848618a3621842ff8813105934f60c282e29a6f0bac20e4d3185f208ea697c6210d1134a606886bc9a4b070c1fe92a08b7b16f49244d23a47a08fa68ec3fb04da0c9a68cc5b1030d345e07881af0159344e2978d0f88621c12683c0cf019a108c02d8034998b33143554d038e2646c267fc1f30a16185267dc1b9037a04449244cf78b42184210fc21f040119e633c8431095507a628581e90c2933ce035806903e205a2678c72d0e6d33a6294844299bf14b42e187a10b0520e62e98cd70dbe19b441c873a99af174c4d889f899a70f5c0488cbd8fde200425f49f98ba616d24f3c69501560b8246ac5a50ee9232e02b80b4821f022c044810e9193232444c8cc91196235432d89e69197232433086551195232644c8cc9197a1c544fc88c913c132f644c8cc9246232f44fcc9f90726235265eccbd1193197c4644cbda46227824e8c0390215269e0428089066a089416e4899913224aa4cfc3d70ea523b6306851291d3057c20848a986fe435244cc89911d2335c45485a92432338447686650082034c38a88eb0d7a0fd435183e520760e0488448a999ae226c02080d30112267c65e88a905160fd41f289a6933f335c2cf804101a6021c4e885ad02f216a490c8ce107ea17cc66f8cd3051617744cf4cd38112021c832837d20dd27461f289d10516334c65eccbd19c3) (q (ReplayFast.packedGroup 6 0xf445ab488b943e0f445b044b183ae069222fc45f11e60f44445445f87aa0f34449410b811a1cac045810b164a12c422f816897870e346284169944e2cac28c8b2513a204ac3958b63165e07d428c8bc90b562f0c19c807902d12e9e386837b174d2f2639587370dd62d2c66f8bc30d9a19225e1c2e5040a0abc5d9c3090da52d8e19e840a9697082c18282ae964b006c0c84a2781a20abc017819093a304440a4498783ae3082455cb6307222e8a258c08d09b6128422241b38fde217c41e92d507621d9c5b0410b811a1284395808b0562063c1db829b0e6e1c3c0858907006a0364258810101fe130407d850d05ca25ac02c822712ae0bec26381b31156068c4c348ab9b8a11fc66a41b39a4e331c69d8d3f1a4206cc0e8806104de22aa17dcd691ab2332c6b58d5303a2018413782fb115713bc361932889631c3c26d805b00ba014417280fd067e0cdc4ab82bf0962131c455898793fa295432f8a529157068c6e7848519a9131e091870f1b5629aa258cd691aca17ec6a342bf9a6a34ec2fd8d1482171c3c2598017029212c426088fd057e01bc036806900be1c3c263804502460e3445540459ad235646ae8d4d1abe332c0e8804505ee13ac06d810a898f01b40358d271a1a0e1468d44b19aa2136a15fc38d130d03866b48d651ab2353466584e101c2074417b89d0811b128404682cf0596131c26280a901460afc258497b97161c344bd870d14322e8451544b1811605cc395828705621cdc38386e1120e2e2c258897b944e0dec5e144b182e61b84383828712f62c94258812306f628aa258cb2b01ae0b9c18483050faa07d46b58d4d1a9635a46b28d591aa6351c277806503a203b41ff84b092f72cac20549078532035a370c8fb113a28644bd42bf859602343708907057d29461f2935b14634eac39e42bf857e2dca513c3c707aa289a1fcc70d10be0dec41b86b717910afe386808b165605cc143848b08162c941fc86d90e6228c41bd879b057e2e9a1fccb25178e29445fd835707f20afa595c3071656008c06b49078116063c14d897d00691b8638582cb011a05cc14389070dc2008c0c78aa508162c945a54bab871a28ca518c37b10be28c441b86b697430f1c1bd46e182921b825a5ca19165b0dec5164b25878e0f541e68a22954f0e5c536490b872e2772370c72b0e6e242c370819094331c2c1ea8123197d1b8604586e092d70c2435c490b9656102a370c70f053600d40fa8d870dc225ac74c490785961cac143848b120e00bc011818f154a0abc184890a91ef28645a58b630796139a370c5850dc217dc2fe8b410a723faa370c8f7231e17e486043b18ce61b841d88b5092171c2c39b86d50e1e102c485490785962a9c4834a1796a20f2c50e47678ece2d4a483cb2b0e6e1b54592870f16561c2c143808b0916103c48380350536242e5af8391121527ae1e883c5142d25ae6e985fb1d45242e4f5896a920f222c48388f31216075c34d8dd6954f0b2c5534b25881607d2553c309269d290e5a983cb143d27ae51083cb16a925ae5d18ba109cf139c35b48f78a7240242fc8fe8801f072400748dd8e6a34f2465c2ed1a39231e0768a42911301945d9485984ae2cb204bc043012d215e2398d6090731a6c41c485383963462427c1e510ad211e01e8baa8f7f0c0459247bb81d2214a399c4e5109d1b261868aa688370f7c39f427f81b6211a127c07f0e521cac0418db323f636b40408da32776367ca3a8db90df21bc46f0424b878e37320edc04b13d5060618287ba821b1cb447b40b38cee132416988591c110006000868b08362762000c41b13b2093c00081db00fa02040418f950d261fe46c188ff13a625ac39a8733016e002c13f80b3030213c43648bb109763f0c7cf87ff04ae4b540868b2d1c160f4c6ef40b380fa02040418f950d261fe406882a9055600741028f8301660d14125427f8002076c03e80830d2623fc4b5827f030213c425d88011bb909fe03e80010102020c0ed8f950d261fe403f8f6d11fe034415482ab040a0edc7c180b3068a09fc6fb418180fa020c7de81811f6a01bc03e808101063e543df94a50dad060603e808101063e5434987f90896360c041807d08da3af403487bf0302192c4e747bf80fa020c0408f9500f637e22ddd4a30956149c211854c83b70004040807d11fe25ac259824f08361efc0ed841f0106528c2558e03084610a446e8f911f2616ec27884bb1bca1ffa2ddc07d010211847cb441fa94612ac019842f0ab20ab20edc8ff08361efc44488ff12d61c34041807d03b6107c2788778883f000447f896b096601f40408f970956108c2148f9108c23e4a0edc8ff08361efc3fc89d312d612cc20f8309095610a40ed441f92d612cc20f41db8106020432589cf1ba2026a059cdf1118d026e30e8672800323fc20d824f1bd6000407a80f10c2a03bc07980d10f7e25ac2598083010202cc04d81db227e44ec6ff90a883b703443fc82a905560814125410d80fe020c040881b106e19cc4d586df0b7502ce0418081119602d400e82a9226a3c0c23c913a80031efc4b5800107a6239a000c4b30162015402580b303361c3405b8001018201fc041807d0102043489f907521b23c0c0d78df1215201d43ae87a303b617ec3bc410d896602c402980550096007405987f905520c1c17e810d1be2) (ReplayFast.packedGroup 6 0x2dda515c3971815267608a81928b1703fc28c45378a5e49fa1b4cd9f052e0a6402291fb09161ae414385430e5a46cc39b87070dde1b9c3758a49133a36bc1b489ed07aa29321b4c6e70e0e28ac29b84e70b2e297428e83690d6d14de1ea81230b161d0429b886494571b9c3838a2b07aa298c34d8eaf0bba296c6e6c5a10af136be1438daf1b9a27b41ea8a529b9b0a1c6e68a6a90870d544214dcd87aa048c2c58c830a3a14f4406883d0136191c650458b8b0a162c2bc89ea9b5f29d41ea8a2a933b31348d98daf14d246cc1ea812319021474432885f1016206c29e82890b0a162c0b986110af226741de850b154936be6478a730a3a0f54091886510be202c40d853d0b6a16142ee857918e529265ca8b73172e2e1435b869b107e20f44118875051236bc39e45439b9a1c346e88a490e1a150c08583d514c9150e2a18dd3107229721b4c83b10160da429e4dd38e1a0f540918a2b0e8221942ca85378dbe14da2a1ca6b0e1a0f540918a2b0b2a150c6414dd1989a324c534870d07aa048c6e78595183a32026e7cb9b191d37365ca8b8b172e20e45c24db990722e226d9caa7147536be1ec8173077936b62c985438a8635825cfc5031b152e6e8df8d60971b2e345cf8b77170e2e6c2e98d61119e368e34e873a94972de441c8b70949327b41ea8a491495367e3878cf09b0f1c543234d83879a27b26b8c5d50abd2926524883914a530ce2e985d5186535a634d86a317390e561ca8ae29ac314744fc453b8a76157423085fe9abf00d41b18d598a621c126a8c05d0889351e6a38c9a9a9b208c43b841a852f011414b4d478ba6323a66fd1ab083532fe2ee8ce4974f0e5c5fd4b55a4fe00c40c94a8987362a4a47dc509040120b626286d8852f0a64045927f004e108c14b946109b50a5e04580a301ad011604584a1008a02ac0708d4b03ce0a5c0b98227905a089a0f4c30703d22a92416c8fb0e1a0a1c2458ba1105923ee14388fb17c520b641683cd175d23ee3868ba0905b1c342738be4844f022c25080ab1a96089c14bc1bb0372171429a829705ca081402c8cde852f0a5c07e94a4844f079c0708d4b02e60a1c113882d0e162dca416c2870916131c5a883c516bd1d9e6df816e844f2ddc5b08b530e160f143aa876683cf352c14b80ab0942022c24d822703ce23ea113c2970156256c11381b889370a5c183849a852f009406a82ae844f062c24d829705fa089c66f449b855e035c102833b05c9089e02c82e481c302ac25082870116352c6a38173031603846a682af19be0c1c17e82e5044e102c5b98bc5078e32fc5d340e1811612846a580ab0e560a1c2458173031635341578cdf060e0bf41728059044e01744cc850908161cdc38780e109362a22070c70f01c22e5224dc49b078e0f3454d8399176d126e41683510fce20cc24d82fa905b2ebc1cb8be681c32f8c07083c706a220b424dc59309352a266a88b5f078a2a241cd8b549aa31c2c1d84d4d804a081424882e49a9706346a3d1b30b89255e4ab809a93c7278c62844c7898e1d2269ec123122501160228b2c9a3b47943284cdf855e035401a4bc9945e100e1ab840297571c2c4138d8b101e13c491a853a965b171437687649457139c65449ed89ce313a4f5c4e718d9278e1cb8bf891ef1c3444fc123183522761c48c188f2b29b46d78c6e898f1a6c5cb445f90ea1cf21fcc06902cd011602281b38366117c59289d10e56122c14381731456022c5138b2b12d60fe439b437b8e1a0dea1fcc70f07f20f1c1ea8baa87f31c343ca8b2d098e048c1fc47958e1a2f24263812306f70dec5e344c79ad2356439c8d6a88bf06cc250872b050e022c2458737113a1e544b5845f0536063c263445f802e117c4be89d111ed1e5644e872b0e6e0a6c0c781b30942022c28486110c2a1e5406780a30f8600d23cac1d30b0a05cc045890700d201bc22f8d7112fa227c3ca81231abe119c665489d8e561cdc0d982870116122c67f8907002e274444e896b12fa23dc1ea889e92af210c41d48f780da1bac373806f0ca21c3466f889f13da278c091869d1ad5227628481f10c2906ce0b98287091622744ab8a2b0365222e34e873c83672dcc0d9870b13d623dc44541b396e61c2c0d94a2b944e14240c8802f00460abca5283090da9255e045889d144e2cac47e88fba94a102a44ec4a10116063c14d88fd098f241c01a850b0146185426d80fd098d1f0e286833f0dc3136c263c05d05c9042e3f787c31929038664d805f872e303a022c10b008a05cc1438b8b01c2017a17dcc97072e3032070c3c707aa28aa046c6571921017e386837b17b50116085872b0e6e3114387829b076e063c085808d0942022c25982b101c213040228907006a036408080fb0a1a0b944b58059044e0bec2638956808b05cc00b805f00d201b403788fb113a1b844e8812300890386387829b076e063c085808d0942022c25982b109b6347448380351a0e017402882e5067e0cdc4ab87fd01c234860918a6481c334246a6806501c134760b9801700be01a403688fb113a1b844e8812301c1346e2c292189a330e5c628482da5aa20b268ac3c707aa28ba1d8c7310fde1fa441e83b09a1b139c60b4cdf8fde1f0c4eb4cbf872a2b025e4c37b145d1e5609185410f2a0692479cb5f07a22872449c89307aa0f3451b48939436)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c02022c08b004e37ec07080450216005c4e891d900d60fe2085c08b004e37ec0c784a1021501162848cf10dde0eec02280d507e5011624881690089042e248804502160b7c1708207098a0eec0b4c30f0da9042e2488035015302a417040e1867a20b41704045892216cc06b402781c205a402281b3004e042c4bf4027836603840b482870916009c41d41b381c205a4055804500fe01f40d98b530a6e0a5c28f924903cf3d9c7ba87391ee506ce0708a4302d103860b4804500fe03846a581e7044d05a610f8169008a0ecc143848b0366139c50b83b0836705a410f8a4a82d306cc022807f043e01f41bd84c50e56022c39b86e702d234421d9c07f00fa287c48488a7130a24cc21b83b304950dee0d9872b043e0114143848b0a1614fc2738b2f06f5139e386854309ce27622a1c3d5078e22421bdc88d06f60f2c478453f80fe01f448488a714322612285c045043e0afc596828700fe01f44bd808b144e2c944e881f5165623fc4bf88a1129e240c49442bf867a1b6210fc08b05320afc0d994830a160afc0d994830532087c30a41b383662cb215fc72d008a01fc03e853f098a0afc6888736857f0afc5aa453f857e150c143848b0a7d150e15f927f0846136c16586d88a7f367c2a142bf965a0edc0c784a10536011403e808b057e13146788d3b1a4e220401a89070f8625ac39c8d3e857f2cb40c784a105361cb4022808b0a7e220401a89070152136c02e82e501fa1cdc03e870f057e0bee17d8b8a8a7f2cb40c784a105361cb402282870116122c597853f0ca200d448380a906761b82328c88310fa21fc4be8dd310f514fe59683b716c5131e331865715b9100e2ee93008743175462d437b898e0d463848b9880bf23f4485894c808b01148fd828709160d44055805f18c614dc92481bb0372078c0f2816102a615ec085837b07421c344f683c717890e862458a4886f70a1c2458b77178e2fec6238c41275a30dc8d088250fd20f745de410ba3f602ac29b9249037606e40a981610af607940f183a1080602ac29b924903760484143848b0e160dec28e810b09ce335c1e68c0c8217042c1e683c71769042e3858d0d021627ac5f283dd10c514de018927e880702ac201853f169e122c29b8a2a8a7f02ac32882870916320438580ab18862e345ee440396a614fc9d6870b050e1df45f78403183d1df60558b2f0efa05cc564477d837606e40af935d0efa1e0439c832288070f74201453f815614fc328c1eb19f514fe5a98b4b23f60a1c245870b01562e3c32889ef078e2f745f785d3165e14fc5758eb093df1c2c6498dcf165e1bc428e80ab1a3627bc0e98baa8ca332c464c8b2f0ba648243788e891c2e3ac43288caa971f2f545c6cba102e632ca1d0c3a101562d3e0f28cfa8a7f2cbc38a86f90ca10e861d08b53169602ac8fd848b171a2e145c7883917150e863858b53169647ec143848b171a2e8c263853f107e208c59792090de219446b48e63170a0a246b083a1169d2e363258b8c951b0e6c5464c63808a017c5254aad872e0e645564c0f8d4631fa5d3c36916b914de1cb8369181d126e00f8232852f02ac045833d0936078c207405f86a20114143848b10760a5c013c05f174e009c38689ed079a2fe2013cba70a6e017c41d8299050e122c1bd80270d6e0e5c60b4bc98722305a5d3c53700be0a64a418287091634545d38c3f189e20e46224ba7a9063454055848b174e009c35b8bc8988716540f189ee97930da464a4ba78cba320a29bc05f10761c3414c872d29060a1c2458537174e360c5978bfc974f1cb42458b2f1a2a3164621883918910dee386837b079a301a29bc05f05320a1c29b49ef8a3a02ac4ad81b9024205cc29e9213051114de3968b2f091614dc01386b7195114de3968b2f1909017e41d853713de2e9c41d853713de0a6405594830116122c5e4836900be07942858614979314dc41d8a2b13df0a644f7865d18a927be05594831a2a122c6408369192514de41d872d1b7214dc5978c568a6f0a64386872d0156122c4f78daf0a6e2cbc60f83cd10be206c1448173190d14de28e870d015647ec2458c9b181e0f34432885f1016206c14485b502e617740dd8c6302421c5c29e85850a6e15e24f7c51d0e5a122c59789ef1a2a2f2464d4dd18a5e00d26dccb2f191d36be28e8bc98ba6358440f881d101620bc2c986010a7a074c090895a971f0da45c74ba3974636e45c8450b8a16035a41dc299050e122c5218b95170a14fc0138b728a7f1adc5cb40278a3a02ac045848b107620fc4058823051205cc0dd81210a7e10d44cc927f004e2f2268ac08b19fe035a605c39116bd2f2694581b894870a645214b878a121b42521c08b24fe009c2119461133112b60f081b886d314746b0881f103a202c41784ac86a30da41a88a1707aa0f1c5164a1f9a2a290a1a8c04506d20a1c2458a1f14960d445c38bc897c71c642bc4b878e1a139c6278a6b170e2f925e4c70d050e122c1bdc4e719050d461b48a1f050e302c1a88a2f0e1a0f945e44351850e122c5f1817906a21f9c411828906f5302e0228c8092af18744ab4b8782f20a2490a835094972d4c36982fd14952d4e1848a4a943f0da402283b1850e122c5b9870b10be206c50f83b116a22e140bc8a1c943f2d4c5c38a1f02f20a22525c2af006649fa524cb6f1496) (q (ReplayFast.packedGroup 6 0xe3460544498a8e1dd421184488b6b209c0488799100612f625e81a9086a04842a6443196ce024457a439b8b3a31ba085c52700ba01642a6405f8d222cba013c0270f021a446cf4027804e1e0402f86912906022c1cd810b28c210c2085c3eb0612042c1dd44318d221b641a380d68737017c348843086cf1a4c1b341e98ba606ce66f885e804f009c4f1802716f6017c0d9879516ae1e043488615073607a20d9c02700be2dec5ab878107362bbc1e781b28737009c349839b06722a321ccc3d3104d009e02f80270d22528a100c6f70c8d06ae1e991be804f367c02f81ab0f2a009ca51861503d3520c045927f0402007c0788cf11a2e02b437783c103d20ef2022c4231aa1009e0d5805f294614240138045133202ac2118d5105c50da6351873a835706ac02f848b07320da41c68b3d07a622821b4cb992946122c50e8b85171635842e983691046131443b874d0da1142e1c98a948733017c1cc833d29460e6e022802713cd0e6602f839b29460e64022802713ce0ce41ca43998a16011401389e706720e5c1cc450b80be122c02280270156279c1b4833915590e6e02f848b294601141cd8b891b5e2e421cdc05f0916011401380ab13ce0ce41cd836915122e9a1cdcb5b07362a420d5c50b0356017c3be819b172a048c3e185b5192632042458dac8f2b1424a51477d83561cb45ca8b2f2711142e02f819b008a528a218d4830116224a0d5c7950f0206ac1ea812300be1cb421885090c221614597870b183a3212218c3d502461c2c8fd848b114249fc218886510be202c41b877d11f61a6433686df0a7a16143bd87af0a1523ee6c38c7f1b5a3242450c70b192e2e6c642487d81e202b23cac38d03551e0602f94a2872b0e5460c47418e2e1c122dad27f003e23ec67f80ac89731b9c37586468357066c02f94a3008a06ac1eb8af48357017ca51870b0916217c40d8b850a3a35842da8b8b0bba142467b8b7c80bf06ac626805f0d261a4445081ab149a1d0425c81ab091621f23a0c38d09732dcc0d5c05f0d221a4c24588a1097229a434886930e1630a45ca8b390122048c1ea8a190fde209c0b988010f32203c3f684bb035631ac27881d31226185464944b980be1a4c34888a109721d043ca83d30e16122c3f7883d0efa299c1c6921714d912e63c087410f2a017c34884b88f031d043ca805f0d220f4c385848b0fde20f43be838d0f011e5602f86930d2222843a08795071a485c59e479589161c2c3498a11166e0f543ca474180be1a4c34888a10916241c5b38a1d07ae02443858740920f017c3498af49207175439d48a1883e380a02fc72d165e017c5e188a091fb166462248f38686102a450c05f16e522462cc8b1c90674f1c36c453b90662064407853a8dc31754980453b8a36175429d455f8dea48c2256c37f0abd089e3858c0880bf12b402f82271b3e29b2256c38d00be1b82050c0a10959017e02f88911142022c1c58d9f113a229e4ee8ae30686102c20883eb246d228602f838d1121227e9068410912322445ca4893a41a1b4a448c48b11221c2c04588fd15ea2d7c1eb8cf10dde1d4c3f7920d10e220f436986990ce227cc39e489187a21c2c1ef8be917260e443a4cb990e2a1d22441c3450662035a440c3110da521fe02a80b490fb1c341ea87ef107a1df46289217189521ee37b92308f870f54385848b16721f0c614483b8a3614f2416c42f1a1d1f0e04887408f2b1fbc41e877c8f0330b490b8c268eff485c59b477d8c3a1a8c3364749a4622e623a0c827100610e425e46e199e21bb42e2818d143919461e98b128a870f3c57a44b9812212e429fc5c5085e12aa10fc091104e200c25e405f843e089c02f853f0a8633c437785b387e60eea1ccc399155d150e068832d09560b8400f80ae8a7f0cf416f82e100aa4df405744b982e628621d8c3931515026e142817f05c9017e29f872d00be0e345978ca680bf14fc3868287043e0dec113848b00be29341ea87410e9237a430d86991896361c5e1405f80be14fc386833d050e087c113848b0972485c04d83b107aa299c1aa89570a36486c52b409b8136309a25cc05f0a7e0a1c10f822709720ec41ea838d14d90ec6386848b076112e61c68c2c81370a1c351809b107a21d425c453f80be23f419e86d90826102c07f8aa489731cf41fcc3d908150ec63a488270d32200c1b384f10971017e143821f06f6089c24583b10a860ec4113853f00be14b41d88287043e0dec113848b07f216142bc86e719e10fe61fc93890e1a1d0441386df101e14f40918db280bf0ec4143821f06f6089c245805f0a87224c5fc870d189a37a462587410e92186c34c8d871a31017e1d8822700be14fe1e683d51475017e3968b2f00bd142e648858718d10a5e19c86d880bf0ec4113808b052e142c2c286130c2203fc02f89068a171c342858bff1476146c44f450b8a16048c553450b8e1a0e5c63784e78a36306a14bc70d1b66048c14b8bff0efe303214bc39707be0a5a1fcc7170b4615e21d9c4fd1b150ec6245821f044e0a1c5b9837b19e21b9c37588f3172a1c2c3a486990d46191c5c9437b885212aa14bcc510f2a325a113c18d0b8a1bb4678421f804e380c0224207871e2a620d9cb6f16ae2dc45bd85d307be4c0a0b4c3df0805011601380450782042e3778cf0808b01145aa40e18ba6) (ReplayFast.packedGroup 6 0x284053870303d21cbc05040a7814e06b459e867317320f4c38680a1042a07a664285d314321d4c61688710f3e266c65440a7835a2cf43398b9907a61c3460c81e907be029c0708c8483d306b460c8b3d0ce62e641e9870d16da07a4642467386b619ca397d21f16c90fe61a183f88ca31c6438286258c46189210ac2150ca11b8621d854c8dbf0174221869f806608c2339ca210141199e37185b6842b2a240c6884b11260f043fc82148ca3149c5b24633844208a401a420187e60c3c185864a814306b464b8b3d18a2329c38580a10e060d4c377870106b60d845cc83d30ea621c41008c850a3a19cc3198a1e8403329c0c685590b9217341b4899b0e76328c65486990f2a0dec10040a1835a31443858ca7167a325c0508c850a3a21345cc83d310ca19cc50f8667108502860d68c9701423064628870b167a27840c68873077a0f04425889317320f643fc821507a61b8463740a198a21c2c59e83cf0ea621c4050890b190902864ee818d077a0f0444983d900664dfc637852d0b922a9405084aa842b06341e08213006614b42e48215241612aa053c18d0e061bdc5b285c9196e242406a80d1014e12ac1bd801f155a02c40dc855f82c22dc220fc69109b506ce2e98aa7119e1cfa0d6c1b3035a1f0c62241ad883e1c2c0d98c93166231dc28e81ad17160f4c1aa8995242e32420d6c1b318ee19441ad921b16aa31841b98173035a4d342af465183663034914861d87122e2a2afc5210bba2ad439f441fa436107a053c18d0942029a20fc18d16ca2dbc20f41b3a43606cc30e92290abe1a7c1d0870d0ca11a7e1d081e30f8610345b983d90e164c02328cb1d2601187690d872f036648a42af83a10ca2078c20683d90e7e21c4404881d0d3e0f4c59c8b230a420d54428861d0efd1a7e5be93b302e606dc090813b12262dca328cb8507a62ca22afc55f16c9150e437873e8367486c57e869f0bd6150c3288b7b24520e845bb81b30e1a2e5424986df1d26009c5cb4b7796ee2d9a5bdc3a124522e145bbc70d0365194660a8bf3180e124c1d08a1929463a4a2a1c6512452150c5af4a4380b20f9a50fc5d30e16219a34fd21b0d3e05cc396805f15fa0e8450f8c1719062e346364a1f95fa1cb402f869f02e60e849148a1f14862ddc5c68b2296ef290c1d083cf16ee2dec5be4b77a766208c43b88270e761c3434d8b9494870e845948c81170a0f3c34d870d10cd287e1d08b13180e2d7c50f870d16ed287e1e98a43143e26c49d94b8d9a9a4eca5c4c5d30baa317234fcafd0e5a017c38785eb24520e8434f870d0ca206cc5bb4b7b8e1a0e840d94b778742305457c8c168d3f2d7c57a8b97172a0f3c18b869b0e7621c43a9870b1c8e3ab45b992210d3d19461e6865095fb063457e841f0e2e32dc29685c906f612ac00f8909155a034405885a303722dc60a9857e883f06345b28703078217c420f4afd831a1c3c5b88717196e2bf429685cd0b9222942508b77014f029c4f14b778e5a2f444494b71831a2d945b7c703112602841de83c1004a2a9220fc18d083e171a053c137014e06ea5b6c18d16492d962f88558969f06345a74ac980de035a0d5c1ab15912d862f7857c96b710e48c6918b096a3eca5abc389155d2cae1868d2290e706345aa481f86b621322cac5d30a3a0d6c2ca8b2b103e21cc553873f02e60f646e04b2b90162cac29e4b5586b62d3e425878e965b46fc56445d18ba2480a595c12106e52c961e087c107792c761ec8c8c95f31a6c4334af78712300a578c20513092bae0f18522959314742db4aad836e06ec07880b0954f147465d43b187220ec254cc59917ed2a465488b910b262dea548c5990b2e2dc24a5c085011603344a54a778a36089a534ca770b2616645344a8d93c60eea10ac025042a0a8406b4a77951a165c53b4a8d986a16446244a8ba3ca192a544c0870056224a53bc58918cd29a62c68c3a949701a403682828f8704ec2d387c30a91292609d922117d606ea521caf1079e2d62515c64d0c8e08f435c4a2786b628860a28372840f081c5b24a1f95ee0f3c5b04a19892619ca50bca8b079e29da4f9ca3f02cd27be1de83bf0112278a4f6c08701120efa2fbc5f722fa17f485d45f78bf217dc85b49eba17245ec2fd917e93c70d841b1803493a3021c04281ba933349fc26c498585fa0aa24bec85f103646ba400c42309551b7e24988388cdf1874351866f0e7919ce42f881b0fde20f42e9855313f205cc36f867326020a1c400497b87be1f224abc16108191f0e37a923a8893197465244318d2633c2013c02708621e7ca5143a18ba60e82218c02708621f0c2d38448929b0f7c9bf443188621f0ca51490b8ba6106a484c3f3241d241e02980f3015923ee2ee85d318cd22861e781b284030804449c3c1077a0c1c154483787aa0f4c508480187b20efa3e1c0270f3f1c443cac69119e11de6240847b08de46122dac5dd18c112f638083ba8863009c388848b0a4e37542e2817319e21a4c3488431097a0d445108b6d15f236dc2da44bd8862009c6ea8a6d0862009c1ea870d0e2233c43488693167a30b40488c2d091611242d28c9709fa1de2218c0271baa0e3450e838d0916009c29385c502e61c4467886930d221c2457a843116ce0f5c3f7873110021e6c25e44498a4e11223c0c5a50f3d1df638c87048e9b))) (q (ReplayFast.packedGroup 6 0x1c7c0d5457f8dd61c4439a8089003200b4042808b019a32dc34384451332144a14ac57f01ad06ae0d5846f0902121c23d8585052a291448887130e1e1c442c2857f0e6a035c19886d30eb623cc5484add8e221f6a522c71100ee33ac67c850d087d0a5614a80770a1e33e214ac9110afe1cd48f081210dce1c443768509087e39946758e2302fe34ac14a81590c1a15f214ac509122215fc38787350c2637142f48295034647f41988a451cd21b4c3578adc9c470794309857302d506ae7118e250b0a048438787070e26164c5cc8c97024629b40f286130c3206f40db85cd0bd203d40b98c850a2a1314266812903562cf2712c70f0e223142711c7110b2e1974627498b83c605c2488c1210e1e1c4438989d11222262a710c6ef1c4115fe37386ed00d601bc2bf4e2197ea010270fc71f0e1e31ba70dce1f0a72386a70fc5851c36048438787110e26165c2c984871b562e6464b8ca9024629b40f281bd0c32076c284843f19d5386e38787111c36198c6284e1b8e222b02463c0ed118d386634786210d05385e14f82a50461385611f820d23f138462b187889a470c2c6914e0f8faa17225a2c01d16892e861ae91f881df14b45d0404b809603ba706c0550f15382e02d8546980f254c28d9210902314844084b198c42301a436c6ad03051b6e185823e896f0ae425b8b188cdb0c24157445f88be20f433687c90db621b26ffc70b0ea537ee6fd91130c5a447a6fdc6310c5e465a56eca730926298a32fc65f034206747bd465f9ed2068c82d46598cb23d2a267c6b9099e1aea32ccfe5033e3f62329c6531bed086610c8b988ca71964570865315b9196632c865f194137de5718661195137c606b802b047d37b618786b883bb07743e8c7a30fa137ae01684429bd32f4c1534de59e4a16c478f4de1838640326efc1010a29375600d8dd49bbb020403f8f64918f0bbc93488c69baf07ec159831e9bab00c42214dd381f210426e7c2e9064d36e61be901899f70e0467d4b5d8d1e2cba4f5c38f07162d722fbc5f713d536de1058305047d36ce21484949b5f0034009841c9b5b12942e445cf8b9e18026c5c30d1b21361e43d91f89b0708f406b4d6d96aa00d409783729ad3188c22b864c9ac31cac5974d598e061bdc2be4d4b82820dda69fc6210c91349e25385c284fb0c3413e4d1b8f0e09f268cc72b0dd1345e02e8baa9167022404282dd11653456101823e9a23022418280d69a1f03ec30485129a1b19f44b54cff867208d24e0c6210751229645289c08abb146c2ae48a58baa229267dc37f220133de1bf837d204d335e091854099773b1c2399020996b1a4c19e86d299670c442054cab87520a7c25e43a98d1e0ea2258c3d10961231e17788c6980f1a2c6034129815604a25a9c67d16a5025e06f809686a31c341a848cb85da4dd43a888ca990f1ed43ae8075000a08ea4c8c07f132131f6027922c98d70cec19580d698cf08948fc4c6382a20d7c1b94c5f8b4a152262ec2250f1d311e2d28dd89067075c30046d190661b422ccc5910bd2165c2cc8c469887174c39f4bc7978e0d2a620c0850116136261ec087011617225c6c857171a3c7261bc3310d621b5a077c0ef016130d60b281bc986707ac2914a1994322ff2553caa72296101485c4c2987ba4c024f9c9f3036919063208704983f07ac0de4b1d82c60a0a47dc8fb163a31f260ec5130dad30462978432865b0b8c172832d055d302627e8c038baa489250cc5891805105e2cb8a18874b17a43f64325882e0e941924c078d5a1a0a5fdc7191ab12fde0c08bd497eb021c04483c09757022c5d54beb87ba0eb22e3ccb50be2171a5eec5cd0fd92f5632589950f112a2e4ca8a8a97a3123c2e34bc785fa0c0c3414bc385fa0a9a1a4c30106910e969439255056e0e925dec20505592ed640d85529757108c01a4ba7867a0b925d1c307055d2e8621784a897371c0c1b94b918a121e2a5c7c55b13212e362328f2296f72b0c2c98ada96530f7c5944b7788422d525b8c0bb02cd2dbe8a590e5056644ba5b6c6870d5e0a9a5b2c13300692d561ae835f006926be02b89ae966b2cd42c98b20969f14b42e14b3987be0f9454d4b2987ca2eda58ec5d518bd2a266198a88875f0f741e2873f27560eba57ec5130da906ee92481ba956b04e41bb4a3187ba0f1451883ae95232a441c48a9995322ff42c98c109533165c54c4aa787f60ff48574a89986a177461e4a2784e209b412d8eee83c3078406b4a21837205840dd43b187ba222a1cac4fd0729081e1d88206872b10e42c9918c83670f7c0d94207872a081a1d8c38d0761287e1f580d68ec71a3c3b145918b2e164461b4a198b222fd2261c4c30e6d265638c8648921728fc0db4909831a1722467c4ab0b9121ce06883f290df079430c48518dee48623e1c42109291dfe18083f28e5f18cc8fc46738d2e1cda2cac5dd0a422ad439d41ad879e029e4368d6c814302840d68c970b2a0d6c0534595814206b464b884d014f0e345c540a1835a028465380a7144e06b40508ca7189a16540d680a1194e21cc053459599021654053c38d17290286053872f06b619cc050472f814e0284426867383c60e3410ac393152a148c0f4c65d172d029e05080a701421d3451080a10e9a02845a7839117f2165460340a786b61d32050c1ad167a19cc5cc83d30e1a) (q (ReplayFast.packedGroup 6 0xc047a08a8b1e8a07f4310825704761ee43f586ab0cd23d341bd84c108f63d222f0c00f0d821b0c7a78f45060221220eec5e107fe070c0ee466b8cd6160a4d3c9a71e3a11b48c649a788c2119c798496f87920d645eb43978d260ce41cb457187be0f945d745618ad21584382456d8ada15c491e4961848a364414249558c8611721fec3fd1565254600f91e6928f014403c494386721c3c389833d040d015e02b8adc926b108c222492d8d5a34fa133c26704e23b9a490ccf719c9245e380867b1b4924362f7804101ad240623b919891d70074472c03308891df6292877c91470d0c142400f914624041c6800e91470f6c007839112a1225e09c89d090f7228c44b887a9193022c04484ae917f31e4020488f810a022444748a3810a022457f4897803200ac67f823287b7003c32c8896821f0f548e1408f8c42479a007c00f13c10106395808b010e2f42007c00f005a485c8f340218d1e043a007c0410ed224ac01080410cb235cc007807107b6258404789548cb31da44d3889887b735cc0208021001e01c41fb83db13c2023e069876907da00ac123808b0112021c14083e5044a22fc918871719c2023c2f986bd1bf619648b785b1114623921edc0d300821da41fb83ed1ae600ac1238021001e01c44f483db0502232411288eb05162794482cce12461236604580891a5d232604484732251230637b87010c8d22f64cf887090f702140448c048083008400789e110f6010490b80d300e20064015824705060a0467f88bc917f420c3189066917b22f432a8389121922f61c48904808322f448b80d307e200ac020923107ca1c5438b808f048e17cc4a18cbf128d22f60698089010e0fcc1df48b988e635ea43dc0d30112021c9188d811345008600788d901a621ec044808707e648c437b8717011e0f0c13885f30052054406983f3004203346f888bd1172230445f83db197d21ee46480d30112021c4f6887b1b492366007827111b116de29085b69147248414589b88cb31964317862d21e9196689c863121f10bce5e08658801f0bcc00747f3866a2262179c2f313c1123e37b8dc285e7034c044802b010e48c439381650dee1c540ae81631b4a0f0c1238085010e06d445182f3125504263938163020f1fcc918408f8116021c37a85c8801f35cc247892d001e18c491889e8801f034c01582470112021c7768ed5001e1aec35e89d50e02369477889ef07860e9c1ef8916801f034c015824701163bdc27280851d72021c76a80891dda019c6f18efd0c5a27a44f286850d121a3c3468701243223ac4b78da5020e0244047800f1de1041e0438ed5020e042476181571d8d24b637986f701a600ac1238089010e36941e1892d126a2756069808b0112275249ac9e5126a18c41f28ef0925b0104069802b048e022433286bd1b76376c6f1863107ca24b26f1ceed0cd23bf26edceff0cd23c526ddc0d30056091c0458f0f1d9a0e1477b4d818dee36926bac55102a135ce90b89e093df27b466449a393da0c6444c47698112021c3b4448f9346485c24789ef010e3b6c0428ebb0402226c457819f03e23b8a4f7c0871db602247808021005a006478689ef074e24ea4d1cd731aea2782247c7470116021c4e6848f010e3b6c0458f251bca17544df89a30a5a172a6bad23101a600ac67086bd048e3c9c3178ef49ae727a4069802b048e3bd40698089010e48c437b8da506fa3c3265bc225156929be3498b2e948b00c4299899983221722485c035031e27ba285c0f3015d0e5e11282de842b1e3c3a780591c2d049610a838d072e1c3c285812508223062092ce25072e0484537812504f2059c522890b13312916090827902ce05c413986eb0dce15ac326870f148a148c605cdb51951049610a836b035637cc5378123024a142c1cb8121181606dc65b8998981732dc51f8c0a996f36ec1248c0b02ba159c66c8df5038a141a605c1671ae609dc1c08dda94df0854091836b072e06ac090870f18160e2ca38870f140e2b6c0de8cb71b7637cc6f785fb1bea076c5374cb78e26387a605c38b1599142e1c48214858f46d416342159c020e5c10a84110e26302a10ac391072e142c3bf87130429142e389850a94df159c0b3450b881a2d7a13fd3b704fd0e5e285839703561cd436c8e010e1e32dc0b28e9914de390a65bc36b0e6a1b646ba84851bde11fc24284731cda32dc73f4d758e1e33e46718a6f8d8e32a21cbc65d072e142c39a87130db22e5a1cbc65d072e29bc28587350db2305a537c1ed14de142c2058d771b021bac6ba80d70dd61b9c185830f0c9136061c68e2c9aef1bbc39a8089010a2fd417088989993332444c4a6f871a3602285c1ab0a1638bc1b5815b14de35dc5bf8d7306fe378a717c36b1d3237cc0be848519f9142e700850b0e2619745cb8343181538b63898e2b8cae2e4a700c70f0e262e62285c70f0e262e64389850a9b031c4c5be4d779aee38041c08d809aef0dfc1be8d7691bb1bbc0158089003202145fa88dd1131389e9f386489c471c3c38982069c3f0b541174e1b8e26013c1198205045e1cd40ed817d05c137162628d2b81ea145265bc05d15b930ee3ab8074843b133410e4a458e1e1c4c44ec89d173126663878713133126764ce8b2493332e0c38787111876048c52d491198a2164c64b48fd8b2e23f20d5ce1b1c3e) (ReplayFast.packedGroup 6 0x12ac31a8f4d0bce00a401180d701b23cec06281031b4a0fd41f9839f07ee48347a283270f9a4a244298f530aea032231dcd091a16045408b8119091a3d1c25586351e9a011c30b8f4a8c6b19f46d244ab8052008c06b848d1e8e046408b80311a16342491f86b9008e3d2c30b8f4d0956143471746178052008c06b80d9091a3d1c08f8f41022a3cec062810309ca17b405d8f528bdb019403f81cb0e964b1c1fa839f10a5179e014811f1e82095c12e8f450f0a3aca2d8c5c524fd127e01180292521123608f8e568833045c08a803109de13b47a98f4b23fe479208fc119022e00bc6858d09048e047c7a5833b8c7a1914382411f8232045c0178247047e045479d80c51a12342c08f8e371eaa13b4033844b049201fc0ac848d1e7a3d140df840501d24dd43a887ea818b00a4173802301ae03147a5846b05ef3d3c07d8e36818b03141738029005e08fc3648f5505de3d14424827715fe3d3a178cf5310a63d320ccc46b1e95047e31d8640818b0b9c0118029005e3d0417c82eb05e23d547a28f43018a0aa424886b8818b3d041788f4305ee3d1c19d83b7006200a4011801b13c60be47aa802f1a16342433d80c51ea603242988d5f0aea047a064cdbb0a6a17ca062cf4105e23d0c17c8f550cfa3d3433282f71e8e0cec1db8f3b073e0bac7a2802900461efc79e86351e9e03240628103006217ec2d888530f220664415849f0bce10642a891e51e950cee7a082eb1e8a00a417382f71e8e008c06b82f11e8600bc3f8833b0a3d15b62418f5080230c0c0078784801b3d040fc8f4b1a621ed43dc927b23da1fd4006856d1e820ff47a78c7908d23d2a006c4ed05f218dc03281591e7a115400680110bda3d4c1fe8f4f01ce11a49ba86171ea117b66bf85ed1e71123613b864a87fb03ec2468f510c1214641078f4b02b23cf4034800f01ae1f4c7aa862d11023d149f385af06660cc47a0864b1e8e096c1fe48818fa603ec2468f510c121464687869111011f4e03480fb001e035c2468f510c120c347a085f10ace2b72246ce1f041f083c2108f49091a11dc7a7448d841e00c43e9848d1e711f4e1078421085239643048d0f0fa61a4426c420f80d2479c8f285631ea2391c7a0800f09023d3c07d8d83001e01a407d85db1a224f9c107425184a2095c79f817d1e89391e8f2857315b903ae2428f4e81cf039c0758e469cb7081416482a89cb305640a5816a9caf0df47a04e5586fa3d1a728c6cd0a31393e23f8f489c9b2f4c1574e4b81d20394723cf3d02b23aca3f5c2ef0fd53916759847f08e63d248e88f4a9c8309b47a2476b8ed63cf271ec4ed09de13a47a58c3b9ea638447a647eb8d860c9a3b5c1d30d4f052c0b34005906a001461d42f580de003c06b8aa505ce0c2c1808f431e823d140fe86a704761ee43f584850ed63d3c33482f51e9938ee03c8eb29c6f11cc7594e3381fa4c5a718c46d1e9538be2358f4e9a6f176c79f415982b234da716c37f1e7137ee30685f09a6f34dc79c4d559aaa472269bcdfb1a6e38961bf8f469c3f11bc7a54e019af63ce26fdcf4102b22b726aac01f00f134de03480f7198b003c18580d6979f1e847a64a9f88fe27968f384211e911a9e007862f0eb63d52076cf550d8a138c076862b05ce279479c8063039a0e147a083050c7a3d0c5e788290d5619a439c8f4d1ea61a9c54f49e588ae279264dc08103fa355469b8f3f049209542ed8eb28d4f115c14385991eaa1544315808105ce03442b985e90b7e3ce479d8063038e26447a286a70a2612ac7a786650d8a03b466246a78b7e3cec4c88f4505ce342c68486a709863d3a4c8c2ff06023d041c28f468d4f03b44c845999eaa034427184ed09de13a47a78f4b1ea63d3422b85631ea216643108b1915e617a428c45998ac647ec39185e90f5e1a9c2cc8c9b0b26315a6f8c03323cd37962368eb29bb733fc5694dc388e63d2a6ddc67d1b0317242f94d7b87023d026b9c46d08e23d3c3048f509ab7070c17688349a7f1db4697c4791e9129fe0ad84711ea118d617582f11e8a18d47a14a61802a479230bc1c102ba3ce22b6c56d1ea517f620281de8adb156c2aa8f3902ba3d42106c2031e7e0834530420f9e863cfc7a282dd056617f2106cd091a1600cc107820d1a5e082c10b80f701f603e47a282dd0ad917f61318a808adb082c7a182b31ea23d3c79e85fd0066342c68491e50ada185c1318a7e9a5f15848f24cff88da11a475981651ea133de2328f4899cb02046ad4ce181022a947a14cbf88de31e67a8815d15b93016260880097af03a40e2800a97a3003c3ad489389823d22155c6910da5002e361862f04ae0bac1da808100fe002c7a18f3b10b208ec1db830705621ee415587eb0cca1aaa1dac2eb00ca10749ba932903ee07f441482b11e861aac50287f10cca0ed444942f5885201bc361862f0d32095c1758aa51e862ccc3dc87eb0d5619941bd84c11e9211fc75982f515b92f062b9878895ff12147594add87023ce24f7c3851e7127a619384051e7902ee0b980bb1d6617b60ae846f1ea102ee038847108ce11b47a88f491e9e056c2b38609017617b400d80310232110c26085c893cb47944e8c5730e723d4a17acf5523ca15cc7a982f513731ce47a342f59eaa03ec0358aa51e860bd48f285731ea613bc2b58f51239218ac00780d70616)))) (q (q (ReplayFast.packedGroup 6 0x3d14005800f02b23cf403480d705ce0c34184830f1e823d0c7a3825703fa0454315823b263e1f3c6de8d36822b056479e800d1eaa0c3c7a381c306123d0c04080111e8a0c347a0825700ca0b9c725800b022a3d3c36387bb0f9620d426e84e1070a3d347a98f3908521f1a08ac0fb1aa9003608a8f4f001a3d2c0058119a4a233da08ac00d0331039e23b8f48801b0034720800d001e03e49f382511e810036007800d1e82039c7a280f927cd039e005800d1e8208340ac8f3d01ce3d4c08a8f4703860ffc1fe8f4f09c61b0c188869900163d3c36b88d311a2231a08ac00b0db5039e00587390db63d1a006c20f1ea626e4277800f02b23cf45eb8a7d1e89002e007806900163d1408c80e71e9e02ec7aa800d10920c047a3873902290036124800b1e8a09e479f8277001e01a408c80e71e9e02ec0068f548233003c0058f450f0a002c7a282771e8209240ac8f3d05ce0c0c18082fd1eaa3d1c7a1862f0386339427184ef022a3d3a005c249001e056479e80691c9605347a780fb023a035c173800b1eaa053c13a8f4100ca18bc2028119041e1fac7a987cf0ea213bc98f823726e9053e0058f550d86003c034814d1e9e03ec06b82e71c960c4412481591e7a3cfc0a78f411a220c2c11e84091e860b74202811901020acc03988e126521a9458a414f8d860b9c72581591e7a18bc0fc823b10b24c7c15987cf1e861eec1838f468017003c034814d1e9e03ec005411d829a3d3c07d800f00d204747aa800b8016035a08ec14f029a3d3c12481591e7a1b0c17783fd1ea607140c387d10239053e0a68f4f1e96072c2fa814e839703ec00780690c6218b47a083e91ea9053e7a5814f1e7205347a780fb0492003c0348239039602044e78f4301ae3444184864a847313ac08a41cb82b23cf40e58f4705da019c07d8e4b1ab61f2c4da81868397019c07d8e4b001e056479e806919c213d47aa86c305de13b40c387cd0f96529c41a81c5037e3d4c79d85ef1b3216b45528f4d0e663d0a0a7ce25029a3d3c6bd806901f633120a6c24902b23cf40a68f41080a072c79c81c103321b1c72581591e7a053c0ef87a50ea2373c3f58f430f7a3d520a7c1591e7a17ec0a7414d829a3ce40e5c15d09023d420c3ce4b02b227a20a6c19902b23cf40e082eb00ca1b1c7258249029a12047a8940b09ba138461d414f841e3d4a0a6c07f1e7602047a18385049a3d1a08ece4b0bf904660ac8f3d038a04561fe8f528207071479e40e3945215b2063d3e7020203aa062ceb301c63cf40628f391c9626447a240c582b6047a05ec84901d502ee08091de80c719f43364023848236bc22a401389d62e3a002c0051e7235ec03180bb0616004c7a5802300520bdc06b40638332004e05d80051e72018c0098d091a16116c05e8f41022a3cec0e380c500fe04649ba8829277e4a243218f55018e08f4322863d0c56040c018801b004600a401785e107ea0e7c4f18d5f067614d4355866523f617cc1784119818e116c05e8f41047a127a08ac11b023a0cea063c0051e7235ec017823f061602ee05d8f46817b001456e4013800a3ce471280bd1d66116c01880230052031c06b8aa5061e004a063c0fb041e3d3c2708f52817b02f4014802f018e0344137825d1e8a4f9c7a040c7849208fc12e8f40817b02f4063845b0c56001479c80c5020600c48f28551029a47b46438f410c863d5471e811e81933d4c2b1856c8177001471640138b324792002c013000a3d54005c30d1e820c3c72a4005802600147a282ff1e820c0472a40058232045c0178d0b1a1200147a0800b1e9602ec19d82428177002c7a580051e82004c018823d23cd002e0028f4100163acc1358061022a3cec009830b1e8e392c05d807f018a13b49ba875107f6392c3f5400b822a3cec00980051e820c2c7a383051e860e9c08b83c301a2006c24b8f4702b23cf41ff8e4b0622375c79f827508122a6a002c01301a2006c002824904aa38ea002ce4b0176004c062803100163d4c27780051d6632fc7a582391c9633947a183071ca9001605d8065022a3cec03f80c526ea49ec0648f4b000a34c208fc4871ea10326018814f23c9002e018800b09da2ee47a5400b81763954725800a8177004c06881151e76008c01480c7037e072479e8f470eb605643df830b1eaa3acc7a28f4104aa0bd453f8f4a8027045479d803100263d2c05d81cb17723d4a05dc0290046035c05d8f3d15a603247aa8e331e8a1b1427185e701b212347a3811f1e82045479d807f030e0ed205dc0c91eaa106405d418780263d2c01882388177045479d81bf00263d2c0188239023e3d0403281151e7601fc06280290046035c06c937510521d2c96380131e9612ac7a680c91eaa12347a3810300620fd41cf81870b5a49fc33285e10d55004e0648f550bce00a401180d701b212347a3811f1e82019408a8f3b00fe0314081863709da376c79e81bf0e9602ec120841d258e3d4c00984550bba13e40c344ab81923d5427480290046035c06c848d1e8e047c7a08065022a3cec03f8117018a040c30b8f4b095647fc1fa8f53073e072c9378852895703247aa84e9091600a401180d701b212347a3811f1e82045479d8119018a040c2f68d811ea503262468f47022a046408b8d0b1a1212ac06489170e09032631d86bb0d7e045408b848d1e8e) (q (ReplayFast.packedGroup 6 0x65a2b6d1ab0a770f949bf452b87ca1cfa283c59d23c913e632e8c9485fb1c44402413f826204fc01a425784ae0bf227ac5890a7513b6388877c89d7128452244e982023942271c6951a310c96941832489c31ca45ae44df8e3235a226ec693174d136e345886c895701f46ee449f8e521bc437c86b50c9a1cac8fd8ded0011087607a821c892f01a463e448d8d162db2196c693065911a638a8d1c88b71c34421443787aa10da22ac3c517d51136210842b0a99023e0cc808f1516479a20ec5bf24fd03b607689a708e211a42318f1a81db03b420e847d08ea3c8220ed18509063c5a076c0ed230d10660a080e287ff17546a243fd8d2648e217ec2fd01410fa64348832877310d466940a98d2a0ee405489e28787113c2ea8c06876b17541f2930084a31a4c19e8251174d0d9e1b3840109e218121d5c70b18350e9e4928638860b169422642fd8d2a33c217bc3d710c903b6076919885eb09a43c383ba85e30174472823485db22ac1c4838d18410ba61748caf0d4632c2174c69b0d3a32b2171c07d00c24bba047c08f05590b1e1eb8091058d03be387871701de1c1215fc0ff0eb50ace04093348527183c42d427984f609a6185824684cf21448fc425d8096059a12bc68d19e1095603986ff1b59094611782330d264f0a126c049095d09060e0850684771b2c39b423990e21f8440e8667075908de11b8a0b078a282211bc3cf0792288a116c06f16ed087e55e84391581083e02d80ca841b06e402981b6841703340fa4113822637420fcc1410a921c0c294852b0c660dd20fbc1110325074602980ae8397096c13341c59b6a302c32b8ca083871a344e3419980660a9c15683091b2d061e314807282b300bc00d8230829f1a3c14f82e2829b303c640411f8e521eaa08ec693057d046635780d6822b10f42a64103971231ea076c9a708f23c8a075c6930d2a1452073c493136216e2071c59d0e4503661eb821e819f0a2c1ac83e507920eaa064c33508210316347829f0d0d01ce2528450806f03d405640238e162cb2008c4c51c0e1e2a006c69509b5002e3468182800b004479c800b0d4e0034569800b1d6603f47a28e31000a0ba47a182ef1eaa0bac3de8f40800b004479c800d000a00dc0118ad2806f004479c800b0ed5008e6bd80231e96002c75984e109c63d4c7aa864301c5008e0088f39001a002c26f8ad30ed5001601180731e820014124800b1d6649641348f3e800b031401180731e82032400680d900163acc0309267006e00fc01e80051e9103266858d09010201fc7a18f3b04160edc50282931695031600680111e72070479e8ad3039e3d4c0058eb308f23d2467f84831e962e947a8407380222b72002cf3f0406003406780cd00163acc002811880473d1c7168011804600340058eb301d63d2c2b58f5109060042011c00502a100465698170801b00340628f4f00223d2c0058d3f1d65003600680c51e9e00447a5800b1d66008c79c81cf0191008e0628f4f00223d2c0058eb30ad615b2006c0c51e9e002c7598d2f00223d2c21080231e8602240628f4f00223d2c037800d23ce2a9406b91e51e8e0c240764023818a3d3c01180111e9600340398f4105d6002c75982551c963394315847913c9031601180111e9601bc00680731e820bac0058eb304aa392c062800f01ae0c247a180e719ca18ac54f40e7818a00447a5806f001e035c18780e6818b03147a68f5500223d2c011800d00e63d04175800b1d660954725806105ea3d1c073822d07be1f2c3f540e79e8e07340e881c31e723d4c79e85731bf503167aa80c51e8e00447a5878900e63d041c289d11e7103160088f4b0852008c037800b1d6600340398f411c962a947a191e50f4218ac0628c9b1e9211f47a8856b1c223ce40e78f52804700447a580e700463d542748bce804700447a5806f01ce3d542748f4d25c201cc7a0802313de3d1c55285990f11039e0398f41004627bc7a380111e9601bc5e8402380223d2c0058eb3000a05442b5811e8023002c759800508e23d4400880231e7205442b3815b02063d4a011c0731af5004600280e71aea008c27284eb1e9a00447a94023801a01cc7a082eb00163acc12a8e4b0c62008a008c0111e9e002c75984671ae6224c28940e79c0201ce03980e71e9d01ce08a83051e860c347aa800d1c96002c759826f0d86047479f80730cca19a47a68c051c9d0476101800b1d660454069806d000a11fc7a4805d023300d42108dc2818b031458c8c04822b01b400780d681d7002c71b40e780162bfa006c00d1e89031e8d88514818b130428a40bd85fa350a05dc7ad0ebd00460058de4801b002c759800f001a031c7a0400d801a003c31786311eaa3d2c1818ac8801b00340058eb300de370a006c00b1d6609c40068f55001e002c00880bb1e82192ca5280d71e860314180808116663d1c98f800b1d6611fc2438f491ea22e9471e88891ea502ee0058eb31b86002c75982ff001e02f2008c00b1c890036007800b1d6602ec075400b801a3d2c005801102323d3a008c199001b003408a80fb1e9e039c8f3400d801a3d540088f45022a03ec7a7800f00d2001431586431e820bac12b811d0f9e4c7c11d81f703f23cfc027803501cf1084073411d801a3d540088f450c863d0412b82eb022a03ec7a786c7030d04560068f550022) (ReplayFast.packedGroup 6 0x16048fc43ab8a360f5c1d549f58e9e0d6c8fc822104521c4c39689ef822604bc32849e98a5e19420f9c1f313cb0d042084239894e03120bcc3cb07ca310c2e98179047127461af89d093c70d0c3a286d70d22216a4eec6ad0e8907e62d281f893af1a449a349d183ca06f46ab88051c1a012c5b88614938f04e40b549b9815606e24dac85f07ca46ac96a873f0b9a4dac0b98da6934f050446a4997866a490244dc39115310e9e0f5889b074d26460f281b724e205aa4c3c6b301ad08ce02a823292572f4c156406987fa01a2493c05d10dd01a63888068924b0d04226c32f01ad09760a0825d0899245e194833701ad243606881f48b7b0514229854f0a9201746744305860a04ec2d281e50c2616f40db46cb832607dc0ac8760802f005c365476b802e1daa29ac0170a691df600b877c8d57005c355444d802e113209fc017027d0afe00b82be874f005c1d340a9802e02a2441c0171105093600b824c83f3005c0fc4113802e044a312c0170c49194600b86508233005c08c490b802e4b82480c0171a2d239600b890a91c3005c48648d3802e2a32468c01718d5231e00b928a918b005c6b641e1802e0782455c017175522a600b8a1e914b005c5aa489f802e227a319c0170c65224e00b94a49113005c5524781802e1e02248c01709211d6e00b875a8b5f005c2d74881802e48322c0c0170b01035e00b80d6806b005c01a486f802e4692436c049075121661bd85ca90a71c4c08f48518c36070a421c695165d20a62d4886e8ff70f6418c47eb844a0cd41bb88e905091f5e00b8dad031e129434583b7049a1a143ad850d013b027426b44bd853e12f406247d38fa60edc6d647d38d1a129403986850c422c123e8c0170a6a349c01a4049802e0122397c12f0d4f005c39746678d1a135a0c4c1890ccd156600b8e030ab20a6c29a46618876151a035c01702862d9200bc0172436265c00b806b114a005a120c03d048101be3538db92035005e4ee8661002e1974037834313ad19865258017802e23122b6c1610821005e33180170cc227d200bc249002d114e0a287eb08a515369e6840c80db0f942a14069823e0282012c6910dd1005e037806d00d2005c0128a271a82072a035c5a900de01ac03481f102dd141e0a28b9b0a99139e38584e681ab0e0481b406f81aa0fcc037806d00d6141c2b684730d4333ec819456d80da01ac0348ef107023b22283c06f00da01ac034837f06fa32ea25fc6930dd1125e15283c087b71cb434786a10dc90b1e41b8af507ae287212ec7110ff60ddc41483db0e061bf437b870106be169c12e8633092e141c03682830c9a0d0c0e2425d9052169c2d285850fae0ddc10b87fb0e061b6c11487d30dc209743e8856d097e19743848a6b07962cec64a8c2b058e372c1d9456d905248741a1852311e60594141823d07e912fe3eb86db1052169c1bb82290ff61c0c370825d0b4a167464b8c2d18de2cf453684fd0122210c25f856d0ffd210e21a854c90670d0441947d1838a1f441a1852302ca0a0a226c44d105205043fd86f724761f4c1bb87110462007c283882b099f131c571865b1945026602e8098889b0f6c3fd835f0fa605041bb822b006a11343fd81410db61bdc91d84cf196a1ee2419c1ed0821133e419814106ee1b6c3fd921d07ea1c444158dc70dee2d8c267483386560c3c205482b8e021bdc37e87030c9a2cac460482982821fd63fd87eb8e061522323c64703891a1e3408687061237a23f0c3070b311f5e0a0921d12561f5c3c085a519e51f5e3fd87030282153490e87fb0dee48ec5f3921d02821f5c36d839315451f5e0a0837700ba1f5c90e892b0ff60d7c3e987e1124e00d23f0c14106ee017421a87fb0dee48ec381921d0dc22eec12e8b0317ce13f4516870919a509760a0921f155a078c0de8a3f04b91f5e90e8bda8fa70d743fd436d87aa0db23e8c24701a20c3417f8c1c8f9f1cd436947cd8556144a3e5c1650c291f1e9af8d948f7f1b04363915e8f7b19742b944498892329a3ddcb7308722d9a3dccdf71b56198c570467f990a174c64b4275809e080c13a867e8f6b119448047ad82fa181c208436d99ae048c1b64417882e28623d5c07d01063db21f8c76907e1117e34d845e8f4b1c2c6284791810201f40418f94802701fc0094785992e32a4653883919091df609f854a8ed71cac38285358a6a14cc01a474b8e662b8c1c78c188e670e4c1c88ab0839307241c7839314810726503839113f5071e1328d9a838307240e381c1039a41620e4c733037e072480a47339bc2402a391c29f0b1d1b6e11283768d9702246fc46ab8c4e18a409f46a7870222a2352c06900ee360a33fc07901a208fa333c12d0369191631384a70d1119068cf86c322b918ee08085188c73020403e8f9289e7142436c84d701e618ba258c4f3096118d6926803128b918c637b87010c9118be26b8d8f09a5185e90a8552812f025c97293248c0f03dc2ed4605803237aa1f1c3e3115d17f60bc851d26b24daa1c3c05d0fb5036e06d8386834737fc417870b087213f42c9879d0c0e068c65e43e987d2106a2f6c1730b9a4d6c9d5873e8bcf19fc38245e1993a261c53a436d8fae0db22dccb97071a32a22ccc6f70dde1bf43818e4c8ae70e345cb4117822e05420cbc7010dee1bf43818bd3169619b4324411b8236))) (q (ReplayFast.packedGroup 6 0x1774642443ba4ca279405641158a8a10ec08a41039712040a504c701086528165e2828b163d274692085a904ce05f43a249c589962cba4d3c63b1303162c208410398ca1774081496f81fe145a467c655193d15360af8cc28a8f3264638886318a90cfe2a68410865b149c46784230b9102be19f80af0659089e39887e926d9049e093822682f716740bd414382860f142a3434d819a034c1a6496983ee0f020a1c1431621045608a8372919f149c4674599914a47e21fcc313164d0c5618a8b0c867f1a4c068833f0b320b7a1d9c23707660fe23d5c2ff048d1e961e883cf141d045638181148b4b16941d3472f86b61cba38fc0290e3d01a639680688ab333b42ac41c78e561e0a0cbc6ef032d00f601e81c68dc301fc3d545298e121e920eec5290dc1023e0c0808e80c3018493340e981d20772472c9ed11c90a5607f829491232cd42cb889092c325841eb83c9145d258658383cb1429234e58583d7146d231e4638a3507ae2c22463c3cf07a228323f0cc670db6317411283350e4a2d2c3f0827b02be102245ec23d065209ea45cc4330dea19321f8c0d307e11ede3db8b24905705045cd8c5e89a313440de47bf8ed227d209ac1350c660dda3b0c35b0e26032c10782290ec104561ae8135022a2292353c8a50d4d06260f18188879b285c1e983cd14f119063df86408d4f231401786a685ab0b544b4472f8e5e1d3a3a2c1f10ecd1cce1148b428b6b057c30c43a1874216d238fc0310036234c14c80d68cc70d6c502874e8cc31bbc415464f92c20a0a2b9cbc5189a2c7c6b78bf8898f28444b78a3a87f30fe450983cf14790fe61e883d716290ece1ad866e87570d0c14282831b220c2c20542278faa0dca0a1c3c9175901ae0a18229044201aa0a1d1f906ee050c45241f98dae2dfc325406b914a01ac1b940cf87e60d6c3c783210775023638e80cf038a033c0fc8227098e02341d58c3306310eae0678657193e07e41138b37098e023438480a117c20d6449f83f90755089e26380d9872e089419c8d1a811b02340fc80cf04ba0c62046c08d0766195c06787091896299c59b8c270b2e10e41eb8c2701b2089c2458a450a360374634408d819e0ecc32b8c4b14ce2cdc613808d07ae068a207c03111890ece34880cf001e131c1c88a4b0a4623cc1a18745061e231c36c43ab819e0c661c88a4a83f3033c32b838d1725033e067865d1792033c32e831904ba15ca067c733019d05a645c864e827f16742928661027e038a09dc325081d033e0b48319027605a41d980a1063215c490f8391162630546068bff175e4dfc9d580ce82d30ecc18c871f117a198c384800f134e07e420c8a0914062b1c56783ab02d122f638f83b30632050407188bc92df0f5c58948bd86321c2490e857111791c7e3a683b38632097438f83b30cc60e345758a948767198c54f89c50cc62a7c1a182c70e120e345c588f307b225bc348852307662d9a4b7c6d30d322c0a1d9c1d30765209e2d083a6840308041b843ab87ae0f4453c43198e3a0eac3dc865d06322f243f5857286330eac32e8bc907561974627831918da19742b9871d0f72197459d84490e12003c4138c9513b620cc45483d915fd209e32e8709131e13d45f28827103e0f5c53543ab8e3e0eac399c4310e3a2b743a643ab87561ccc18c896f103e2c043a7812107221c245ff8b131476146c1eb8c1a92df0eac2b8870907222c4c60a896f175d22f61c888bc8f7b1c4c4268139156a1bf44e843ab8e66198c18c8981103e1d3c09087bd15022b0456383ab140526063318ad315460d6456f898115012b4e57d88f28e671d34331800f15a61ccc54f4ad3954a23cc1ec8709071a2e545698af496071c245ec47bd801e1cce44f88f286331ccc3de871d001e197458187b9044a31741bb91f9027a22941c884df182e08f41fa831896071ccc3de871d08622b763a58713044a31741cb819723f12af621c8c2a8f7b1ccc3a684310f791cce38e800f0e662af44fa865d0e122b741ec8afb08922cec57fc96f17c92bee1f78523138a0fd435889e295bb2b749118b0115f62bfa580c39117f12bfe1c88c1495f70e444c78bae95bb1c7432e88f308922cec6278ac9931e2f9255ecabd0e661d341ec8709071a2e5457a8ac915a725bc5a84ac9801e20cc4544abd8e6619742b988f30e991cce39983d90e3a1ee4384800f0cc62b7c540896f15461d2c44fc8a903da227a399c71d0f7227fc3994aa58cc62a7e1c68a94953722042054a8d86060a0a53fc05500b206f253ec335167d26be1eb879c8c0f07c492085af881a16bc30c450f8a1e4c5a2a7c16d0c0e05aa218c413023b003c65a811d057e2d8a182c50d01ad04ee388813b03ca1694182854f0c3210c44d781bc94230f3c1e88a1094eb1cb40124a4b8cae304a522d3b1193d23de1ea88f6943f0f5c0d24237846e287c1e583d715f52906019801f046128b66348c911226312a2dac5b518ed288e0b5816f009a473a4ffc40b068e0ccc00780d6925b2c64356892d196a0602437c1d713fd151e1e78b0089e71cd436c41478d2213ca09ac147026910f621e85490a8e10ec09f443d8a5221bc09f843d0a9d08ce16f823305c1287e1e8823694331a445c34a0b9c161522504c66315611926324864b0c46479245ecc0d17fe28ec58988bd26fd04d609a8034940b) (q (ReplayFast.packedGroup 6 0x119c7f244838e5218842764461940e2b6c56a81791551045e27f8aba800f118408b800706ee05f495f44618272001a229d05115a23b42221c43f0c0a2d140a28453124e152217ec1391315072e0e5847708fe3cc215fc411057e102a08bc00703c604e408b427985fa110a13bcf0d08c23c42003c25d000d03b63b4889880734e6c9b4402b9736152a003c02b01da09e41bb815f0a4604240e280ed005609e41bb91f902be001c3c48411001709dc247400781da120c99e802b04f20ddc38991f90e0200e439486f702c604243c7815f1ba6148c1ae835f0e06196433286870d1a10444cc8191087e09dc1978bc30b5e17ac005800714d212bc08e8477168213e2257d0f1231a3f1425b9142890700ac13c837701da057c064427981da00ac13c80388577022c25186a684f3042415d81c502fa01dc112822104ea188432c8279130e2f5213cc621081622a43f8875b0d11002e28884e91216002a076c02b095e47e43c7835d01da0d0c569827881db00ac257828500561ccc257865923f222941ae835f0e021e3c01c8341066a0cbc5e185470502361c12386310e8a120c07687890c861a22318c5ab0c62276a2a3c43f11561142257c02b044212bc14185470d8219640f6840b0c630c2c06b4547a42e1f82257c02b092b196449244838a2213a46cb4395872a3be423e910e872b120c23a8ef280570e74015411d984a30c462c8395193900ae24a8039005647e43c78d870dee24b4267402b892a151c097813d00721a2c25781ed023a18c408c802b046112be24a8547025e04f401c868b0826104420686310d9a1ab422e88470c7e12ba423c089113e2c5a257c4af0c5208c231fc93502d118c66d486ce892b1ee424a8d86817702ec4234495892a18c43a781610e4e1ee224ac6310ed200e43a78059025e012424a86c113a21e241ad8713042a1a2431f845c93a31254318876900721d3c02c812f00920d6c10a83c10ece07dc2d58073087e28ec0b444958c621da401c874f00b204bc0249217081a0fac10a89ff0d1e08c401984950c6200e44e889e293ff1aec34149e38e9e0d6c3898215078207dc0e388a3887e14440b447ad81fa2f1a184c309054d18c631887b88d9f1a0c342808b009118c639392310dee0dcc0b0833e839746342428f1c80b7016c22240398072072c138c271057705f43d6854d24821044205874f0cb20aec9a586d685770afc4f141cb80720aec8fc86f706ba48c40e588a303da47e43c78cc90dee48c437e87030e26133c54d8d230eb618c20e5c52308221ff40e5808d15c50aee01c8547057623cc1a18283061620cc30ac65901ad151e1b986f72462045c0f885ab0a8d0aee01c89ff007218540b0872703e20164090811d080e0f9c513808d15b62b0c15d8acc8c2b1d9c38980390822285420986cf147a016430a8a29142d1b3e28486cf0e6e1caca518d4e947b00e4209841114860dbc02c8713148a28f431fc78923ca18fc6a78014947b00e4208841300b2290c3898a3d142d291632582310066479251ec6cf0d9a1cdc32587891a9d285650a85aa946b021c06b4a158072104490b92310de2104c02c845d142a285e34f8168942b1c4c5d84a0d870240f2138c377009a057c2918270938b47e41ae8278935f3bec88884792241255e4ab825304b23c224abcefb04d643f248ec91d07020df481b491d923a441203ac32727e201d21cec7ad0739233e62b8439185d16462c88c730b12315a3b5c76b0811151e631816c8073151c3938039089117f65398c5717de17f4647469f8d3e11123e1ca7318ae26bc5a345478072112401c85a9242e48c437b83730242255c1ec88cf0a8d1dae92d85188d834904360444d8e261da41ad876a8073023422691f906ee04f43e1815f1ba601e401c8411065e09dc0e286b90c611f0e22680390f8607b43dc8285050219649f347c3889a00e43c787b9050a1b049e689da889b1f0c226924104e600e40e289db24820cbc0f989c5005a035a4e2d1e51bda192a226c7c3007208944e281ed089a057c0be82750e9e0dcc44c81c50c6227963ad840a889b07b400781c5089a0a0c11e80d6938b330c01c86c08fbb4c5c0b747c380721ee2164c2c915e11b062d58766873b0ddc026815f04e3374c03c403987ee1f744e292310dee47e41b98059242e371c35a872713a205844ab841127360c0451e803904e21f0c49a8e5b073a28342358f270d822b9a1cec25b13c909c622e816880730d9450b87c3142a09c401c839c942f09c451a8a16947b0c042888101279a0d2c6d884e303ed27163d689c49477377c3078410822f0dcc08b8166807700ec01c800493cb378c77b47e1850609a420547dd93a21f821cec39d0fba1d746cd80db13c909e613c840a946f0c942054a358eba1f741ce4a2f80b601741bb47e18fc2485c39988330e4e48c432c86f50dee1bcc353837302c2255c208830108ba242c2194a1781b6121423f8fb0938b099c0b183768fc3485c3e1843f04920fdc1b2873310661f841ce80ad088a1f74016842508461d744e24a0d9e6a3ca43348f04938b1f84419921704921c9c91886f10dee0dcc0b18957138a283406d8a15890a11cc7db4a0d941a28462f885c2941b17ac4548a0d02063c942358f32941b19546258b37131e2f824f2cf8108da3df23bbc77708b211843a3454598de) (ReplayFast.packedGroup 6 0x13e39e86a3009d07ce09e81f2869b04f404681f385fa0c9446487a10d4e18fc25385ee83bb00ac1bb8121025e04f48fc87030dfa1bdc380835d02c607740038b2907de14a40f9822d841e031a0f9c5ab06ee058c8fc835d027a001c21f8511033e302c22b8285069a23120eec08d03421444003808d0b56161411b83ef087e04d42b8819f0ac601043e841a18e260aec3468686826b1c24432880b0cba0262015c007046e0fbc0a08d4b06e6088411487030dee0d7c24a923b16520f8c09a81dd03e621fc08d802b11f617ac72e908b1ff63eac0d08a5b0806298a015c59d005608b42f7857883e707740f985bb13310f8e10583e2892b05041b9835f0e06352c1108007011a12dc3fa859d046e125225bc7d903e604d224ac7090ea60e8443885710e7d12363d288d288db16c42e5443b84ea123a203c46b08ca45921fad175225e19a48c0439d98ae24fc5e5433d8e521e0a199d17b1e2611b48b6424788ba091a197cbb105090c9658c862109b61ab45fb42fd8d16123434042f38a26067a0f9c03103e50b5e0c98b2484e3119c8b64247a94610ca113c9850ff20a0a107c4eb008200d20f9c4a7133107562518450832b189c34440ed8be2171204ccc4f0fc6320a027cc8b0fc6314a010cb4919622fc44c78c58801b0b74172868f1c99001e00382710019001e00680070fd60e72003c00d013209d402780ed000e486c0ca8373004222920cac00d0a9a0266003921b001a0ddc0af841101da47e40068377009a2294003828d0043137c0e2400d801a001c413800d032a008425f8021001a001c0f1825d02720bf40b3895b0ad6228a042c52f1a261c1426a86270d2d008601092bf001900862a3800d109a021407689250c760dbc04c8b7f0e0205a42d78021000d05661e4822682772f6c6498965166100e601c8b3a821b2af46274101988a10e46114085956a003201ccc4f15923292006c0850dfa47e4003800d0b3e00e411284310f7100e604286fd23f20dcc01c8a3702b2097404287290e5647ec37e91f906e60164003800d0b3e0404107869f09d10406394872b23f61be437887b9065e1ae43234085801a490400681f1000e0034042833d01da0ccc2d0816f0a1e51c2042c00d2482021408082d70dd104060069241001a001c09d810d0602101c1a5810128e104ee076810d080e0cbc00681f3000e16843ee4085801a0214003859f0f7104364ed800c810b0034003810d0cb247e437b870306ee10444e28153010a19aa086c32f001a07cc30a400d801a1bf48fc83730e561bc437d800703aa04349cd841102c2054c5b0410d821a1cac37887290df605648fd855f110204ea107c6fd06e647e402c822508760d0c19288f283ab001c90d87b9001a043437e837323f201643958729044a10ec3538159084647ec4d3877682b300243b781d506490036003921b07ea009400640cb97d2328a063ca6d190a33345f3408f92c2351c2fe400d818e09741fa800d011e269c06586310f71032e0ac80590fb6032a0acc65f23f213e44d380cb8ada0bca047c3f5001a197c063800708ae05641bb874f06e61c0c380835f06ba13e4452822b00aa032c22b84d505e615ac2b18167032207b42d887ed130e023c5794159800e031c006825d02b201643ed89a706de016404284570e26160411882090ac20bca0acc00708ae1992065c58b0ed50216389828500b20dbc11084b70c7a0a0a006c0c704ba0fd4003863b010a00341bb837316fe4e6c380835f09f2135421487a10c6600864ca802105e500361fa825d018e18ec042800d0195021600c808501161f6c26a40cb8f721e841978335120e091c11487db10921352006c0c704ba0fd400387130e32115c31d820f0cca4e6c02c836f02b2032c006415986de01649cd863b0e26056434f86250ca213542b0852d0ade47ec0b7868d0f59083e06380070e320974389849523f2083c11082290d820bca24ac007018e115c39988a4818f097433083f5018e125426786911a32001c29185ef0a95198612e80c7092a0712063c713003200b4066876911323324063844502d1125600387190d9a1254330837300b21d1410482030c99198633086cd800e0fd43df86cd044208a43a28373091e2dfc11e8cda8e8b1c4c1b789ee8d9b001c3df871906ee47e4381813d0d4e18fc27585ee8cbf1da432f8898848f47e41ae87e1065e091a32fc6951295125633091f887eb0fd490d800687eb0fd424a865e8d831c4c2b0842d118918fe31f8582848f47e4140835d048d19968fc813d1149008618180070ad6059c07e834b01ae008435c46638ed2198a1fac3f504ba197c33286c10c6318c41bb46c18a2210fc3278283061610240b082f28ccb197c32c825d07ea1444003866506ee0dcc114843f114a115c0b446658cb2001c389828500b20dbc11089ee8cbf0fd43dc463f82ae15e2318c2210fc116be52091e68a97152c1b987030dee4e022a5c15302c215ea1fac3f5067a151e076888089ff10fc0b444f9945e08b21fac4f90822102c1fa830f09fd0e561ca89ae89ff216c36b44f988161da444f44e98e8e119422c44af80ba1a7a23ccd49169a0bce0e5848708f6120478d4277971a215c6b1419f833e09dc233847922d5067e8b28f0b08da4582002c2f31306119c32f8005095e067c7eb44b797f627a401a44af9fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6459980db21fe0a34785400b800e00141128d4b18ce1ccc347888f0d4e071404d868f0ae210fc1f78337015e060c214800b0a2a067a093c17f0509040621488c0815f0cdc4c34021800a319c37e8d03004102662d58a690bd623ec8bf4021800a08946a58c6706ba1b6c00383ef0e66008404680af165210fc2888099019712c46284099a2ca047461281610bc242c2010c00518ce1a3c37e86e8800b001446f8007000a20ac294804f10a60082027c08d009d023e4158733057625e406586a70442189c105404f9652023a01cc7330576188406582210415008600288df0042001c2b88005105608dc294885f235600e45f38ca918320ec465140398722305c4458c128043001401085a90f5d00860038571000a20ac2948021011a023a010c733000a20ac01082210072003c02740398a52001c11b80390cba2f2201ccbe714da1f7c6424021800a20ac29480070e6608dc1bb91f902421c0c37b803900422f1452687df187d00862948007046e15c4432880b013216242cb802118dd026609a87e31909013e02786a680731c0c1af81dc80434c045ec85cd0d32373446c84570d4d00160028101004200ae91886910de22cba010c02b000a026401c80070ae21ccc08081270f5e1ad411b83ef04ce08845de8021034204ec39885030fd215cc2c99181244a174c0a641278056001404c8039000e15c408092170d6a168c2c2823707de07cc1108229177a008409341f38056001404c8039000e15c408092170d6a168c2c2823707de1c4c1bb91f9025e04f438186fd0dee0d74107892b024f04ec281812703431c2c70e8a051899049e1d092248237058c1ae80cc82030014393800524621c5437986f50b4604041148221005610fc04c8127001e231407682468203361c00240cd850a1eac1404099800a0264065822104520ae415d92310de60bf2065c72906ee47e409e87030dee1c040d0409981321c9c0024099800a02646c38221045224144624099800a168c063802b087e001c389811f0132485c22e851107de067c0ae8275080e1a8204cc00707de031c00f80050e2600ac08f80310b46161411b837723f2048438181dd0bd6485c04c870b1512397204cc86510be202c8d58a2d11160262063c0070ae1023e5f38ca706b20cba027c031094e14d44cc4005809e08a4110802b020200140478021841e13ac01488c4800b013c1108021055a04040038b2900560fbc21f80051222459c0f9912e800b001c11b802b009e04045948021018e08a411085ab000a188c08d4005800e08dc015804f02022ca401080c70e32023c296872b045208841f78713000a1c14462836f07c5031e29480cb194d023e29480c6800b00b408080070056013c43f843f165208a411083ef09be115c13a8323033e1d149198127000a29b2010c1010042013c1148221011e0aec17e86ff0e02189c1b988c51c1e273449d88af02f226fa047c101000e2ca40158021009e08a411083ef019a08b404740cd809e00ac21f8021064a001c0808b29045208841f783090e02189c1b988c523ce058c06682f286130404015804f0a520084114822105fa232435384a7018d08b63138402811f10fc192872904421c4c17e87a1011e1de48b3847722f504060038021011a0c9418c408f8a262ec406880770c9d0086003804f005614a4114822107de0404594808f00420ab4184835306e604bc11643538a520d7c1164309887e14446129165225a07ce46784b11409023e00381011652013c01583ef057210fc288808f023a24448bd408f8056013c110822902020ae40f98511087e023c2d541f38c4e046e4f088c4811f1ca40038b2907de1c4c0f9804f000e2ca411483ef0e060d7c1b781dd07c6023c353827509be302a080c007009e00ac1f7808d0ae20ae408d8511087e226c8b3917b021a140c08042b98452088415d868d0416189c4a588c484171a3422883090d01046e01585ab000e02342b8843f0a22046c31081c48237001c046872907de1c4c08d81f386e615840b1819e8237013c43f802b000e02342948229046e0fbc381835f06de077408d875310e2023c0b283e114ba310c532408f84520884003819f0ad647f40b3820b121a1a9c153819508ae1aea027c04f23f20d7438086f706a61bf43818377027a04bc003802b07de0e74294849516520eb415681f30572083c04742b9887e02d425890df1f42459c15c9126896310e461643ad8a5204f409783ac892b001c1f7808d05fa06840ee91fd115615c444d916d08ca459a1cec04f23f20d743818377027a04bc090802b073a001c59483ef0a52125401082ad045a144405a8c2521c645ec7d3912d05730ae444844958a520eb60ee80c6873b001c11b808d03ba226c09a434d931e329a0eec9990116129c353404fa3f20d7438086f706a61bf43818377027a04bc003802b0b560774294834d1652013c10781a1011f023c197cbe7127e2cf20f9c39d1641013e015800706ee47e438186fd0dee1c041ae85ab03ba0d34594852902c60d4c090823707de1c4c21f87310fd207cc02783ad02e60cbc2b18858875b0eb45ef8a3309622eda197c32f033d013e8fc835d000e0fbc1bb87030dee1c040b1802b0b56077437e834d165210fc0f982370a522194405875310e2161409e81210e26023c197819f009e115c201c00f1189) (q (ReplayFast.packedGroup 6 0xe5c00384a30846141c294804e815b0014045806b0946128401886b9061a02b424f86e8815b132400ac1390375003600a8005109a1c0c380800d088602b2006c007000a005400683ef109a1c0465b87030272002438980ad087e181490f8a49047628fc053828302ce0c340f040ad8866003e007806a801b001400680438a22110c075400d800a2ad409c8cb7109a0054006843f0c0a487c5248a3f0086029e0258c348087010c0b3848f047a0782006c7010e0610cc006806b13aa1ad2006c5070019010e35d830d151900560028015004304e40834015800a04e4045806b08460054075851310b601dc0b84015800a022c03584230a0e16ac0038005109a1bdc09c8cb7011601ac211842f003e0fbc2b88015033e1e2c42d81bc802b012c0b2815d036a36642c1400d8a2210ec27f400b87ca0f7c5d44005800e1c4c39980050e5a1da41ad8c5d243a1cbc3c78031002a010c01084210856002c53a833d011a212c06780d1015a0b5c26a80dd0b86076451f8609014e11743b39217067605f40578591016a003434d858918e902d620b847b218e10148a840af8136112434d8ca88137448c1c090528017008400287690e5e0d6c396871300162c3c2f8400b800a1da439780210856010c2e1800a810b23f448840218086005400287690e5e00c41ad8007004229d40868151010a026c06b80a70e4e071411e864a814f297c00b83ba813701dc0f7816e810b00540108043000a1da4397800700620d6c16b85330b861d3c90e8c5d0e5a1ccc3898609067a033c06880ad09aa1d84057823d0c9608f4023c3031639008602180050ed21cbc003802100620d6c16b85331421008600287690e261ccc3a7872f0066044c018835b0e5a194402180150242487462e800700421bcc38b8c110a5210d4023816300ee05542bd85cd11c2021404d889111422a6204dc08d013615044068807107a46ac3ce83b30f85021615181d4808f001c399800518ba1da4397801500421d3c0198113008600c41ad804705ae170c2ba816f121a21f40ec8667019d011e02180050ed21cbc003873318ba0054010874f0066044c018835b0aca170c16b4043802a00143b4872f00620d6c00384a105ad00863b4874f0066044c1ad872d0e26109c3828627019e034439b80ad0d22146404240158042001462e87690e5e00c490e835b0e5a001c38980a7085210ac00a80b50e4e010c023871b0676136c04680cb06b61e3c4258a3f087e046c637858918a1046e82183812221011e1ad810c8087001490e8021014e02d4393835b0e5a1c4c3b4872f002a10ac214843f0f1e00c43a78733000e043438d80470676046c0be807702be145416b8043011a032c09384170902453c20290c0824f1904654411b88f2377c141410d81ba0b5a05ac021014e00141ad872d0e261da43978015085610a4225874f0f1e085c90e8c5d000e16842d48163015e011c19d8283016a136c19880ce816b0c442c2803105ae170c2e687650d2e065414384c70a5202d48db8b3c816b19740868c4f180e31b2057c5a10b521c6a053c005243a00843b4872f00661d3c62e835b000e029c46f80b5015e0bd408d815f02aa10fc093846f08f628348854127898e14a430985cd029a4c0208dc0050ed21cbc019835b18ba029c05782f50e5a1c4c08d8bb1050502be3c78007015e192c139823d0da61a2c067411b800a1da4397803318ba0d6c0038713023e220c0678283186e0bd205ac0a7000a1d3c3b4872f0066487462e835b0e5a001c389816309fe047c5d88227163a080417a40a7800a487421f80210e9e1ccc3b4872f006200cc62e835b000e1c4c053827700ee145407540a78e5a058c0b487370c121a5c3e882d6804300143b4872f00661d3c62e835b000e1c4c01080a724621c9c38a816305ea0a0c198811f019d029e0038005243a008462e8733016a1d3c090878f0ed21cbc019835b0e5a1c4c08d82f5024e1e8400a871b0ad215dc09d817d026a1b5c34c8529014e05fc44881ad153105fe21f8b5b118e1e742588657184d029e294848d02fe029c54c417f8a522f640a6c3d9123904ee141816f068a07d2093c005243a10fc3a7812702c603ac09ac0770a25049e00287690e5e00cc1ad802102360bd490e8283068a10fc289816882371e3c3b4872f243a317400389f50b5602bc08d842909b6033c0688513186d046e32581f904ea48cc3b340af8d5a1ac40674021800a1da4397874f243a0d6c3968713004202bc08d80150e2e117208dc51109fe058c288843f01d71de43da918d08d6461a057c1c50043001490e874f0ed21cbc1ad872d0e26008438a87af087e144400a816302d1026e6248a5507d22ff2010c0050ed21cbc4fa80070f1e48741ad872d0e2610fc28885ab14d2002c29981cb02fa09d403b8021008e1904021808d1951010e32282a301ad008631188b90c963434100400b800a1da4003872f00620d6c16b4005800a08940058267000a089436d8c670016485c08d400d8d363162005c00518ce1bf46818005044a002c19c86930135002e0108005044a352c00383ef087e15c4005808d01960714633835d0dee1bf438186db044a1ccc38983650c56003402190de801b026c0578127001902be06888bd01d6058c2da404385620924194850b055e3e84893804303f6086c3d387a9255a) (ReplayFast.packedGroup 6 0xc34789805504563864462808d15da00c41fa8901085209c48b34055848636dc10382c306e22ce40e88b7f229644bc05382b71f5201541f341d1840e2ad41218db705860dc459c825f16de091411f80d1014e0b7439281d106ed029e0538a86848b22cc00e824484bf2e843fe424580661662121c74b048a090c135826505aa4372122c7af1b91090e12f87af0486091400e80d100f1097e784825f1dd60b563d78dc685870fbc92c878e84f309e46a84235a42e08d215dc411081a0c041a542b98d3a1a6c57242af81a20c0c71342a7876e2e8a0bbc67d02ed0a8e15e80da851b1c3c12b428b860a135a141c18d07b50a060c180a0831f1c7c06b819305320efa027c18f009d09fe1f280e084a307ac26e8a7f04a1083e1ad820e84e7175442e890284cf0e2c1c98b82849b2b341c68a8e829b053457b8b82848f19545c9423d92da249211dc5ad0bd508665718219167908e6311822b04461c54389872d24520d6c22687b70e0908de2d483a682eb14842ee8174846b1c9c2918165075503de07b8946845b0e245474229840a08d40028da8818b1b9438080c4844f06343b282258dde0f02110c70d07aa1fba10dc1e5037907ce0f98a7b15560c5c56541f383e60c546004215800a36dc2d9830b06e1083e2d9830106e1082e41684a884031c2c56041fb81fa0d3a0fcc0d10a2507ce18d83f883df07bc189922a83df2a0418b8ae081bb03743c241dd88262d8c0e983d903b3175449841bb8baa140c0dd41d58b1a30220d6c5930baa13d40d6886110ee205440b850509ee240c9bf880910621aa44898601024634920e5c5d5037717fc4348da2836f0c1420f408f8c4e08e4047403780aa00da0d6c5930343146c491419f90be46ac1b440ed8a4e03b20cec19d276506661b58540825b006c0c5812d1559060e3468729238a060a0cbc5372491065619a92be83071294484417f8066126a0b8c711038d049e2f4812682d70104054c4a5018a12f437f80a882d3122c4fc414d871a0e445ac4145800e2a92035c68b060e01aa09dc68b13b9003e387800e826b0f1461440a98fae1f4a043c087015104ce25480c482532204454840a824f16846ec411d8a4a16743be411587aa1d4a089c11307aa0f4c507411395de0f5c50d40db84fe036a086c15102d9041e002874a820331bc6428ca7102230b206ecc2d190a124c65340d9800a0852067c35b000a1b2c1e040b580aa0b52057ca0107962a82056cc9714da075c60c40a7872229e2047c29f12d1018e00c806280d704643414063805a1114620404380862322027c035094e0932023c27502d9010e37f8c3c80430c842d9400d81220b0a002c005001a1ef4010403999da14d42e2402180420d6c4268004804b40541c090a2804300140068021191201aa010c0250042003400287130072167c02185330eca117402786db06e61a5c37b84a12432170c023860b09a1013e09c8004808700e40068005027216a44c8403980420712012c005109a008400680050e022754035801f196e04e455a81e5011e06f416a80b1009602d2010c005103e0014426800707de003490b8021000a1c0c1af8cb702722ad464481e500d606f40db8a3f02ce05ac13a804b091e00e40cc804f0842023459492490b8618242248be7167a0a2c893847722590086002871300421cb43b4835b0f1e1d3c0358229026627a2010c005109a1c6400680050e06008461e80dd0bd201ac2148dcc804304e42d08990801b001440f800c802b063429984a70b91003e2978740801b00140078015001a010c0108c67072e065c06c4021800e001400a8021001a010c0468b29005a0fbc0568421084a009405781450a920454053806322e211cc78a40ad811a141c01080ae80871a2c31380430d02319c08080d880c7328c3518ca68087007c01880331b2e1a2c36782a71786034457e4015800a005401081c4802b003400a80051b2e023490b8025009e10840948507015d0096460884c802b0054012845d2436071200ac025085a10840028507009e003400383ef08ae144400a808d242e29a42d58b29023a45ea00ac01f006200b40198681032a1a3c15380d1016200542f887d0804b0014021800707de009400480ad0e26018a05ac0d10c9d02b60128005008e213204cc6f50de610ca031c43f028a1b6c33940478e062822021c01f001a189c01286810d1e06540c08033054e001406880b117860a0c021816527ad00962118511000e0fbc2b8840722c211dc8b5400d800e0fbc002800d009e0024023889700d6108428380ad004a001c046842b07de1ad422b921716520262023c005001e0014006804f0066108421686c90a0e018c05a80cf0e4e48c437b871506e6011c35e40cf806619b41cb8007011a2ca4019866d0856108400f83ef0196458c893809908ae34a435e851301620c0c8b28fa1228e12d415b8b1a816b32dc17e4063801a018c90b921b08b9018e002800d0842141c215804f000e0fbc031808d0d6a2ca422b809994220262031c0050272007c65b800d155a108428381c5005a115c35985ab147e07844e3404f811610a4035400d800e0fbc006804f0012009403140af97ce2cf41a68c50815b1a34620812900d6189c0cc81d480c700140068713067a1ad442686f70e0228aa027c00d015a00ac002808b00d600cc031800d015a))) (q (ReplayFast.packedGroup 6 0x4ac4e18147137a01a44c48289104621dc0c1811912721cec34c8c4307b220943cd807d086e22b40f18023195610044f889b113ed008e477807f07a6008a08cc08300fe04ac4e18147137a01a44c48289104a1fa41258118830704ac4e181470ba626f2034c12b1386051c12e890f0e1a26f403f80830aa6206c03488ad07aa217a034c12b1386051c12e890f137a01fc0418553104a1fa41258939104621dc410883d0ba6020490f8069134227dc2ca80431b461adc34c88ef139e27044f84147800e00040a388f90e4e169c4bb921b131a1c3c27a87e7049633c448f41478e4e169c000921b0e1e051c41287e911fe092c6788928828f01fc0418289234225d2095c12b13bd04d60008d9e82571c3c3b280070001046e041807d01020b6c30f86b68233001c487410b86b60852077cd651aa61b146b540e381c6050406ac74d1139034e9e182e4817b325c642827f17cd023e0478dd48177162427340a98b1220ea053c58911ed028e58b80d9059100a60a8802f0052006c207409d8d260a5a01bc5030b1a00da04dc58d1805023e0178029087a0e0a045c19d0b9d02261e7844080df005c3e9406b81fe23b2032d21b0b5218643b391cf1446006c0a8404f93d62d5c549404d878a1cc43f4813508aa1ec42ef86e303fe25f415940438e1a0e62020c1d3143d00de34d8272804f1cb43744017809a005c34880270e5606340c1804e804f005c39586910dd2013401384a5008608a424e810b006d009e00b872b0d221ba4026849d004e010420e804f8e6e1bbc4254041809a005c39586910dd2127491c80378d2200dc6a884d2804f1cac34886e9004e022201bc6911aa200dc26c40178d22005c02180410e561ba401384a1083a01aa020c8bf00ca0c1400b804300821cac34886e900be013c1f5820680cb1a4426b804d002e089c032404f8e6e1bbc1dd40438d2212940218255030e1a1402786af02320c1404e404180de01343488017044e051c020808b068a0cc4182862e811701343488017044e01bc0a380410da61b6413e8304811347142e1406f802e1cac34886e9004e16fc035c2250e6d005e348806b094a005c39585bf0e6e1c4c01340178d22013403584a501160a84109802f0ff202240478a75143214241d289d70ee6005c440888301e6107c3b6864d0e2a0fcc0a8808d043201ba047c04d00d6129434884a1011e022c04d86d90da2084c108801d0e56224c2f880f309da111420f409b809a01ac252869101160a840448304811f1cac8e2846c81170aa44c28bb280d71a4439587370d2201ac26b850d1126005c369406b80d614344498017055501ae3768909009a1a44032d45f0c5d0136348872b09c61cdc43d8943009a0b9416f80a30532005c18286d4809b0134348872b0e6e138c43d806505320b3c145406592861bbc43d869105c20eec051875b0da5013603286910e5616fc03587370dde250c1de83c11112028c286804c80d7019425085bf01161a44017801b06c623941e0888909220a6405182e5036e006c395827880cb33b403285c30dda1a443b240658152138c013404d8d220b84172841f05362402024c66f194500f609c8049011e013459c803d00d63c4a01ec04900aa023c0268b39220a0194053914b05d6039404d8aa7217222ec4fd891d028204ac8448cb9037e00f43ab875d0ebe20d43d1875103be0c9c2eb84fb1a8900f60388d9b007a00fc8729167043a0e1c19940a780920154069807100920154047804d167244141b290b90176029c38e81c902de04ac65c40a7809a023c59c804906ca015488290b90176247409580bd014d02ee9cd890721ca0ac405d803c8137054c06a406b8092015404d404d811e012402a804d0ae203ba026c04d051e01aa077d10504b23c4a053c04903922ca465c408f80920dc43c7874f00b2023c70b82c8811f012402a808f22960df487e406b80aa01aa047c0490e9e01540538253011e2a9c069c1531239023e3a7878f00b201241b88055123a2154047877b1571029e3a7878f00b201241b88055220a0fec069808f014d034e05e804900aa247205ec77b10a9029e55c89570137055448e408f9c2e0232024c05510e60fbc069878f017a01242ed895680d709b412d90fc8093034c1f7874f025e0d6c42688730f1e02f402c83f10e5a388c047815507e6054c6df830f133a14b4328809b0ef601240468aed15722ba435180a680930124035409b87de034c1ad872d07e21d3c0978873011e05540a98dbf0f1e0164711884d133a14b432883f3061e0c1c05e809b22be07440248a970d1203bc329409b811e0fcc187830707de034c3a7815302aa0e7c1ec805501363a9c89191451e6e434c0fe80e5080a0c7c15a8bd881370fbc069835b0e5a0fc43a7812f011e05540a98dbf0f1e0164711884d133a14b432883f3061e074404d886d03dd026e55b869d1565023e1f780d30f1e046c1ad87c10b660c3c426874f00aa070c331808f0136074411c87b88387034c1f7921d06b61f043a785b3109a21cc3c785db02360c3c4b4805900aa08c4520869f0412083c0e1809b15160742107c51508a60e041ca411b87de034c90e872d00aa388c402821f087e046a0e8c2b915cd02f605e820e81a71c9c10340a7a2be101486940558e4e090c6db820705860dc459c81d11a2a080c6e3827501a6) (q (ReplayFast.packedGroup 6 0x5dc28f8011032e062c2e0892b0e2e1c540a88db3139e00cc04a800b0e723e1c31b8fa280173eb47dd8f610ab6002a019c00926f602cc5974011801e002433b937b165d003e004801102ee0024008818100fe0294156803304262efc23489cf1b6602dc05f927500fe423400785d5009902fe93a818100fe02fc31b873920cd02fe93a807f0e72420a05bd09f20da18dc84a40a5802219dc1278b2e813f0024052401180fe020483d8011013d029603f80811292050c5ed87550f61027e040807f20fa1ce41f7906e802301fc040907b049e002438780110cea1cda044c4c501ea144a03dc07f010225245188bda8073485c4e740118d3212ac127807f0102004483b800f0bf6415c078873709923822007c07f010602044a48bdb13921ec45f686708013002403d807d010602047ca809f001e147c7d2400f810601ec03e8009001e02247e1400f8072027c004807b0dc249c4052808300fa28e47d280bf0e2e003c2c185312491003e041807d0dc249c47ae80811f2a34cc05b87730cf6479c00785a31ab102fe004807d010601ec04f86e114723e9401c92711eba02947e0804d0ab63ed422e80b780fa020c32183851f110226052808880f7029404f8039001202fc05b84ab018201f4040807b14723e3c07380c313cd039e040807d095649c47ac8f991a3e47f40c386390ab60132061d249122e1244018811103f6256c25440c18606163c0cb40b7813e0fbc00480a5016d02fe052809f0072002403e8b5301861c5c38a83ef139e36cc3c380c1012a49c405f40c3813e00e45a9870f0a3e03045428d9d032e1ca42f340c1814a002403f807d03cd02fe05f804d00fa1ce47dd855b1ec102fe03e8fab1f463d6c2ad89930ba62632052c0390bdd027e146809f0072002405f80a5294502fea51877f0e4502de03e80811f363e6439c8f8e814b01ec0a7872319560de433c8133122e05fa04fc00900fa020c37080811f2a0edc7d2829f0e5a00e4537807d010602047ca896b0bde3f0c044c7391f8100e6004807b00fe01f40408039031a06e47b2829903c100e6395884300721cac537800900fe01f4040809f014a02240dc8f650a3e3d9c05b81d100fe01f4280896f1edd02263958a6f0072027c04480a4816f0f7449b40a580fe02045ed8c45078a1ec4385875481131cac53784e10111027e4ae81bf129101364a083dd123500e63958a6f0b3603b4270808902550026004824f00721a4c1fe8d611386060c4a7403981560ac405b80bf0182030c03f8083010200e408d809f014a25244b389a517b61ec402687e70dba0e8a052c07f010601f404081b30ffe0b6c0db893c813f002401c811b013e0294055807f010602040d88949134a070c4e480e70d6e17740ce883e83871b941ad861c836301ec0d886e50d1e0a7c1b186cf0eb60efa0d8c0830362258c41c8970823701fc04189cb12ba26ec2a985d31a9900e600480ab0072070c08d895d12e613f41ef81c3013e029403f808120ee421c18383ed11c2156208dc0a5015601fc040811b037e072428190770a3e421a0e4c0ab039214040e8c3dd1231072603f808120ee0b2c1fd908083871e342e341bf80fe020449e8915063a1ffc96a829082370a0c2ac85cd037e24f408d8958837f020c04081bf01d225c20dfc31d19be1ffa01cc009014a020c0408949139600e414180e9139100e64a4807f010602045ed83c50f621f943f4883d10f21adc4e481bf0072173429541bf80fe020414e8da10e6106de48c89630c2e1ec20d9c07f01024b540d989450f62247a0d9c81b00fe020c2a941b180fe020c03e82db02361ffc5da89b681cf01fc4b389c91396039c4d2419d9046264c144859b188902260c68088830f49c48fe870f0e2e359c105418380fe25fc0d989aa8257020c04089491392272c074c6b7107a21d44bd4089811213f403f808300fa0204074895d126e1ec425d88030fcd03a603f808300fa020416d87ff25aa046c49987b112b1022603f8083010224f44b989710d6e20e442089630fd206343d88918801306c4387876300121cdc4358377000101a6387802300fe020c040808909c2002459780e910d60b4c0959075036213840048068825713840048a6f1b8a20a2074c70f09c200248d880e909561e4409594a30f2103a603e808303061b842708009165e0b447c182cd1f3e0ac42fa819b144a3e9413180e903ca3dfa0c1c4e100121c3c8d8807f00fa0dec0c181b91ed6061c30588011ee2118c7b4418789c21c3c00491b10a7e528a0c1c4e100121c3c8d88183031a528a034c37700d1060e2708197025716fc42740959f1a3f1c31b8fb88013020c03e872b049e00240958d328013093c9bc872b0156025415394a300110256127808301020252044c08301020224127937b012b18d4714408980462cbc04a868d0d22022204ac5a900d22cbc03f80810b7a10fc0c1804b030e0254059907920e211f476b41878096061c0d787af04ee18644a88b908307060c10d4187835e34ac30c409580fe020c84c80951db9060e09c80688113020c03e808111ce253c4ec89d301121c8435b4147922a0e3c45b40238046237c4ef412b8a6e493208cd299049d01a60008b2e804704ac4e18147023224e4041807f137a01a44c48289104621dc62183d90046243c40f8dc103ee1d3a011c08300fe) (ReplayFast.packedGroup 6 0x143467a8cc70eb6139406f8ce7039a028a008c0bf0e22004423f80311c8639c421f8057084212cc69c8d5104de0a8c6f940318006017405f80310c1213ca018c70f0e22158c2d540118e22004421f80f4802303d425980bf0e221c4c2398e3901ce1334696801101b60ac415e82f11bcd004605f8e39049209840698de68007000c073805d017e1cd471080b702221b4a001c03101ce017435f80bf0dce1bb4008857d000600fc03d85a10afe02dc1fb840b082207b406b82e70616016c6be83811bf9016e07280748007039c01886e70dda00442be8d8d01fe154405f805b000638d202dc71100b610fa001c0e500f636140e783811c0a050c73c82ef09de027c001800080b70174073850d00221b9c376857d1b1a16842bf80bf0e1e1c4438984211aa2130402d82850b86059c1038aa503c604a404a40ff817e1c44724807b01fe12cc23f8e7500ae10846a88d3b054637d207fc0bf052603a2008c03101ce017400880ff1d46046c743870f0e2216ac2338509087e39d208dc70f0e221db422e85ab0f1239d426d8509011a032a07fc011006211c4743876d08fa39d2008c031002203fc08d84711b11046e3b6847d1b0903fe00880ff1b25004602e80bf0e6a00442ab855b01fe3a0c1c08e1312aa1b4a07fc70f0e2216ac05f870f0e2603f692080d4802303f405f870f0e221c4c376814d002235dc419840b08220e842d585c502da22a405c40fd817e49043878713029900c6373870f0e221c4c3768d010062333c07e8cfd0afa155c534861303e2053207ec0e701fa02fc38787110b56183c07440fd8062039c2d08ccf0e1e1c4c2bf80fd19aa035407f80bf0816035c086c30b0702337207ec0bf0e1e1c4c0e980ed88220352018cd010e1e1c4c0768cfd006215440d58ccb012e054c66a86130bf20bea018cd0100622154665403181da33f409081ab021a155401891e519dd03b605f815b01d3104405b40e780ba02fc27940c38e1e1c440d5855114d1025e05f81530821017604b805d017e09ec38880c301ce33ac09a8cf91aa210842358cee81cf04d407380c3826a121407e8135090a03b4388805d012e02fc2108d5104f5025e38787b880bb1c3c02e8653017e0a14101805d017e1bac377870f0e6a1e1c6c5826905ea1f84341808d0236030a02ec135017e017467184851c7d017609a814700ba1b0c3638e9f0c8603b202ec147026a09bc38880e908e6121473f8e6d0fb6190c21f805700ba3a7c2598d35012e37ba0a3c1350e2233e43638147049203a42358ceb19de10fc02b87db0c8612cc663805d1a0a336404bc2ef012d051e09a8cf90d8e02fc39a871315c2098c66c8203045e36dc11941438c8637c436441358e1e1c4c08c80d482571c3c0e240d380ba02fc38887350e2608bc0bf8185088e1334069411b8dd61c3c39a87870d060ba208cc0bf24822602088c0bf057d03f60748e6c81eb01c4078c0f11af233ba078c46508e633aa076c4731cfd03a623f80e788ee33e206cc2191be5030e5948e60817f02dc07183430e1e1c4c05f865d0b7102fe06180b701c60cd438783d901b202fc1a086eb0dce1c1c3898b99167a0f4c5ec86991c4d038e387807b0e262a9457140d9816e1bbc5fa87f311b9030e05b80c313462372061c0b7081a03f405f86eb0dce0abc06b40c18b42181a05fc70f038a1c3c05b8343099d02de387871301a902ce1b08496815701ec57140a5847a4afa04fc1cf013d01862c683fe8003000403040a38002232a04fc0011505025603d84608113345470a408382a2059a03fc07f0b32088c462407f84562d0a03dc07b000e01fa040ca6d192e05e45f3406980d2102a03fc393071e30641c792170cb6304a03ec0d906e101ee1c583930e920e2c32d8b9280d31e3c051837080cb211491d404d87162e6201cc001035900ce168822880470e2c571401184ce0932007c9ed031d002e0558c1e8013001c071400180020e44004800700020e3447f40098002002447a8393000a22ea004c38d0003008c4a7800900020e2446d8005071e22c2004c009000a0e2447f400980120e3c00581d303ae230c03289de801700241e8807f00fa069c00483d100fa02043cb87710016085c162400b871e02043c992d5230622dc1c4878f116900260118009112a002c004802307122252005c88d000a0e3c442400180021a3c4ef800902322cba000c9df00120464005800f00222cbc0008005071e2332008c083010203a2007c9df0012046453789d88017002c4ef80090232008c4ac893d082a29bc4ae400b93be002408c88428013008c004895f0016243c002838f11ad002e01180090712257a004c02300d2002c09a8008801748a4004c9290012002c00783ef01060f74729807f01021ec43f483c50e61003e03f808311c624544a483c907ca4d6c3f387e9104621e42a9873f0a7625142e68b4f1281002e004807f0016173400788e3122a0f249ad93ab0a55003e00585cd00fe02040078005075e051a007c00b0b9a01fc0408389075e23c2005c0810016003c008891507de0f7c89840118102003c00583ef07ca44c2007c0392436003c03d807f0102175448d8a311281003e3158db30016003c00881af07de1ce404090a71c3a022489685fb013d004603e80810c7218dc7c28739274e3e3a005c00f00121c3c03e937b0302)))) (q (q (ReplayFast.packedGroup 6 0x2cf2004c00d005a29b4011800918a214746288b99010a23da011c00d017e30644f080c0801b008c63780bf1832003428d852118a200b40b8825d01210036018805b00ae2cf453683d7004631bc006802d013e325c2ea886510ce4c0434c83d900fa2e64048885108b5003602d8a6d18de17740188b3d07ae02fc60c802310be470443393011036122c34c83d90b6e05cc1df83bd050e1c04340868d185a32cc006405b817e032c60c403787a600b405f8c19192e4d340704023806201745cc80bf183200dc5368023014100de02d805d173200dc0168c5118de1484053405b80622cf402e8b9907a6015c6378037005a14842a28ca7017e3064034805b23861e7c61640698be6311a02ec03700620d6c40f874f23f2033c09e822880af02fc02e8c18806f02fc60c805d18de027c64b85d500622cf400a8a6d07ae329c05f8c1910ce4c0434d83d91952005c0348090806331bc04783511732028c6538031002a027c0488a6d192e005c1ea85d500ad00c60518ca7011e2e641a88c6f0e5a00b42a2852100d6325c0558031006e32a2055cca7005a1514637852100d6325c05f8c1901ba0404411881d10ee20bc9bf890307fa0f6434c8a6906cd01ae05f8c1900d602b4616810f14d9028e0478b9906a231bc05f8c1906aa02a4051802d0d1e0a7c64b80ab0d321a1424583a90c3605d2055c521120616544388173103a05a406240a9813e05ac04840a3932e02aa048c01514da2e641ea8c2d013e325c04881a318a1024600a8a6d17320f541a88c2d013e325c04881d507350246293801514da2e641ea8351185a02fc60c87750f66282c090813101461cc43cd83d500f6024457140a38a4e172419680b3115502460b981a9034a02440e980c91679027e05f8c1913c21e0401ac0bf183207c401a80d3167900d605f8c19024e31bc00a8a6d18a214a417b800710162e6405480b7002b028c007c007002a0354007828117ce2e641ab8351167a027c4d68ca68047030c011401583d6032c19f400f81aa278464b800f17ce063405080150166078c096820d006903560f180d3819202aa026c04d15c5032e40f8b99014a008a061c23d248102b603d8a7d15c5023e00280aa801f028c59e800f00bb14a412e8350801f0f942fa83c9073e056405e83b5260205cc5ee8c6e8013487c004859d243e29b439685250cfe278459e83d7001e05ec09f84191416023c1b0835100ea328c0cf8011194d003e2ce800f06a200141ad814106ea1b7c3a1400f992e30b427e921f14da2cf41eb867f0196180c65180ad0e32003c06e859d0a4a325c4f0805d0c42120c1b0835b027e0d4461684fd0186115c2f78be280bb487c536867f13c2328c02e836106b604fc1a88b9907aa032e64b8c2d09fa487c3018655015a003c65440c393c204fc616921f14da04cc08e83b9167901762ce872d0a4a278402e86ab0a91003e00380c31731002633f802d13c20024438808108361cfc39d8c1907b21a646558ca7133632a400784008013487c536800906a204545cc40c393c20e2c45340bf87ee028a05bca6d0242048c46a8c5081471d2c00280d48007000c261409f8006071a04bc0031aad02560018256811b000c53040778006201203ac0030ca101ce001811e80d7000c8d84067800633c2031c0030e6d0176001870480b723ec653805795f232a2007c1ed1152003a028cbf5113100e601c871d020e1d3201cc38d0071002e00181eb001646c499d89b88073001c0f48145000e023409d8e2a8063000c3ca402d805a0e340188c84805b00b45c240318e4e16a40168b8518ee00c490d8c5b1352485c01c8c7e806324bc61f402d800a01ec56740118c5200bc15280b300e6064a001c011000602fc38787110e6a015c36a802d006201443ed84b9038900b602b802d0b0a000c05f8475016e10449cb815f01863592018c011017e1cd402b86d50e1e1c4c7368e791c6a00c4362924105d9015e05b8011017e1cd43698118806300b400180bf0e1e1c4438980c3152223a46ae402d802202fc39a86d3005a000c0ae8011017e1c3c3898ea900ae390a016c011017e1c3c389802d1d52390c01880578d8616e2018c011017e1f3a016c02d002212e405f87350da604aa016c0311452158c8f2802d00221b9c32480e30d4a000a018c011017e1cd4369803100061c3c389805702ca3aa472186c302320bb202bc0bf01d100c60088003017e1c3c39a87130daa015c018855102ca058c208812501de0bb202bc057002202fc39a86d50dce1bb47548e430afa18447518e991d061b1408187890b85015e008844b1b1a12e402b8ea91b263a8c2ad862d18d1015e2258d8d0063000c38787110f9616aa008c0bf0e1e1c4c07e8003017e1c3c389801102ca03b2008c003002201dc05f870f0e2603546bb80bf13c9004603d8003017e1c3c38887350e26076c70d8aa505ca2dec06c40038022121c008805d0e1e1c4438980e70062333c00185090186332c04b8a90800700c46678011000601743878711087e33ac23180cb19de12645e084db011900c6073814b002216140b78003017e1c3c38887350e2618340358a691522018c14a810d081500460088cfd006203c40088cfd00061c441c18057199e159c0a8405780221c4439a843f00c633f40188cef00ce02fc671805d0d7e1b6436984c1099a) (q (ReplayFast.packedGroup 6 0x17fc02b8b74802b01ec0008a948027004400080070f75004600480010022485c1234011801200440f18411191a0004952805f172d004600492170012004c03087270b0a00045be8b9303760042009c009002601840008b7d172e237c00081dd1715004e000800716e600240308001002610d400c869116fa28741638b93089e0044004851b0e161c9c2c280010baa15740cf8815102e2e54404881d1062005429e4019801201843938585000201245c58b7d172e06ec5c940158bfe022c278803080270024000801100120184393858500022df41e18b928023237c5c54007925e0022002c503022d0006004921b006e0002001d217001100060148009000e0014001801900aa00040b08377242e371a000c00500f6000c0088db706e20054010804902ce3b8409c803d202a0b9c2f882ff061a1f5485d90ab217a070482c80e509de004c00090b3007e1db48584019801200140018db706e2005400380210092161400f803d01a217c417f802303ea17dc85d90ab202a05bc00c85170aae09d439281f2804704e40238ab4803f0024002807b00ca012456285891889005600481d3000a01ec0248065000e00840088167024204e40138ac5188a02bc05d4003802a000c00a81d300710056004802d000a0084003807b00ca009480f801f0e9e3f341b9835f06ba1c0c1bb901500662ffc55f8a9d078a00ec01185430b9a17642eb8014807700847e680050b0a14e40b680f7206100ce01081d90059007e01680250042405403d80070092058400f85f12072002403280050baa164c55f402d801200940109015000a01ec032800700922b145578c45005a05842c4801e805b0124010901f0e9e0dcc7e6837717b61c0c1ae835f078a17c40048bdb000a01946228ac5207200cc2f285e3002b00b400a8173032206bc4808a511eb640c417c82e30a723b240b29036804b00940e9800300731614008816e800700240e98049000a01ec03280070042000c0088167024204e40138ac5188a02bc2734027800a009c431886f17fd009e5fc81d713f90096004803b004e01ec0328021009224741c0802502ca3bc40b0800306ee0dcc5e6870306be24840c88033007201143c490ff08ce1a8201dc009000a012403d80650be224842ab8abf0b262b12013c00502722ad401385850a9d009e024802100f604e402c8105109a1c0c0cd8365123a0e0401281651de200ec0d78027047600cc883403b807633047c3405987023fba027c0b9067d00f60028088806f001c00183ee806700142ee85d31589009e2f8802c8043000c063401182120022001c009000a0d6c031803323f21d3c00181db0bb60194097816301f603ac4758d07009e12ba001c00300121d3c393815700d1000e004803300c61cb401392310006026446f835b23f21d3c02c8033103e1da40038005118a1604102801100420dc4068830f006e00f2013c0330996009a030d21b001100ce004921b001200cc3a7806100d2058c39340618e9e055c0304069800e042c034806b08d601b677c83811d9d01ae031800702163bd41c08eca80d3018c003810b08e6121488a8381208d00ce00488df00120d6c8fc874f00b21cb400381f90b6600cc59740638012486c004835b00c61c5422e40638e5a0232030c74f02aa054c3b3405d8e4e002202dc4ad26fd015e9138952809f1a5426b40318062134a026ca9507122ac2024c8df00110106208806301e60b6415d403d90e61462016c5c5005900e62e5802c80631294016401f800a00f200cc01f01f613c400c921b00f648c439386f702c6169c2d485db04020dd41e6804f0062026c1ef8bfe806f0d243e640358b0e300a00cc0190e4e059419f40198e4e03ec03c801902ca22a4206401f88621a4c03380fb09e201e490d8019003e1c9c2d4807f006900c603d8031009d00d603d804f167200c6030822d17fd008e2e9806c802f0f7c1ff40098072002200ac5c30059003e5b980051581003695f81e306561cb4668400b8b4a0654005800d00f6087a006c5a5001610fc0038195046e1ee404b825103b61162004c0bf18320024007800d03d60cfa006c015005a29b4006800917ce1c346664015802a00d40074015801e02fc60c89e10f01003e0078c6f192e00245f3800d078e1c341da400f8012003c040802d0a5a00540048be707ca00341e380170b8617b42e44015801e0024040802d002a31445368be7192e00341e381a31859005e245872b00122f9c1f2800d078e1294653845f00ee32a200ac00917ce00341e3870d1369003e0048be7001a0f1c38680bf1832003c05e4009801200360478b988013008c59e8009002a29b4006852d017e30644f083650122010c1c5879915c600c46288123002e36b40378173124a0b0450f401780120054536803118a2048c05f8c1900462cf41b28091002e32a41c58ae300ae27844cf887100861e640068ca7124a266c3e485cd07b21fb42048173008100c6004801514da27841b28091044220f40118057167a267c438800d0a5a1cb409f8171003a00bc1b08ca700ea0122011c009002a29b4006852d017e30644f0808f06a22e6404880a907aa005c65387ef0ea632a441e88710d361cec3e485cd07b21fb42e1848b0942234435b808713650026047800d017e30644f080c1001202fc60c81e317320d440268195006e) (ReplayFast.packedGroup 5 0x6469e40218012002c009800d0192486c001801d003f001400888370a061c3401a400b8012004c00680c92436002c001801f0039002e00480070036002c009921b187211dc011400b8036001c0058021189d008e00485d50e4e16149a68d448043002490d8003003a004c005800d0192007e0048503000e0004002811300221c34393858518050056004801b2436001c00180050e4e16145298a4f0376291a005c00900260034064801b2436000c00287270b0a002c00a8a710786296200ac003002a007632a8c68802b0024001800500221c9c2c289530caa203c0218a128017002400580110e4e16141aa836c80170024009921b0006001400887270b0a002c5338199100e204c0d08a568017005400487270b0a004466b880d0fee201c8d5814b003a085c00580710912004c00d921b0006007c010400b801a000c002816700160332010cc6918da0dfc445401f8012202441787270b0a156c2ff401d8012004c00d921b0a0631b43e2840c802b002400887270b0a335c4038813101e004c00680c9243600540218b22802b002439385850a3635c2009c009002200140248a6507aa001c62280132436005200dc009046a003200cc51b0032201a00ac0bb18c10036004807b24362b1c03d80071582005403d8005001a0024403851b002a1c9c2c28019902646ac2ea805a802b002403d88df15ad00360068010802701240028011000e3484622400d9a7a280a005c001000e00740178148800b078c009801500921444004800b0822005405a804902fa004c03d921b014a2b8400289f300121c9c0008157045e2dfc03d819b056201b40498f8b07023d7a005c0130032104419a800d008200243938019003e06f40ab8013002a002c2088335033601ec003843f0a220fdc00d401f8012104400c83350e4e058c0ed81bc8033002400a840d08220c043938019009603e40b18a35036900660048013081a104400a801911be486c0528ddf06020d2c003843f03360fdc92d818902a201ec00dcae1043e001478d90c120820904874401981e602c400d80530012486c04140158012237c04a833e802700240158009086248c437b8051191a078c2088301068e4c5c00488df03c610442188347002a004c3938167026e02c40278a20802b01cc05040138012078c2088347191a0c0411a872703b6058c3e38d9f067d004600480610002005490b8019002231a432a8b80802300240008011002a006490b801316d619545b44019846a0022009c0090002237c5c58013242e001c393858500322de41e18b9c8033002446f8001171613f4004800111be2e2c0099217000e1c9c2c285d50396))) (q (q (ReplayFast.packedGroup 3 0x12010c01d07122df200cc01b08720062002c0050099007e00285708013168c004401d800a2ffa00dc00517f100660028bf2802b001460b4013800a3032008c00516bd003e0028c12801b001458a400b8712003a002c009000e0124008870d0e4e161400581d3000a311400a83d5173e001c00d8c4f000b002400d921b001a31b4004800d0016074c00d800500221c9c2c280130baa180441788091a7a29aa009c0491929003600680092436000c00e400d8012002c0e9800d0092000c39385850026324400f87fb110d004e00487270b0a06ec009400b8012006c90d801300160084004800500221c9c2c28a6b18da) (ReplayFast.packedGroup 2 0x2c001805d0012012400380050b0a008c00e8011002617540068019001e1a44227855d103221dc9bf8067003d00362ea85d114ee301c27883d3089e0274006401180020042011c00b0006017400480490b0a00041c48b8b17262df422785d50037253456c855c8017001c00282490016006a002c00100f6)) (q (ReplayFast.packedGroup 1 0xc000802080070124002800b00060004003861d000e01742c285d5001a113c00d400d80ba16146508503002d001e02e85850026003c0dd8014800b) (ReplayFast.packedGroup 0 0x5d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41620 : (runProg 6 (evenMask 217) (s41620,get4 s41620 0) p41620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h50 h52 h54 h63 h64 h76 h79 h94 h100 h103 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7158,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),Z4914,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u28 Z1618 28),Z5622,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6414,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3951 u50 50) u114 114),Z7348,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5067 u50 50) u114 114),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R (R Z5824 u50 50) u114 114),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2766,Z6636,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4292 u50 50) u114 114),Z7598,(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5228,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,(R (R Z4568 u50 50) u114 114),Z7793,Z621⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5387,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2240,Z6198,Z2240,Z2240⟩,⟨Z3425,Z6941,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,Z7220,(R u65 Z24 65)⟩,⟨Z892,Z4950,Z892,Z892⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6464,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z288,(R (R Z4099 u50 50) u114 114),Z7405,Z288⟩,⟨Z1060,Z5108,Z1060,Z1060⟩,⟨Z1902,(R (R Z5854 u50 50) u114 114),Z1902,Z1902⟩,⟨(R u63 Z2833 63),Z6688,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z440,Z4392,Z7623,Z440⟩,⟨Z1204,Z5275,Z1204,Z1204⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6864,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z657,Z4615,Z657,Z657⟩,⟨Z1450,Z5413,Z1450,Z1450⟩,⟨(R u76 Z2275 76),Z6245,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3471,Z7001,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3809,Z7267,(R u1 Z40 1)⟩,⟨Z966,Z4989,Z966,Z966⟩,⟨(R Z1760 u100 100),Z5764,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,Z6516,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z4160,Z7463,(R u7 Z308 7)⟩,⟨(R Z1098 u54 54),(R (R Z5151 u50 50) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1951,Z5930,Z1951,Z1951⟩,⟨(R u52 Z2884 52),Z6733,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z482 76),Z4435,Z7677,(R u76 Z482 76)⟩,⟨Z1225,Z5304,Z1225,Z1225⟩,⟨(R Z2162 u46 46),Z6100,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4650 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1498 u94 94),Z5540,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2339,Z6308,Z2339,Z2339⟩,⟨Z3522,Z7024,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,Z7303,(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5032,Z982,Z982⟩,⟨(R u36 Z1819 36),(R (R Z5796 u50 50) u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6598,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4201,Z7533,(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),(R (R Z5180 u50 50) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5984,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6784,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4464,Z7769,(R u76 Z585 76)⟩,⟨(R u121 Z1279 121),Z5348,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6146,Z2217,Z2217⟩,⟨Z3372,Z6916,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4688 u50 50) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u27 Z1564 27),(R (R Z5572 u50 50) u114 114),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u63 Z2417 63),Z6360,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3591,Z7073,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,Z7164,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z4923,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5627,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2485,Z6424,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,Z7366,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5074,Z1025,Z1025⟩,⟨(R u36 Z1840 36),Z5829,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2771,Z6644,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z398 1),Z4299,Z7604,(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z5236,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6835,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z631,Z4583,Z7803,Z631⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5395,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u36 Z2244 36),Z6206,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3443,Z6965,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7229,(R u65 Z28 65)⟩,⟨Z904,Z4971,Z904,Z904⟩,⟨(R u65 Z1698 65),(R (R Z5739 u50 50) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6472,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z292,Z4108,Z7428,Z292⟩,⟨Z1072,Z5113,Z1072,Z1072⟩,⟨(R Z1919 u103 103),(R (R Z5860 u50 50) u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u63 Z2843 63),Z6698,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4399 u50 50) u114 114),Z7653,(R Z462 u12 12)⟩,⟨Z1209,(R (R Z5286 u50 50) u114 114),Z1209,Z1209⟩,⟨(R u121 Z2117 121),Z6068,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6869,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4625 u50 50) u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1464,Z5512,Z1464,Z1464⟩,⟨(R u76 Z2287 76),Z6260,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,Z7005,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7275,(R u1 Z44 1)⟩,⟨Z970,Z5013,Z970,Z970⟩,⟨(R (R Z1764 u100 100) u114 114),Z5772,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2661 u116 116),Z6522,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4168 u50 50) u114 114),Z7468,(R u7 Z316 7)⟩,⟨Z1103,Z5161,Z1103,Z1103⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨Z2907,Z6755,Z2907,Z2907⟩⟩,⟨⟨Z491,Z4443,Z7699,Z491⟩,⟨Z1229,Z5310,Z1229,Z1229⟩,⟨(R Z2185 u110 110),Z6112,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4659,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1509 62),Z5548,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2346 u110 110),Z6325,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,Z7326,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z986 52),(R (R Z5043 u50 50) u114 114),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z1823 36),(R (R Z5802 u50 50) u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,Z6606,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4232 u50 50) u114 114),Z7541,(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5185,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z6800,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4528,Z7776,(R u76 Z594 76)⟩,⟨(R u28 Z1300 28),Z5368,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2223,Z6158,Z2223,Z2223⟩,⟨Z3378,Z6924,Z3378,Z3378⟩⟩,⟨⟨Z799,Z4704,Z799,Z799⟩,⟨(R u63 Z1569 63),Z5577,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2428,Z6376,Z2428,Z2428⟩,⟨Z3596,Z7077,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z7185,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4931 u50 50) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5636,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6432,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z267,Z4067,Z7377,Z267⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z1876,(R (R Z5838 u50 50) u114 114),Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z6660,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4308,Z7608,(R u65 Z418 65)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨(R (R Z2077 u100 100) u103 103),Z6038,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6851,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z646 u79 79),Z4594,Z7812,(R Z646 u79 79)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5401,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u36 Z2250 36),Z6216,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3449,Z6974,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7257,(R u65 Z32 65)⟩,⟨(R Z913 u114 114),Z4976,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1704 65),Z5750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2623 52),Z6492,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z296,Z4123,Z7453,Z296⟩,⟨Z1076,(R (R Z5121 u50 50) u114 114),Z1076,Z1076⟩,⟨(R Z1923 u103 103),Z5869,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2858,Z6708,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z470 76),Z4406,Z7657,(R u76 Z470 76)⟩,⟨Z1215,(R (R Z5292 u50 50) u114 114),Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z6077,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6874,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z683,Z4632,Z683,Z683⟩,⟨(R Z1472 u61 61),Z5516,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z6270,Z2310,Z2310⟩,⟨Z3500,Z7011,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7283,(R u65 Z65 65)⟩,⟨(R u52 Z974 52),Z5017,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1777,(R (R Z5777 u50 50) u114 114),Z1777,Z1777⟩,⟨Z2665,Z6576,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4177,Z7478,(R u71 Z321 71)⟩,⟨Z1109,Z5167,Z1109,Z1109⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R (R Z2925 u116 116) u128 128),Z6760,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4448 u50 50) u114 114),Z7711,(R (R Z545 u79 79) u91 91)⟩,⟨Z1234,(R (R Z5334 u50 50) u114 114),Z1234,Z1234⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z3326,Z6897,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4676 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1516 62),Z5559,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2403,Z6332,Z2403,Z2403⟩,⟨Z3548,Z7055,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7335,Z141⟩,⟨(R u52 (R u28 Z990 28) 52),Z5048,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z1827 36),Z5811,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6614,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4259,Z7557,(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5199,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6004,Z2030,Z2030⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4539,Z7781,(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5375,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2232,Z6176,Z2232,Z2232⟩,⟨Z3386,Z6928,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z803 76),Z4715,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5584,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6384,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3645,Z7101,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7202,(R u65 Z20 65)⟩,⟨Z875,Z4939,Z875,Z875⟩,⟨(R u1 Z1672 1),(R (R Z5641 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6448,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z272,Z4088,Z7384,Z272⟩,⟨Z1051,Z5086,Z1051,Z1051⟩,⟨Z1893,Z5847,Z1893,Z1893⟩,⟨Z2825,Z6674,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4379,Z7618,(R u65 Z428 65)⟩,⟨Z1198,(R (R Z5262 u50 50) u114 114),Z1198,Z1198⟩,⟨(R (R Z2081 u100 100) u103 103),Z6048,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u121 Z3058 121),Z6857,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4602,Z7823,(R Z651 u79 79)⟩,⟨(R u28 Z1409 28),(R (R Z5406 u50 50) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2259 36),Z6232,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3456,Z6979,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7262,(R u1 Z36 1)⟩,⟨(R u27 Z932 27),Z4983,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u36 Z1723 36),Z5758,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2651,Z6506,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z4136,Z7457,(R u7 Z304 7)⟩,⟨Z1082,Z5125,Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5906,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6718,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4415,Z7672,(R u76 Z478 76)⟩,⟨Z1221,(R (R Z5299 u50 50) u114 114),Z1221,Z1221⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨(R u63 Z3231 63),Z6884,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4636,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1490,Z5534,Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),Z6292,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,Z7019,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7298,(R u65 Z69 65)⟩,⟨(R u28 Z978 28),Z5026,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5786,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2675 52),Z6584,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z334,Z4184,Z7506,Z334⟩,⟨Z1118,Z5174,Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5974,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6770,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4455,Z7720,(R u76 Z577 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5343,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨Z3352,Z6905,Z3352,Z3352⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4683 u50 50) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨(R u63 Z2411 63),Z6348,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3575,Z7061,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3886,Z7339,(R Z190 u100 100)⟩,⟨Z1008,Z5060,Z1008,Z1008⟩,⟨(R u36 Z1831 36),Z5819,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2757,Z6626,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4283,Z7577,(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2036 36),Z6010,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2958 121),Z6813,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,Z4560,Z7786,Z609⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5379,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z4724,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1608,(R (R Z5611 u50 50) u114 114),Z1608,Z1608⟩,⟨Z2461,Z6400,Z2461,Z2461⟩,⟨Z3663,Z7141,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7159,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4915 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1620,Z5623,Z1620,Z1620⟩,⟨(R (R Z2478 u46 46) u64 64),Z6416,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3959,Z7363,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5068,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u36 Z1836 36),(R (R Z5825 u50 50) u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2767,Z6638,Z2767,Z2767⟩⟩,⟨⟨Z387,Z4294,Z7599,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5229 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2047 36),Z6020,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2963 121),Z6823,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,Z4570,Z7795,Z623⟩,⟨(R u27 Z1352 27),Z5388,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7221,(R u65 Z25 65)⟩,⟨Z895,Z4966,Z895,Z895⟩,⟨(R u65 Z1692 65),(R (R Z5732 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6468,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,(R (R Z4100 u50 50) u114 114),Z7414,Z289⟩,⟨Z1064,(R (R Z5109 u50 50) u114 114),Z1064,Z1064⟩,⟨Z1903,(R (R Z5855 u50 50) u114 114),Z1903,Z1903⟩,⟨(R u63 Z2836 63),Z6690,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z459,Z4393,Z7629,Z459⟩,⟨Z1205,(R (R Z5279 u50 50) u114 114),Z1205,Z1205⟩,⟨(R u57 Z2100 57),Z6060,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6865,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z663,Z4616,Z663,Z663⟩,⟨Z1455,Z5415,Z1455,Z1455⟩,⟨(R u76 Z2278 76),Z6248,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3472,Z7002,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7268,(R u1 Z41 1)⟩,⟨(R Z967 u91 91),Z5008,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5766,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2658,Z6518,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),Z4163,Z7464,(R u7 Z309 7)⟩,⟨(R Z1100 u54 54),Z5155,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1953,Z5942,Z1953,Z1953⟩,⟨(R u52 Z2885 52),Z6735,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z483,Z4436,Z7678,Z483⟩,⟨Z1226,Z5305,Z1226,Z1226⟩,⟨Z2171,Z6104,Z2171,Z2171⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4651 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1499,Z5544,Z1499,Z1499⟩,⟨(R Z2342 u110 110),Z6316,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7314,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z983 52),Z5034,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z1820 36),Z5798,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6600,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4203,Z7534,(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R (R Z5181 u50 50) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4523,Z7770,(R u76 Z587 76)⟩,⟨(R u121 Z1280 121),Z5349,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6148,Z2220,Z2220⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z796 76),Z4694,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u27 Z1565 27),(R (R Z5573 u50 50) u114 114),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u63 Z2418 63),Z6366,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3593,Z7074,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7173,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4924,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5628,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2487,Z6425,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4058,Z7367,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5075,Z1032,Z1032⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6652,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4302,Z7605,(R u1 Z404 1)⟩,⟨(R u71 Z1172 71),Z5237,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z6032,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6848,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,Z4584,Z7804,Z632⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5397 u50 50) u114 114),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2245,Z6208,Z2245,Z2245⟩,⟨Z3445,Z6966,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7232,(R u65 Z29 65)⟩,⟨Z907,Z4972,Z907,Z907⟩,⟨(R u65 Z1700 65),(R (R Z5740 u50 50) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6476,Z2613,Z2613⟩⟩,⟨⟨Z293,Z4114,Z7435,Z293⟩,⟨Z1073,Z5118,Z1073,Z1073⟩,⟨(R Z1920 u103 103),Z5863,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2848,Z6700,Z2848,Z2848⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4400 u50 50) u114 114),Z7654,(R Z464 u12 12)⟩,⟨Z1210,Z5287,Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6070,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6870,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4627 u50 50) u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1469 u61 61),Z5513,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2289 u100 100),Z6264,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7278,(R u65 Z62 65)⟩,⟨Z971,Z5014,Z971,Z971⟩,⟨Z1765,(R (R Z5774 u50 50) u114 114),Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z6524,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4172,Z7474,(R u7 Z317 7)⟩,⟨Z1105,Z5162,Z1105,Z1105⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨Z2908,Z6757,Z2908,Z2908⟩⟩,⟨⟨Z493,Z4444,Z7701,Z493⟩,⟨Z1231,Z5327,Z1231,Z1231⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨Z3322,Z6894,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4663,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1510 62),Z5549,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,Z6326,Z2347,Z2347⟩,⟨Z3545,Z7041,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,Z7328,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5044 u50 50) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z5803 u50 50) u114 114),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2738,Z6608,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z343 7),Z4236,Z7546,(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5187,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6802,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4531 u50 50) u114 114),Z7777,(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1302 28),Z5370,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z6166,Z2224,Z2224⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨Z800,Z4709,Z800,Z800⟩,⟨Z1581,Z5578,Z1581,Z1581⟩,⟨(R (R Z2448 u103 103) u127 127),Z6377,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7190,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4932,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R (R Z5638 u50 50) u114 114),Z1659,Z1659⟩,⟨(R (R Z2503 u110 110) u128 128),Z6434,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z268,Z4070,Z7379,Z268⟩,⟨Z1047,Z5081,Z1047,Z1047⟩,⟨Z1879,(R (R Z5839 u50 50) u114 114),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6661,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4369,Z7612,(R u65 Z422 65)⟩,⟨Z1193,(R (R Z5241 u50 50) u114 114),Z1193,Z1193⟩,⟨(R (R Z2078 u100 100) u103 103),Z6040,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6852,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z647 u79 79),Z4595,Z7818,(R Z647 u79 79)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5403 u50 50) u114 114),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u36 Z2253 36),Z6218,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3451,Z6975,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7258,(R u65 Z33 65)⟩,⟨(R Z914 u114 114),Z4977,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1706,Z5753,Z1706,Z1706⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩,⟨⟨Z297,Z4124,Z7454,Z297⟩,⟨Z1077,Z5122,Z1077,Z1077⟩,⟨Z1924,Z5878,Z1924,Z1924⟩,⟨Z2864,Z6713,Z2864,Z2864⟩⟩,⟨⟨Z472,Z4407,Z7659,Z472⟩,⟨Z1217,Z5293,Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z6080,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),Z6875,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z689,Z4633,Z689,Z689⟩,⟨(R Z1473 u61 61),Z5517,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7289,(R u65 Z66 65)⟩,⟨(R u28 Z975 28),Z5018,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1782,Z5781,Z1782,Z1782⟩,⟨(R u52 Z2671 52),Z6577,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4179,Z7485,(R u71 Z325 71)⟩,⟨Z1112,Z5168,Z1112,Z1112⟩,⟨(R Z1971 u110 110),Z5968,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6764,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4450,Z7712,(R u76 Z573 76)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨Z2193,Z6126,Z2193,Z2193⟩,⟨Z3331,Z6898,Z3331,Z3331⟩⟩,⟨⟨Z758,(R (R Z4679 u50 50) u114 114),Z758,Z758⟩,⟨(R u62 Z1518 62),Z5561,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 Z2404 63),Z6334,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,Z7056,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3883,Z7336,(R u36 Z160 36)⟩,⟨Z997,Z5052,Z997,Z997⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5812,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6616,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4262,Z7569,(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5200,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,Z6005,Z2032,Z2032⟩,⟨(R u121 Z2955 121),Z6810,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4543,Z7782,Z599⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5376 u50 50) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨Z3388,Z6929,Z3388,Z3388⟩⟩,⟨⟨Z804,Z4716,Z804,Z804⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R Z5602 u50 50) u114 114),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6386,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3649,Z7112,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7206,(R u65 Z21 65)⟩,⟨Z885,Z4942,Z885,Z885⟩,⟨(R u1 Z1677 1),Z5643,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2507,Z6452,Z2507,Z2507⟩⟩,⟨⟨Z284,Z4092,Z7387,Z284⟩,⟨Z1054,Z5102,Z1054,Z1054⟩,⟨Z1894,Z5848,Z1894,Z1894⟩,⟨(R u63 Z2827 63),Z6676,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4387,Z7619,(R u65 Z430 65)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z6050,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6858,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z652,Z4603,Z7833,Z652⟩,⟨(R u28 Z1412 28),Z5408,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2271,Z6236,Z2271,Z2271⟩,⟨Z3458,Z6981,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z7264,(R u1 Z37 1)⟩,⟨Z940,(R (R Z4985 u50 50) u114 114),Z940,Z940⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨Z2652,Z6508,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z4139,Z7458,(R u7 Z305 7)⟩,⟨Z1084,Z5141,Z1084,Z1084⟩,⟨(R (R Z1948 u46 46) u54 54),Z5910,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6724,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4416,Z7673,(R u76 Z479 76)⟩,⟨Z1222,(R (R Z5300 u50 50) u114 114),Z1222,Z1222⟩,⟨(R Z2157 u46 46),Z6090,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6885,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4639,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1495 u94 94),(R (R Z5536 u50 50) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6294,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3517,Z7021,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7299,(R u65 Z70 65)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5027,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5790 u50 50) u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6588,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,Z7516,(R u7 Z335 7)⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z5976,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2935 57),Z6772,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4457,Z7722,(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),Z5344,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,⟨Z3353,Z6908,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4684 u50 50) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u27 Z1554 27),(R (R Z5566 u50 50) u114 114),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3583,Z7062,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z194,Z3899,Z7340,Z194⟩,⟨(R Z1017 u92 92),Z5064,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5820,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2758,Z6628,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4286,Z7582,(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R u121 Z2959 121),Z6814,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z611,Z4562,Z7787,Z611⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5380,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2237,Z6188,Z2237,Z2237⟩,⟨Z3418,Z6938,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),Z4908,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1611 28),Z5613,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2463,Z6404,Z2463,Z2463⟩,⟨Z3666,Z7142,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7160,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4917,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1623 28),Z5625,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2479 u64 64),Z6418,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4051,Z7364,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5069,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R Z5826 u50 50) u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2769,Z6640,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z389 1),Z4296,Z7601,(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z5230,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2048 36),Z6026,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2964 121),Z6824,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z624,Z4575,Z7798,Z624⟩,⟨(R u27 Z1358 27),(R (R Z5391 u50 50) u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨Z3428,Z6959,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7223,(R u65 Z26 65)⟩,⟨Z901,Z4968,Z901,Z901⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6469,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z290,Z4102,Z7417,Z290⟩,⟨Z1067,Z5110,Z1067,Z1067⟩,⟨Z1905,(R (R Z5857 u50 50) u114 114),Z1905,Z1905⟩,⟨Z2837,Z6692,Z2837,Z2837⟩⟩,⟨⟨Z460,Z4396,Z7637,Z460⟩,⟨Z1206,Z5280,Z1206,Z1206⟩,⟨(R u121 Z2112 121),Z6065,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6866,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4623,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1459,Z5510,Z1459,Z1459⟩,⟨(R u76 Z2281 76),Z6252,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3473,Z7003,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,Z7272,(R u1 Z42 1)⟩,⟨(R Z968 u91 91),Z5010,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5768 u50 50) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2659,Z6520,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4166 u50 50) u114 114),Z7465,(R u7 Z314 7)⟩,⟨(R Z1101 u54 54),Z5158,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1954,Z5950,Z1954,Z1954⟩,⟨Z2888,Z6742,Z2888,Z2888⟩⟩,⟨⟨Z485,Z4439,Z7684,Z485⟩,⟨Z1227,Z5307,Z1227,Z1227⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨Z3319,Z6890,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4652 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1504 62),(R (R Z5545 u50 50) u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2344 u110 110),Z6318,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3527,Z7027,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7320,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5036 u50 50) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5799,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2719,Z6602,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),Z4224,Z7535,(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z5183,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6787,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u76 Z590 76),Z4524,Z7771,(R u76 Z590 76)⟩,⟨Z1288,Z5350,Z1288,Z1288⟩,⟨Z2221,Z6150,Z2221,Z2221⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z797 76),Z4696,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z5574 u50 50) u114 114),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u63 Z2420 63),Z6368,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3594,Z7075,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7179,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4926,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5632 u50 50) u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2489,Z6426,Z2489,Z2489⟩⟩,⟨⟨Z247,Z4059,Z7369,Z247⟩,⟨Z1038,Z5078,Z1038,Z1038⟩,⟨Z1873,Z5832,Z1873,Z1873⟩,⟨(R u126 Z2806 126),Z6654,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4304,Z7606,(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),Z5238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6034,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6849,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z635,Z4591,Z7808,Z635⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5399,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u36 Z2247 36),Z6210,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3446,Z6968,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7234,(R u65 Z30 65)⟩,⟨Z911,(R (R Z4973 u50 50) u114 114),Z911,Z911⟩,⟨(R u65 Z1701 65),(R (R Z5741 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2619 52),Z6480,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z294,Z4115,Z7438,Z294⟩,⟨Z1074,Z5119,Z1074,Z1074⟩,⟨(R Z1921 u103 103),Z5864,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2852,Z6705,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z467 76),Z4404,Z7655,(R u76 Z467 76)⟩,⟨Z1212,Z5288,Z1212,Z1212⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6871,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z679,(R (R Z4628 u50 50) u114 114),Z679,Z679⟩,⟨(R Z1470 u61 61),Z5514,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2295,Z6268,Z2295,Z2295⟩,⟨Z3495,Z7008,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7279,(R u65 Z63 65)⟩,⟨(R u28 Z972 28),(R (R Z5015 u50 50) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1771 36),(R (R Z5775 u50 50) u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2663 u116 116),Z6532,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4175,Z7475,(R u71 Z318 71)⟩,⟨Z1106,Z5163,Z1106,Z1106⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨Z2914,Z6758,Z2914,Z2914⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4446 u50 50) u114 114),Z7706,(R Z515 u12 12)⟩,⟨Z1232,Z5332,Z1232,Z1232⟩,⟨(R Z2187 u110 110),Z6118,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1513 62),Z5551,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3546,Z7044,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,Z7329,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R Z5045 u50 50) u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u36 Z1825 36),(R (R Z5804 u50 50) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6610,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4240,Z7552,(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5188,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6000,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4532 u50 50) u114 114),Z7778,(R (R u76 Z596 76) u92 92)⟩,⟨Z1313,Z5371,Z1313,Z1313⟩,⟨Z2226,Z6168,Z2226,Z2226⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z801 76),Z4710,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1600 u79 79) u91 91),Z5581,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6380,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3620,Z7089,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7193,(R u1 Z18 1)⟩,⟨Z859,Z4933,Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5639 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6436,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z269,Z4071,Z7380,Z269⟩,⟨Z1049,(R (R Z5082 u50 50) u114 114),Z1049,Z1049⟩,⟨Z1885,(R (R Z5840 u50 50) u114 114),Z1885,Z1885⟩,⟨(R u126 Z2818 126),Z6664,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4371,Z7613,(R u65 Z424 65)⟩,⟨Z1195,Z5242,Z1195,Z1195⟩,⟨(R (R Z2079 u100 100) u103 103),Z6042,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z3046 121),Z6855,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u79 79),Z4596,Z7819,(R Z649 u79 79)⟩,⟨(R u28 Z1405 28),(R (R Z5404 u50 50) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2254,Z6220,Z2254,Z2254⟩,⟨Z3454,Z6976,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7259,(R u65 Z34 65)⟩,⟨(R Z915 u114 114),Z4980,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,Z5754,Z1712,Z1712⟩,⟨Z2629,Z6502,Z2629,Z2629⟩⟩,⟨⟨Z298,Z4127,Z7455,Z298⟩,⟨Z1078,Z5123,Z1078,Z1078⟩,⟨Z1928,Z5894,Z1928,Z1928⟩,⟨(R (R Z2872 u103 103) u127 127),Z6715,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z476,Z4408,Z7661,Z476⟩,⟨Z1219,Z5296,Z1219,Z1219⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6877,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4634,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1484,Z5518,Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),Z6276,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z7016,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,Z7294,(R u65 Z67 65)⟩,⟨Z976,Z5019,Z976,Z976⟩,⟨Z1791,Z5783,Z1791,Z1791⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6578,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4180,Z7492,(R u71 Z328 71)⟩,⟨Z1114,Z5170,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z5970,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2928 u128 128),Z6766,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4452,Z7718,(R u76 Z574 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5338,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2194,Z6128,Z2194,Z2194⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨Z762,(R (R Z4680 u50 50) u114 114),Z762,Z762⟩,⟨(R u62 Z1519 62),Z5562,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2407 63),Z6340,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,Z7337,(R Z162 u12 12)⟩,⟨Z999,Z5054,Z999,Z999⟩,⟨(R u36 Z1829 36),Z5814,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2748,Z6618,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z364 71),Z4263,Z7571,(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z5202 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2033,Z6006,Z2033,Z2033⟩,⟨(R u121 Z2956 121),Z6811,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z602,Z4555,Z7783,Z602⟩,⟨(R Z1339 u94 94),Z5377,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z6180,Z2234,Z2234⟩,⟨Z3412,Z6931,Z3412,Z3412⟩⟩,⟨⟨(R Z808 u79 79),Z4722,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z5608,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2454,Z6390,Z2454,Z2454⟩,⟨Z3651,Z7122,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7209,(R u65 Z22 65)⟩,⟨(R Z888 u50 50),(R (R Z4946 u50 50) u114 114),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u1 Z1678 1),Z5647,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z6457,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z286,Z4094,Z7394,Z286⟩,⟨Z1056,Z5106,Z1056,Z1056⟩,⟨Z1895,Z5850,Z1895,Z1895⟩,⟨(R u63 Z2830 63),Z6680,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4390,Z7620,(R u65 Z431 65)⟩,⟨Z1202,Z5270,Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨Z653,Z4606,Z7837,Z653⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5409,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u76 Z2272 76),Z6240,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3469,Z6983,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,Z7265,(R u1 Z38 1)⟩,⟨Z950,Z4986,Z950,Z950⟩,⟨Z1756,Z5761,Z1756,Z1756⟩,⟨Z2655,Z6512,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z4140,Z7460,(R u7 Z306 7)⟩,⟨Z1088,(R (R Z5142 u50 50) u114 114),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5918,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6725,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4427,Z7674,(R u76 Z480 76)⟩,⟨Z1223,(R (R Z5301 u50 50) u114 114),Z1223,Z1223⟩,⟨(R Z2159 u46 46),Z6092,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6886,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4643,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1496 u94 94),Z5537,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,Z6300,Z2334,Z2334⟩,⟨Z3519,Z7022,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7300,(R u65 Z71 65)⟩,⟨(R u52 Z980 52),(R (R Z5030 u50 50) u114 114),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5793,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6589,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4199,Z7518,(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R (R Z5178 u50 50) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z6773,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4459,Z7723,(R u76 Z581 76)⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u59 59),Z6138,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3355,Z6911,Z3355,Z3355⟩⟩,⟨⟨Z782,(R (R Z4686 u50 50) u114 114),Z782,Z782⟩,⟨(R u63 Z1557 63),Z5568,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2413 63),Z6352,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7064,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3911,Z7342,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5065,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u36 Z1833 36),Z5821,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2761,Z6632,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4290 u50 50) u114 114),Z7584,(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2041 36),Z6014,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2960 121),Z6817,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z615,(R (R Z4566 u50 50) u114 114),Z7788,Z615⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R Z5384 u50 50) u114 114),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2238,Z6190,Z2238,Z2238⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),Z4911,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1612 28),Z5615,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2472,Z6406,Z2472,Z2472⟩,⟨Z3670,Z7146,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3707,Z7162,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z4919,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R (R Z5626 u50 50) u114 114),Z1640,Z1640⟩,⟨(R (R Z2480 u46 46) u64 64),Z6420,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4052,Z7365,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5828,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2770,Z6642,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z392 1),Z4298,Z7602,(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5231,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,Z6028,Z2054,Z2054⟩,⟨Z2965,Z6833,Z2965,Z2965⟩⟩,⟨⟨Z625,Z4582,Z7799,Z625⟩,⟨(R (R u27 Z1367 27) u59 59),Z5393,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2243,Z6204,Z2243,Z2243⟩,⟨Z3441,Z6962,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7224,(R u65 Z27 65)⟩,⟨Z902,Z4969,Z902,Z902⟩,⟨(R u65 Z1695 65),(R (R Z5738 u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6470,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z291,Z4107,Z7425,Z291⟩,⟨Z1070,Z5111,Z1070,Z1070⟩,⟨Z1914,(R (R Z5858 u50 50) u114 114),Z1914,Z1914⟩,⟨(R u63 Z2839 63),Z6697,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4398 u50 50) u114 114),Z7652,(R Z461 u12 12)⟩,⟨Z1207,Z5282,Z1207,Z1207⟩,⟨(R u121 Z2115 121),Z6066,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6868,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4624,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1461,Z5511,Z1461,Z1461⟩,⟨(R u76 Z2284 76),Z6257,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3488,Z7004,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7273,(R u1 Z43 1)⟩,⟨(R Z969 u91 91),Z5012,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1763 u114 114),Z5770,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2660 u116 116),Z6521,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4167 u50 50) u114 114),Z7467,(R u7 Z315 7)⟩,⟨(R Z1102 u54 54),(R (R Z5159 u50 50) u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u52 Z2897 52),Z6751,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z486,Z4440,Z7697,Z486⟩,⟨Z1228,Z5308,Z1228,Z1228⟩,⟨(R Z2183 u110 110),Z6110,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3320,Z6892,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1507 62),Z5547,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2345 u110 110),Z6324,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3531,Z7035,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7323,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 (R u28 Z985 28) 52),(R (R Z5042 u50 50) u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u36 Z1822 36),Z5800,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2731,Z6604,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4231 u50 50) u114 114),Z7540,(R u7 Z341 7)⟩,⟨Z1129,Z5184,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5994,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z6793,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4527,Z7772,(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1291 28),(R (R Z5367 u50 50) u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2222,Z6152,Z2222,Z2222⟩,⟨Z3376,Z6923,Z3376,Z3376⟩⟩,⟨⟨Z798,Z4700,Z798,Z798⟩,⟨(R u63 Z1568 63),(R (R Z5575 u50 50) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2423,Z6374,Z2423,Z2423⟩,⟨Z3595,Z7076,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7182,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5634,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2498,Z6428,Z2498,Z2498⟩⟩,⟨⟨Z263,Z4060,Z7371,Z263⟩,⟨Z1044,Z5079,Z1044,Z1044⟩,⟨Z1874,Z5833,Z1874,Z1874⟩,⟨(R u126 Z2807 126),Z6656,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4307,Z7607,(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z6036,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6850,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,Z4592,Z7809,Z644⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5400,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2248,Z6212,Z2248,Z2248⟩,⟨Z3447,Z6973,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7242,(R u65 Z31 65)⟩,⟨(R Z912 u114 114),Z4975,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2620 52),Z6484,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z295,Z4116,Z7440,Z295⟩,⟨Z1075,Z5120,Z1075,Z1075⟩,⟨Z1922,Z5866,Z1922,Z1922⟩,⟨Z2855,Z6706,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z469 76),Z4405,Z7656,(R u76 Z469 76)⟩,⟨Z1213,Z5290,Z1213,Z1213⟩,⟨(R u121 Z2123 121),Z6076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3190 62),Z6873,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z680,Z4630,Z680,Z680⟩,⟨(R Z1471 u61 61),(R (R Z5515 u50 50) u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2308,Z6269,Z2308,Z2308⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,Z7282,(R u65 Z64 65)⟩,⟨Z973,Z5016,Z973,Z973⟩,⟨(R u36 Z1773 36),(R (R Z5776 u50 50) u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2664 u116 116),Z6572,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4176,Z7476,(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5166 u50 50) u114 114),Z1108,Z1108⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨Z2920,Z6759,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4447 u50 50) u114 114),Z7707,(R u76 Z523 76)⟩,⟨Z1233,Z5333,Z1233,Z1233⟩,⟨(R Z2188 u110 110),Z6120,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4675 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1515 62),Z5552,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2402,Z6330,Z2402,Z2402⟩,⟨Z3547,Z7047,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7334,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z989 52),Z5047,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R (R Z5805 u50 50) u114 114),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6612,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4247,Z7553,(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4536,Z7779,(R (R u76 Z597 76) u92 92)⟩,⟨Z1322,Z5374,Z1322,Z1322⟩,⟨Z2230,Z6172,Z2230,Z2230⟩,⟨Z3385,Z6927,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z802 76),Z4714,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z5582,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6382,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3627,Z7098,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7196,(R u65 Z19 65)⟩,⟨Z864,Z4938,Z864,Z864⟩,⟨(R u1 Z1666 1),(R (R Z5640 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u128 128),Z6440,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z270,Z4072,Z7383,Z270⟩,⟨Z1050,Z5084,Z1050,Z1050⟩,⟨Z1888,(R (R Z5841 u50 50) u114 114),Z1888,Z1888⟩,⟨(R Z2821 u114 114),Z6672,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4372,Z7615,(R u65 Z427 65)⟩,⟨Z1197,Z5243,Z1197,Z1197⟩,⟨(R Z2080 u103 103),Z6044,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z3047 121),Z6856,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z650,(R (R Z4598 u50 50) u114 114),Z7822,Z650⟩,⟨(R u28 Z1407 28),(R (R Z5405 u50 50) u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2256 36),Z6224,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3455,Z6977,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7261,Z35⟩,⟨(R Z916 u114 114),Z4981,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1717,Z5757,Z1717,Z1717⟩,⟨Z2632,Z6504,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4135,Z7456,(R u7 Z302 7)⟩,⟨Z1079,Z5124,Z1079,Z1079⟩,⟨Z1931,Z5898,Z1931,Z1931⟩,⟨(R Z2874 u103 103),Z6716,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u76 Z477 76),Z4411,Z7667,(R u76 Z477 76)⟩,⟨Z1220,(R (R Z5298 u50 50) u114 114),Z1220,Z1220⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6880,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4635,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6284,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,Z7017,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7295,(R u65 Z68 65)⟩,⟨(R u52 Z977 52),(R (R Z5023 u50 50) u114 114),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1805,Z5784,Z1805,Z1805⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6580,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4183,Z7495,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1115,(R (R Z5172 u50 50) u114 114),Z1115,Z1115⟩,⟨(R Z1974 u110 110),Z5972,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6767,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4453,Z7719,(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z6133,Z2196,Z2196⟩,⟨Z3351,Z6901,Z3351,Z3351⟩⟩,⟨⟨Z774,(R (R Z4682 u50 50) u114 114),Z774,Z774⟩,⟨(R u62 Z1520 62),Z5563,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2409 63),Z6346,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3885,Z7338,(R u76 Z184 76)⟩,⟨Z1002,Z5057,Z1002,Z1002⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z5817 u50 50) u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2755,Z6620,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),Z4264,Z7572,(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5204,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2035 36),Z6008,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2957 121),Z6812,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z606,Z4559,Z7784,Z606⟩,⟨(R (R Z1340 u92 92) u94 94),Z5378,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z3413,Z6934,Z3413,Z3413⟩⟩,⟨⟨Z811,Z4723,Z811,Z811⟩,⟨Z1606,Z5610,Z1606,Z1606⟩,⟨Z2459,Z6392,Z2459,Z2459⟩,⟨Z3656,Z7139,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7218,(R u65 Z23 65)⟩,⟨Z891,Z4948,Z891,Z891⟩,⟨Z1680,Z5648,Z1680,Z1680⟩,⟨(R u57 Z2521 57),Z6460,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z287,(R (R Z4098 u50 50) u114 114),Z7396,Z287⟩,⟨Z1058,Z5107,Z1058,Z1058⟩,⟨Z1897,(R (R Z5853 u50 50) u114 114),Z1897,Z1897⟩,⟨Z2831,Z6686,Z2831,Z2831⟩⟩,⟨⟨Z436,Z4391,Z7622,Z436⟩,⟨Z1203,(R (R Z5271 u50 50) u114 114),Z1203,Z1203⟩,⟨(R u57 Z2091 57),Z6056,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6863,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z654,Z4608,Z7845,Z654⟩,⟨Z1447,Z5412,Z1447,Z1447⟩,⟨Z2274,Z6244,Z2274,Z2274⟩,⟨Z3470,Z6986,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,Z7266,(R u1 Z39 1)⟩,⟨(R Z964 u91 91),Z4987,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5762 u50 50) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2656,Z6514,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z307 7),Z4156,Z7462,(R u7 Z307 7)⟩,⟨Z1090,Z5148,Z1090,Z1090⟩,⟨(R (R Z1950 u46 46) u54 54),Z5926,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2878,Z6732,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z481 76),Z4432,Z7675,(R u76 Z481 76)⟩,⟨Z1224,Z5303,Z1224,Z1224⟩,⟨(R Z2161 u46 46),Z6098,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6887,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1497 u94 94),Z5538,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,Z6304,Z2336,Z2336⟩,⟨Z3521,Z7023,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7301,Z88⟩,⟨(R u28 Z981 28),Z5031,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1817 u103 103),Z5794,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 Z2684 52),Z6592,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4200,Z7531,(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R (R Z5179 u50 50) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5980,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z6775,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4463,Z7729,(R u76 Z583 76)⟩,⟨(R u121 Z1271 121),(R (R Z5346 u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u59 59),Z6142,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4687 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5570,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R u63 Z2415 63),Z6356,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3589,Z7070,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,Z7347,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1019 u116 116),Z5066,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5823 u50 50) u114 114),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2764,Z6634,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4291 u50 50) u114 114),Z7597,(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2042 36),Z6016,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2961 121),Z6820,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R (R Z4567 u50 50) u114 114),Z7791,Z620⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5386,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2239,Z6192,Z2239,Z2239⟩,⟨Z3424,Z6940,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z828 1),Z4912,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1614,(R (R Z5619 u50 50) u114 114),Z1614,Z1614⟩,⟨(R (R Z2475 u46 46) u64 64),Z6408,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3671,Z7152,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41620 ok41620)
