import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s17358 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 6272613642368306118676) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1107989974287270054) (lf 1099008067021611234) (lf 105563585773596)) (node (lf 117108525670547) (lf 9445602264933595545776) (lf 15906676909) (lf 126456722931776)) (node (lf 106113677910173) (lf 44535388921869) (lf 136904835801273) (lf 2007108)) (node (lf 103915460010125) (lf 5973385289) (lf 3391803) (lf 96767761055776))) (node (node (node (lf 9887797112474236461060) (lf 7010483408616565243930) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 855787295844221082) (lf 135805324288199) (lf 9371972895929856196636)) (node (lf 50031738724379) (lf 55530505183301) (lf 974947) (lf 126457528238156)) (node (lf 15235113123) (lf 7449862223) (lf 1941693) (lf 792723702625468452)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 3391829) (lf 114360215797796))) (node (node (node (lf 1695889) (lf 8560289139485441769508) (lf 1695889) (lf 1695889)) (lf 12953575611) (lf 7047274569) (lf 1409068)) (node (lf 88521223397525) (lf 126457663250626) (lf 1859795) (lf 9150611997831264501844)) (node (lf 11745419427) (lf 114912791199944) (lf 17249018049) (lf 12349177868)) (node (lf 105564995961004) (lf 6241820701) (lf 3309935) (lf 127555160834096))) (node (node (lf 1812127763) (lf 1581121) (lf 16040878251) (lf 126456320278586)) (node (lf 6375858207) (lf 1044953874766045382) (lf 2040055) (lf 2080894)) (node (lf 12550774955) (lf 1744981) (lf 3490073) (lf 90170020102166)) (node (lf 20669825044) (lf 15369789635) (lf 3473789) (lf 15570108484)))) (node (node (node (node (lf 1335443) (lf 7969714097152671875092) (lf 1335443) (lf 1335443)) (lf 1107989973884518550) (lf 1099008067021611172) (lf 8412670146501176623132)) (node (lf 116558232961156) (lf 9445602263833815416992) (lf 69826438291503) (lf 116561655005256)) (node (lf 105563922088080) (lf 114912724082829) (lf 9187586568371679461560) (lf 16443490398)) (node (lf 8707655931444491223180) (lf 991321) (lf 3375425) (lf 108862389141536))) (node (node (node (lf 112711552868493) (lf 1044936279357980704) (lf 112711552868493) (lf 112711552868493)) (lf 12953559227) (lf 127008828350631) (lf 7527136367765052981292)) (node (lf 102814874558611) (lf 97926681079912863791333380) (lf 1007667) (lf 9150611993433217990732)) (node (lf 368677) (lf 16040730831) (lf 14093884496544902529086) (lf 1103503965503078436)) (node (lf 12819226795) (lf 122610245066955) (lf 3359067) (lf 96768163708966))) (node (node (node (lf 113261375897744) (lf 127555697705028) (lf 113261375897744) (lf 113261375897744)) (lf 12953575599) (lf 136904835916005) (lf 9371972904725949218860)) (node (lf 103914386137229) (lf 57729259987013) (lf 2040053) (lf 139652204838996)) (node (lf 3288653861) (lf 114912791167120) (lf 3449251) (lf 127552744914956)) (node (lf 1466419) (lf 140202699612367) (lf 3539315) (lf 13960151120))) (node (node (lf 14161191059) (lf 175926222913568) (lf 130857723248810) (lf 9150611983537613340730)) (node (lf 14966595743) (lf 127557846040777) (lf 2039929) (lf 139653278580836)) (node (lf 1417261) (lf 12544200348022960848916) (lf 3457321) (lf 104463671476246)) (node (lf 12819308711) (lf 15504007331) (lf 3383707) (lf 114362765934666)))) (node (node (node (node (lf 1089541) (lf 8191327227616722354196) (lf 1089541) (lf 1089541)) (lf 34638576050203) (lf 61029808365607) (lf 119857237147676)) (node (lf 10604437650) (lf 5033746499) (lf 16040911055) (lf 136352864600136)) (node (lf 11208532131) (lf 1062963875027697804) (lf 1007675) (lf 1103472078591655956)) (node (lf 3288719403) (lf 136903762026697) (lf 3547567) (lf 130852622024736))) (node (node (node (lf 112711552966797) (lf 8560081973902582349860) (lf 112711552966797) (lf 112711552966797)) (lf 12953559197) (lf 9076870068535266394310) (lf 105564659515436)) (node (lf 120409073868947) (lf 113812943986883) (lf 13651140118577370775602) (lf 119860995244116)) (node (lf 125905692565667) (lf 14966972615) (lf 140204310388959) (lf 1103509466550960216)) (node (lf 16040583343) (lf 122060489244874) (lf 3514795) (lf 114360350015526))) (node (node (node (lf 5436088337) (lf 1044949475108126800) (lf 5436088337) (lf 5436088337)) (lf 140200686117023) (lf 136355080093924) (lf 105565599039546)) (node (lf 846763051944411276) (lf 48933703852101) (lf 8523817079) (lf 136354072559706)) (node (lf 162734700544036) (lf 6107603027) (lf 3244301) (lf 91269397528596)) (node (lf 1532083) (lf 139652943790238) (lf 3449251) (lf 15973417070))) (node (node (lf 12013756563) (lf 106115691323553) (lf 1941613) (lf 112163071557696)) (node (lf 12819095703) (lf 13893214411) (lf 206716307046488) (lf 16442884116)) (node (lf 26941055082509) (lf 134154714497172) (lf 3244337) (lf 130851950936086)) (node (lf 16577405095) (lf 59930430971941) (lf 7527046286976412385308) (lf 127557308317776)))) (node (node (node (node (lf 11074117765) (lf 7010483406417541988374) (lf 11074117765) (lf 11074117765)) (lf 103916399583387) (lf 128108608643271) (lf 126454307012636)) (node (lf 5972959253) (lf 14161633475) (lf 140203773452495) (lf 116561923440716)) (node (lf 11476983971) (lf 5436465223) (lf 2105581) (lf 1103496267847827476)) (node (lf 3154468903) (lf 1794139) (lf 3162443) (lf 12349374500))) (node (node (node (lf 918828892453732493) (lf 1044925280483311652) (lf 918828892453732493) (lf 918828892453732493)) (lf 69823350956091) (lf 1908841) (lf 9150503889449974857772)) (node (lf 981886983818403986) (lf 113263121064130) (lf 2007219) (lf 126458065109076)) (node (lf 125355399856260) (lf 12396576851988690042896) (lf 1153061708849987774) (lf 90169349013516)) (node (lf 11215908654132681342992) (lf 6241869909) (lf 3506533) (lf 12349472816))) (node (node (node (lf 14026940557) (lf 8560289168072744091736) (lf 14026940557) (lf 14026940557)) (lf 140200551866527) (lf 16040960203) (lf 119859250413626)) (node (lf 4228128799) (lf 119311039013063) (lf 1040503) (lf 136354743648356)) (node (lf 1342104577880973346) (lf 14295916691) (lf 3260687) (lf 118757188632596)) (node (lf 12550824083) (lf 1859683) (lf 3219847) (lf 13556596804))) (node (node (lf 5704491029) (lf 141300197695665) (lf 1941733) (lf 125357211287616)) (node (lf 4362346527) (lf 14698537163) (lf 136905775325369) (lf 16443031590)) (node (lf 95119232770189) (lf 5973270551) (lf 3473717) (lf 118757591285786)) (node (lf 12013854871) (lf 13134550210374361710628) (lf 94568469331996) (lf 127558247841886))))) (node (node (node (node (node (lf 1204357) (lf 6493974571253223391252) (lf 1204357) (lf 1204357)) (lf 1107989974287270038) (lf 9003074085041039229092) (lf 112160655638556)) (node (lf 117108525670533) (lf 9445602264933595545760) (lf 15906480301) (lf 136352327729216)) (node (lf 106113677893777) (lf 42336231399437) (lf 9445854497302812360920) (lf 16443293766)) (node (lf 130303739076749) (lf 8120901717) (lf 3440955) (lf 12349341728))) (node (node (node (lf 9887797121270329483268) (lf 828759099197227040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 855787295844155546) (lf 135805324288167) (lf 136349911810076)) (node (lf 10404369013426501148690) (lf 55531042054213) (lf 974931) (lf 1671244)) (node (lf 8338730055520019054755) (lf 14027448523) (lf 140753864851644) (lf 134702523777060)) (node (lf 12819243183) (lf 104576584825608357357895706) (lf 3490133) (lf 118758262374436))) (node (node (node (lf 1433759) (lf 909828291610361904) (lf 1433759) (lf 1433759)) (lf 106115691405487) (lf 8121032805) (lf 136350985551916)) (node (lf 86322065875085) (lf 1646665) (lf 1859763) (lf 9371972926716181774420)) (node (lf 15503515811) (lf 941365585509941392) (lf 141304291852480) (lf 9395798028)) (node (lf 97318457409680) (lf 6241755165) (lf 3482023) (lf 1507396))) (node (node (lf 10134659219) (lf 35738356162593) (lf 16040681643) (lf 1523770)) (node (lf 10805829787) (lf 118761216090310) (lf 17114783975) (lf 139654620758136)) (node (lf 12550791339) (lf 48933972254741) (lf 3277083) (lf 91269531746326)) (node (lf 12819308723) (lf 15369789603) (lf 3506557) (lf 114362497499206)))) (node (node (node (node (lf 1597587) (lf 7969786154746709934100) (lf 1597587) (lf 1597587)) (lf 16711688377) (lf 1892455) (lf 116558702215196)) (node (lf 116558702747780) (lf 1597507) (lf 1648378493358686254) (lf 116561655005256)) (node (lf 105563922071696) (lf 130306155323533) (lf 9445854496202495295672) (lf 16443572328)) (node (lf 8707709976289488486540) (lf 66526426865737) (lf 3408193) (lf 114359947362336))) (node (node (node (lf 95118293049477) (lf 8560262115688654241824) (lf 95118293049477) (lf 95118293049477)) (lf 12685107373) (lf 135805726941351) (lf 7822284272944942678060)) (node (lf 120407060603027) (lf 1630279) (lf 811091) (lf 126457528238156)) (node (lf 6778363941) (lf 13893198023) (lf 14093884496544902398014) (lf 1103509463061299236)) (node (lf 16040452267) (lf 122610245066907) (lf 3391835) (lf 12349390886))) (node (node (node (lf 3288473613) (lf 1044943977549987910) (lf 3288473613) (lf 3288473613)) (lf 12953575583) (lf 128108608659657) (lf 126455380754476)) (node (lf 720662262378037388) (lf 48933703852103) (lf 2007269) (lf 125358956118106)) (node (lf 7046750245) (lf 114912656949392) (lf 3514795) (lf 82473304375316)) (node (lf 483379) (lf 140202699612319) (lf 3252619) (lf 14497022040))) (node (node (lf 10403111059) (lf 106115691421881) (lf 130857723052202) (lf 126456320278586)) (node (lf 10671579287) (lf 1663051) (lf 1693419988264484952) (lf 136354877866086)) (node (lf 26941055131685) (lf 119311307530389) (lf 3195179) (lf 114359276273686)) (node (lf 12819308695) (lf 1859779) (lf 3441023) (lf 127556905664586)))) (node (node (node (node (lf 2483134469) (lf 8560262109091584475156) (lf 2483134469) (lf 2483134469)) (lf 11585104751532957909034) (lf 61029808136231) (lf 119857237147676)) (node (lf 2214780949) (lf 13624729795) (lf 16040911023) (lf 125357748158536)) (node (lf 11476967587) (lf 129756131049612) (lf 893021) (lf 134702523645972)) (node (lf 3288719399) (lf 14564360392) (lf 3227973) (lf 91270471270436))) (node (node (node (lf 774704907479523460) (lf 891813892295540772) (lf 774704907479523460) (lf 774704907479523460)) (lf 12684992669) (lf 9076870068535266394278) (lf 7822338316140471222316)) (node (lf 837756402579759250) (lf 127007083520195) (lf 2023669) (lf 119860995244116)) (node (lf 125905692565637) (lf 16040714439) (lf 140203773386943) (lf 1103509466953613406)) (node (lf 1450033) (lf 122060489244826) (lf 3391845) (lf 118758396592166))) (node (node (node (lf 5436219409) (lf 1044953873154637912) (lf 5436219409) (lf 5436219409)) (lf 12819325103) (lf 128108541542600) (lf 105565599039546)) (node (lf 846764701413179532) (lf 57729796874309) (lf 8121147495) (lf 9372063002007264231514)) (node (lf 162734700625956) (lf 745555) (lf 3326221) (lf 96766955749396)) (node (lf 1466531) (lf 1144036915530023070) (lf 3473785) (lf 118760007204926))) (node (node (lf 14161240211) (lf 106115557171377) (lf 7315693645) (lf 116561118134336)) (node (lf 14966579351) (lf 120410282221763) (lf 141303956300009) (lf 16442900502)) (node (lf 11068532859376786292772) (lf 134154915848340) (lf 3375413) (lf 12349292570)) (node (lf 16577405079) (lf 57731139018789) (lf 7822194192156302082076) (lf 122060286967896)))) (node (node (node (node (lf 11074183301) (lf 828759098526138390) (lf 11074183301) (lf 11074183301)) (lf 105015911211163) (lf 128108608643239) (lf 1277980)) (node (lf 153933775552532) (lf 15235375299) (lf 140203773452463) (lf 119860458373196)) (node (lf 12013854883) (lf 7449747535) (lf 2105533) (lf 1103500665894404116)) (node (lf 7449468967) (lf 52233044189211) (lf 3244363) (lf 11006410788))) (node (node (node (lf 1216014783430770704) (lf 8560199067492894195748) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 69823350956079) (lf 66527500755045) (lf 8043735273822407524396)) (node (lf 981886983952621714) (lf 1035941177416278210) (lf 2023651) (lf 1736788)) (node (lf 125355869642884) (lf 1513254010252525584) (lf 1148553160883421374) (lf 91268860657676)) (node (lf 106114751783085) (lf 6241869901) (lf 3539301) (lf 108863462883376))) (node (node (lf 11879587985) (lf 17114325167) (lf 16040960171) (lf 119859250413626)) (node (lf 2080595991) (lf 128107132035271) (lf 974951) (lf 139653278580836)) (node (lf 11745468587) (lf 14698569923) (lf 3293455) (lf 127553281785876)) (node (lf 20669939748) (lf 6913040483) (lf 3391869) (lf 13959299140))) (node (node (lf 696341) (lf 141300197695649) (lf 1941709) (lf 126456722931776)) (node (lf 4362346525) (lf 981897982156300482) (lf 141303956185305) (lf 16443064362)) (node (lf 97318390243469) (lf 6375923735) (lf 3506485) (lf 127553684439066)) (node (lf 12819161239) (lf 13134568224772871192612) (lf 102265050841116) (lf 8560027917512914272268))))) (node (node (node (node (node (lf 1335429) (lf 828750302298767380) (lf 1335429) (lf 1335429)) (lf 1107986675349635222) (lf 1099005867797004452) (lf 112160655638556)) (node (lf 85771907383428) (lf 9445602264933595480224) (lf 1957999) (lf 139650862661696)) (node (lf 88521290514576) (lf 44535388872717) (lf 9445854497302812360888) (lf 16443375696)) (node (lf 6936768500368374268044) (lf 729173) (lf 3277119) (lf 104464342564896))) (node (node (node (lf 95118293082253) (lf 909828290536620064) (lf 95118293082253) (lf 95118293082253)) (lf 846779546229620890) (lf 128108608413863) (lf 102266124582956)) (node (lf 102815008792731) (lf 55531042086981) (lf 974899) (lf 136353133035596)) (node (lf 1351717) (lf 14027448519) (lf 69826438225983) (lf 1103486373316771876)) (node (lf 16040468655) (lf 104576584816600607743361050) (lf 3539285) (lf 122056797306916))) (node (node (node (lf 1695903) (lf 999900284157935664) (lf 1695903) (lf 1695903)) (lf 106115691405471) (lf 7047258185) (lf 125355869110316)) (node (lf 103914386186381) (lf 44535120453701) (lf 1728691) (lf 126458065109076)) (node (lf 15503581351) (lf 941365585509941392) (lf 3195139) (lf 111060070252556)) (node (lf 105564995960976) (lf 1826911) (lf 3359091) (lf 13289062470))) (node (node (lf 10403094675) (lf 175926223028272) (lf 15235375275) (lf 136351925076026)) (node (lf 10805829783) (lf 127557309112518) (lf 2089207) (lf 126459138850916)) (node (lf 12550758563) (lf 12544200349672429731908) (lf 3227943) (lf 96767089967126)) (node (lf 12416606375) (lf 1892579) (lf 3539325) (lf 118760544075846)))) (node (node (node (node (lf 1597603) (lf 7969849205141493235732) (lf 1597603) (lf 1597603)) (lf 16644571321) (lf 61029942616135) (lf 9150539909450900865052)) (node (lf 1237015) (lf 4765294659) (lf 13503584176538181550126) (lf 125357748158536)) (node (lf 1335331) (lf 129756332400842) (lf 1040507) (lf 16443621486)) (node (lf 8707709974640019669132) (lf 8120901717) (lf 3440961) (lf 118757993938976))) (node (node (node (lf 112710479093893) (lf 828759099465662500) (lf 112710479093893) (lf 112710479093893)) (lf 12685107357) (lf 131407143297191) (lf 105564659515436)) (node (lf 120409073885339) (lf 6912811079) (lf 811059) (lf 136353133035596)) (node (lf 827429) (lf 14966972619) (lf 141304358887647) (lf 1103512761596231716)) (node (lf 12819226791) (lf 122610245001371) (lf 3440987) (lf 108862791794726))) (node (node (node (lf 5435957261) (lf 999910180299456586) (lf 5435957261) (lf 5435957261)) (lf 17114341567) (lf 136904835915977) (lf 136350985551916)) (node (lf 846764701413228692) (lf 57729796874311) (lf 2007253) (lf 126458467762266)) (node (lf 7046832167) (lf 1728595) (lf 3178765) (lf 87970862596116)) (node (lf 417827) (lf 139652943790286) (lf 3408249) (lf 14899675230))) (node (node (lf 12013723795) (lf 106115691389105) (lf 129757540335786) (lf 136351925076026)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 206716307161192) (lf 139653412798566)) (node (lf 26941055131661) (lf 134154915848402) (lf 3260715) (lf 118757322850326)) (node (lf 16577454265) (lf 1859747) (lf 3539327) (lf 118761215164496)))) (node (node (node (node (lf 4630618117) (lf 5903651740395191353366) (lf 4630618117) (lf 4630618117)) (lf 11585104751532957909018) (lf 108203214782563847118798918) (lf 9150566931048665137180)) (node (lf 5972877333) (lf 14161600707) (lf 17114718415) (lf 136352864600136)) (node (lf 12013838499) (lf 129756332400780) (lf 208915397443676) (lf 1103486372243030036)) (node (lf 4228259887) (lf 16644776148) (lf 3227975) (lf 93469494558756))) (node (node (node (lf 918820095555379332) (lf 999900283352629284) (lf 918820095555379332) (lf 918820095555379332)) (lf 864795044787617948) (lf 9076843046387410583718) (lf 8043699245025388494892)) (node (lf 981871590655615122) (lf 127007486189767) (lf 2007267) (lf 9150566961834990714964)) (node (lf 94569074278532) (lf 16040845519) (lf 1153061708850118878) (lf 81373255860236)) (node (lf 4362477613) (lf 122060489179290) (lf 3424613) (lf 127554489745446))) (node (node (node (lf 10805715085) (lf 1044957171689521246) (lf 10805715085) (lf 10805715085)) (lf 12819325087) (lf 136355080093896) (lf 112162668904506)) (node (lf 2214846491) (lf 57730333745221) (lf 991351) (lf 126459138850916)) (node (lf 1400875) (lf 14698586323) (lf 3162383) (lf 12349243412)) (node (lf 1466515) (lf 139652943691934) (lf 3539321) (lf 122058542137406))) (node (node (lf 1220629) (lf 106115557105825) (lf 7315693613) (lf 116561118134336)) (node (lf 14966841503) (lf 13758980291) (lf 141303956299961) (lf 16442982432)) (node (lf 11068532857727317475340) (lf 5973368903) (lf 3391797) (lf 10335322138)) (node (lf 12819259559) (lf 13134568226422340206660) (lf 94568469331996) (lf 127557845188696)))) (node (node (node (node (lf 90169886736517) (lf 1071957876451164182) (lf 90169886736517) (lf 90169886736517)) (lf 102816351084699) (lf 131407277777095) (lf 136349911810076)) (node (lf 153937533730836) (lf 1017928978064261315) (lf 1144045712428351662) (lf 119860458373196)) (node (lf 15235080355) (lf 5302214727) (lf 2007277) (lf 1103503964429336596)) (node (lf 7449600047) (lf 52232909840411) (lf 3211601) (lf 108862657576996))) (node (node (node (lf 1302673) (lf 8560226089090658467876) (lf 1302673) (lf 1302673)) (lf 69823350956063) (lf 7047274597) (lf 116559775957036)) (node (lf 1286173) (lf 126457260597442) (lf 2023635) (lf 136353669906516)) (node (lf 1368103) (lf 114912858317001) (lf 17249067257) (lf 93467883945996)) (node (lf 106114751766673) (lf 6241869853) (lf 3457383) (lf 114361021104176))) (node (node (lf 14027071633) (lf 17114325151) (lf 15906463915) (lf 9150566947541339553850)) (node (lf 4228112411) (lf 128107668906183) (lf 17114800375) (lf 1884262)) (node (lf 102815948431523) (lf 14698569875) (lf 3326223) (lf 84672461881366)) (node (lf 20669939732) (lf 15504023779) (lf 3416479) (lf 14496235588))) (node (node (lf 1946329093) (lf 141300197630113) (lf 1941677) (lf 1572928)) (node (lf 35736342732817) (lf 1679437) (lf 141303956185273) (lf 16443113520)) (node (lf 130304007577765) (lf 12618104422856315781190) (lf 3522869) (lf 90170691190816)) (node (lf 16577454231) (lf 13134568226422339960868) (lf 102265050841116) (lf 5903633724897170210836))))) (node (node (node (node (node (lf 1597573) (lf 7010483405318030360596) (lf 1597573) (lf 1597573)) (lf 1107989974287171734) (lf 1099008066820260004) (lf 116558702215196)) (node (lf 116558702747794) (lf 9445602264933327044768) (lf 69826438291535) (lf 112163608428616)) (node (lf 105563922088092) (lf 130306155323595) (lf 9445854497302812229816) (lf 16443441240)) (node (lf 8707709976289488486564) (lf 729161) (lf 3350935) (lf 10737975328))) (node (node (node (lf 112710479126669) (lf 999900283084193824) (lf 112710479126669) (lf 112710479126669)) (lf 855786745484361882) (lf 131407143526567) (lf 7379562415175108132908)) (node (lf 120407194837147) (lf 97926090784102505085681668) (lf 1007699) (lf 125358016593996)) (node (lf 303139) (lf 14966989007) (lf 14093884496544902529118) (lf 1103500666968145956)) (node (lf 11745452199) (lf 104576584825607806998102042) (lf 3359063) (lf 127554355527716))) (node (node (node (lf 1695919) (lf 999903583229689918) (lf 1695919) (lf 1695919)) (lf 140200686117051) (lf 8121032777) (lf 9150611975841031946284)) (node (lf 88521223348365) (lf 48933166964805) (lf 1108019663920054450) (lf 136353669906516)) (node (lf 126455515504802) (lf 114912791199888) (lf 3350935) (lf 114358605185036)) (node (lf 105564995944592) (lf 8523604059) (lf 3424627) (lf 13557497930))) (node (node (lf 12013707411) (lf 175926223028256) (lf 130857723248842) (lf 125356808634426)) (node (lf 12819112095) (lf 127557845983430) (lf 2023655) (lf 136354743648356)) (node (lf 837765199746654370) (lf 12544200349672429731860) (lf 3408169) (lf 12349259798)) (node (lf 12416606359) (lf 15504007363) (lf 3359103) (lf 127556637229126)))) (node (node (node (node (lf 106663500726404) (lf 7969885233938512265236) (lf 106663500726404) (lf 106663500726404)) (lf 1531963) (lf 61029808365639) (lf 9371900838335818137628)) (node (lf 10671546515) (lf 5033730115) (lf 17114718439) (lf 1638472)) (node (lf 2886000675) (lf 114362968260748) (lf 1007707) (lf 1103466581033435156)) (node (lf 8707709976289488437388) (lf 8120901705) (lf 3522881) (lf 127554087092256))) (node (node (node (lf 112711552835717) (lf 7969786163542802956324) (lf 112711552835717) (lf 112711552835717)) (lf 12953559213) (lf 135805189808295) (lf 8412580083304722071596)) (node (lf 120409073901723) (lf 12027736546106405347394) (lf 679987) (lf 139651667968076)) (node (lf 6778363941) (lf 16040714443) (lf 141304358887615) (lf 134704671424600)) (node (lf 16040452263) (lf 120410684874907) (lf 3318163) (lf 111061815083046))) (node (node (node (lf 3288604689) (lf 1071967774337515594) (lf 3288604689) (lf 3288604689)) (lf 140200686117039) (lf 136904835899593) (lf 139649520484396)) (node (lf 846764701413228684) (lf 57730333745223) (lf 2023543) (lf 1785946)) (node (lf 7046832165) (lf 696403) (lf 3195149) (lf 90169885884436)) (node (lf 417811) (lf 122610177917086) (lf 3424633) (lf 15570763880))) (node (node (lf 14161207443) (lf 141300197744825) (lf 130857051963562) (lf 139650460008506)) (node (lf 14966579355) (lf 120410416455883) (lf 206716307161176) (lf 16442818572)) (node (lf 24741897609229) (lf 1098997070630109332) (lf 3457325) (lf 127553416003606)) (node (lf 12416508055) (lf 1876069) (lf 7379472334386467536924) (lf 122059750096976)))) (node (node (node (node (lf 10000375941) (lf 7010456384819777716246) (lf 10000375941) (lf 10000375941)) (lf 11585104749883086422042) (lf 131407277777123) (lf 125354795368476)) (node (lf 5972959255) (lf 15235342531) (lf 17114718383) (lf 116561923440716)) (node (lf 15235063971) (lf 5436465227) (lf 2105589) (lf 1103492969312894996)) (node (lf 7449485359) (lf 16644776136) (lf 3293511) (lf 96768029491236))) (node (node (node (lf 918828891648401540) (lf 1044936279626416164) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564735) (lf 9076870067985174806694) (lf 112161729380396)) (node (lf 981886983952629915) (lf 127007486173379) (lf 2007251) (lf 125358553464916)) (node (lf 125355869642914) (lf 8781650092566125297862) (lf 1153061708850118846) (lf 87970325725196)) (node (lf 4362477585) (lf 120410617757850) (lf 3457381) (lf 96768432144426))) (node (node (node (lf 11879456909) (lf 1071978769453793374) (lf 11879456909) (lf 11879456909)) (lf 17114325179) (lf 136355080077512) (lf 116560715481146)) (node (lf 2214846487) (lf 57730333810761) (lf 8523800679) (lf 1867876)) (node (lf 1342097980676988962) (lf 14295916739) (lf 3211535) (lf 114359142055956)) (node (lf 12550824099) (lf 1144036915530023070) (lf 3187075) (lf 13288128580))) (node (node (lf 237589) (lf 106115288670369) (lf 7315497005) (lf 119859653066816)) (node (lf 1318945) (lf 14698520779) (lf 136905775456441) (lf 16443015204)) (node (lf 97318390292621) (lf 6376071239) (lf 3424565) (lf 114359544709146)) (node (lf 12819259543) (lf 13134568226422340206628) (lf 8412490002516081475612) (lf 130856380121176)))) (node (node (node (node (lf 1155085) (lf 8560262110191096102934) (lf 1155085) (lf 1155085)) (lf 855787295844221098) (lf 131407277777063) (lf 125354795368476)) (node (lf 1269787) (lf 46734412161093) (lf 1007735) (lf 125358016593996)) (node (lf 12013887651) (lf 6375989319) (lf 2007229) (lf 1103512760522489876)) (node (lf 11879702699) (lf 104576584825608357357961290) (lf 3342673) (lf 111061680865316))) (node (node (node (lf 1433745) (lf 8191327236412815376420) (lf 1433745) (lf 1433745)) (lf 11732417495893935505438) (lf 8121032807) (lf 125355869110316)) (node (lf 18143888236565) (lf 126457663258823) (lf 2023603) (lf 125358553464916)) (node (lf 1324114368627269666) (lf 114912724066449) (lf 17249067201) (lf 96766418878476)) (node (lf 864788446912544912) (lf 6241820749) (lf 3285391) (lf 118759067680816))) (node (node (lf 14027202705) (lf 9371810785588751483038) (lf 16040878283) (lf 125356808634426)) (node (lf 4228112407) (lf 128107668971721) (lf 16712130791) (lf 2031736)) (node (lf 11611234467) (lf 981901281160872082) (lf 3408153) (lf 87970996813846)) (node (lf 169328146415636) (lf 1876195) (lf 3441021) (lf 14898937924))) (node (node (lf 5704491029) (lf 7121298999747529801888) (lf 15906676941) (lf 125357211287616)) (node (lf 4362346513) (lf 44535388921925) (lf 141303956054201) (lf 2007224)) (node (lf 130304007577741) (lf 1777753) (lf 3359035) (lf 91270202834976)) (node (lf 855785096216887446) (lf 128108474425509) (lf 8412580074508629049372) (lf 5903651739295679725588))))))
set_option maxRecDepth 524288 in
private def p17358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c39b497580b625ce074804892e30ccc15f496f833e070a4b6c11302cd25ae237847b05f525a600d808892cf0f444b2c47b08d1258e03880ba92c30f9c4afc4e7098d251e195894692bb086c44f495b846e055410f495982fe071e02b80368383071c01f81c08b1b228c2c649578482074410f49558062034a4a9c3db07ed25462a085228117019405940878116000c043494f927e0db24a6c35506d9252e19a849c929301641a3494785260aea4a2c5a30bc1250e1aa8370928300c405680d0927f130420045838b06228c462493d82c2223a49dc3df08cd24e617b83b0926f132c2b7493581060dc2499c3e307c2003a498c355076124be1158522925b08dc133492b82c211a2494c515093e13ba493c161043d085e0e582169197232c277492580aa0122491c0030269248600d8138891b03a402e848c923f132c09c423f87ca119a0cac19504c608fa48ec0eb00d602ca48dc483062524661d5885e922f068c0e14915809a0054182802291ef11e447b40b7816602dc03983b09227039c084456d87da15b2488c399079d243e19383d4921b0a5c14a84c69217068c136890684eb09f413a852292130c9415d490780be0712482c5c112070024042427384e6148a480c47b08d923fe1ef840091fb097c116889183a20892122c245009121f607a887c83fb0cd444841f783fa07dc26348fb86620b0243ec1b110f923e619882be91ef0f7c236489581e2081a449c3310571224629985e490ff072c1094877864a0ae20c1c41d058106060c181810a4509be137820c8bd309bc29145e5836212722f1c0f5079d0abe14682ae8bbb0c94160418988fa061a0c2c1890a420612297c1b10a5e097a2edc47b0a4507b62e18895010a0ffc03481ed098d175e23e818a8ba314f443b420780c602420ffc1ff097e081a2e3c4c910fd171621c88928b87006c448456b8a2215aa2e0c01b02690e9e28783a68747143c1d1439f8a1e0e7a293c50d0a4d084e2888212874b143c1d243a18a1e0e8210bc511042d085628882148a53143429445b18ba2171a2ccc5dd0bb515562eb85548b23175c2cc458f8b22163a2bec5910af9168e2d885a28b7b170c2de45b78b8616da2cfc5e90b89161e2c3859e8b5f16bc2e045158bca14522f0c5e30a29176e2ed85148bbf178428a45c98bbe1452258c5c9096117162e284b09167137c459489989922262085c4c90215225600d88948807132c20145038992140a200c4cb080110262658408880b132c20244078996101a1b9c4cd06e50dbe266836e86e313341b8450589921412284c4c90a11141e264850691030a4c440456f88fe148a2b6c3eb001d0d162e1856e82b3120c18640a381460d140ac456381d20f521a2c56d0ac50a1e02e834484ff0a1c28d827e91eb0634479c057038923c6072804887af00f402083d68ab7017c246c327009100ee01d855b0b5e1704292848c91df016c08248ed80ae23ae0d080488b7f010402381c28b0b01040e24559807a010c0e1423f807615642df8585047d15562aa803a91d303cc10445458036021209dc1a304010006000803b02761512473c09101e20802472c0470691172e07980908b27172c2c948e382722386089818a91bf039404848dd803205e446dc113026922fe00d88be91ab010c46a48d9836a09a246bc23904c916062ee85808adb16fc2b648d5807a0712467c057119d234e02d81c491a3167c2c385528a8f151c2cf48cf82f6070a466c4ed119714542e685dd0bb523262bc85698b8615a2463c4d109d916ae2ee85aa8b9f17442e745a18bba1682462c1cb03b9230e0e581da8aaf01542ab48c18652012245fc111026915ae0e588be82af055c01d813b0ad515962e58564917f076c2bf82148bb30174084455d83b622b4276454f8bb2153a2a3c03b0a8e15722cac5cb0b2922f619180488aaf031c45d413b8bb2155a09bc137000a04ea45dc017006522e60d688b78222051a45ac007001a04d2452c04504bd0db6266836c8aff22942bf411b8236047426348a184622282459c4c90722113428148b1899a148a457c027062922b62e685758bba15d22a4c5cf0a92163413248ab808e0f52454c4e1099215041058506914f220c007452b8a1a14aa2bbc57704ce15242c645e78bce22962f48572910b145444285768b8f171c258456189ba14da2a5c54b0ac116a62f485a88b4f17a42d348a38ba215da450c103004e033a44fc1a902cd227623d834b85ee0c321a0c34100820d2a44dc4cb06d9226629e850486cb0e041a78364822b04540898224912f0cc443c489580ce02121e8c29307a1224e44987ed059a1f92449c8870fe20b3c3f14891810a002409c488f84560892446c03d00820f3a445c53f045e148a444c041008a0412443c2d705961f9a210c4190842131a2dac5150b6a22162e885de9107045408b84c691030cac15c487f8a06137c160487d866a012243dc06906bd21e607483ce8217137c2844107821600f4083450b8992142a43bc4c909ba141a43ac327069121ce0d2849c87a30cac17d43cd87a201141e648718a2a09942ed85dd0b1521be24184b710db08cc291486b8462148a434c11902cd219e27683f70b9a16ce2ee85b290cb05cc28a856f0b861782431c4c5097a03ac076820290c317a42f3485f80e602d242ec3830d75216e1ab8359001d) (ReplayFast.packedGroup 6 0x4bc0da8172955b16340ee4aab8a7a158419a89e495530cb41e74a25867a2892553c90d0581260603d8980954b03340678aa3802e0222550c44f0e8d2a7e0228342953b01740848045068d0e862d483a0952b001454a4a9b83d2087a54cc3dd151711fc200495f95160eda358c04107a90d9614f83648d370efc35144ef8a3210221c6c38d09dd1a5e34d8696806f03340688055006d1a5e34b83bb0d6124a626583dd12bd232e494857d03b612a425288ca952f0ee43684265836a099233bc3b90ced0bbe1ea832705de0c3254ac00901112a4e0ec821e915f01744574a91812207fa547c39706d92a361cb837295170cb41ea493f86da146449f4a8983b2088243cc33510f107660eb81d9001d2a1e06680d100aa0422494c5d512512a1602c83489507087c23084c68bdb040c14245298bda14a24cdc24103a2266a540c12903b529fe21a843314fb0ccc15c4a7b88fe0a4253cc883026929de04f83a494eb074412b822094e7074412b821e84d316642c58268948311fc20342278a7a29020fdc1fb044d219e43385cd095a2702538c4a5137129be44384f094db26244a94a6b86a60e7a534c6d107761a92533c4e707d2131a30ec6d1077a1872530c4c1097a2982532c02d0629298e34f83bb0d9529860a1843694bf011405a4a5d8986087a52dc1df00ea0dc252cc1d104a6087a52bc69f0786185a52ac35514a7006c1b84a5189920744527c4e1098d181e35883bd0c0d29360e882268c2311d42cc45af878218422cbc5af0b2d292e2be8a4a8c230ee43084a4b894a076a34dc3b9077e1a6a277c07b09dd292625984b5086124b607b892c948f0744522c4e70409290e1d784c68bc317842d1834e9483137429a429b85320a6a51fc9d90a2928f625b8522947715f40ef4a398452074412082208c07180c30383c30d2d180e1df83c10c0528de00c80348b7316e42dd857d0b4628dc0ef44ef894613ba51bc4af06d128d60968952894f15ec2be85a30a2a129c1b44891816a2242519c255043d28c61918348945f216c1b6438f871e1a32516c22f12a128ae0328084945314f44f241a9835203b412f4217813e085a513c00b000e0222512c33f009121fe03a809f01a115fe2bf887e9447168c2dc471f89c610da2f5c71f0bd5179e2f3852880d703ac03580b49443049420344ef89de287e2e682a78aea16841534a1d80ba0d22502c50d140927362cc85c90b9a228c4e684ec8a8f11242a34945928a0da250dc5010f05286626f8430910f272c2e645c58b8a221a50bc0070271285625985229427038c1424a11837a063a4a8c4c912a1283e0218108941b085c2bf88c2941710dc219844d0571282609984068e3f173c463471d8c4601fc36347158e3a1c54292871e940f038c0244a058b321734463456b847215aa501c19f038916962d281e093cb137429c42a786ce12bc0ee428f851e0a9a4bcc32712f126a623e89e4928308b44a043d381de0f4a4d0c06b135124ee29f89a0923311e449d43ab81de0eaa3a3c53d0e8d21a607789188ac314f42b041a7834e21a2500c0ad076927fe1d984c5044927f619a89fb835601224fcc12f02e927de0e88200869f01ec1a74247848e14da4d0c24d134127d621e812b08ea27ce0a889530b66159a4f8c009000604e24f7c4c3086910161ef840492d725ac234413f821e04fa443c7f1110e1fd24f6c78f0ede024c3ad43ab80e60eaa4f5c3550765022e077808a93d30fa400743d3865a0eb41e949e788f60fac17a84668bef04a409685f693cb05840c349e3870a0e2435e43f588e60fd2139c273041915262a484f093c310044efc4c106e127763e287c3058a1f223e0c7c10fae1f8c16987e68f831f043f082c50fe1151e1ee840084e709e4139433b8a8e0cea4edc22d016927662be81e0915b13b445681dc859f0b3c16a87d693af1f143e582c70f850ff64c483fc93ab1fb416287dc93a70b2c16387da93a31f9c16387e08e8f137428143038fd20c0c3a349cf815a074411047c1859a1f024c2c3b91309273625281dc8f830b243ed47b58f821ed24e5c57503c127262688526938f0bdc23349c5890600c418a49c3897a131410449c18aea076a4dfc12d1185226626e8898936308b44d8498f89c2082c4c749bd8902148a4ddc1490f7d26e64c481da936f1f2c04b8766936b024c3b349b3821208c408245ed84ca163c2f647c182921f024aac23312a926c605680cc935f1dfc0a68780935b118c2328430935713042628122935303ac048459b86da0222153c31705fe0bb415385930b35269e21288b6934b01140208108934712441f284309343139429b43ab875602ea4cfc22d0a450a6e14d84c6827f066409f499d8036101a4cdc0910411255e11489568c1301dc03d86089333138c29a45dd85ce1774174499789c2114c281498387220db2251c4a3094a260a4bfc4e5049a25fa4cac0cf019a005c01b499385ee0c4a148c3dd0521264611984830062062a4c7c5410a0901e61e08079069d0a46225840080030a44000498d88f60c4a4c5c4850a5126262db8578910b221446149878b9a15d4461498586a20d9a1a7c34f070a0d9a4c1c367130307742d2c57d0b4925fe29f85388b6316c42f5497d834e04640a3497b834222da08fc11f0242131a4bcc3d512ef00f41a341bf80b609dc0df47378096)) (q (ReplayFast.packedGroup 6 0x2e4e00580070109182e03d80770c1525ce1968972972301dc3114aa981de2aa25c7c23101a52e360e88962971712f4262820297132b442344b8793aa1f925c2c4e1170726841014b8186622dea4dbc9b70f052dfe240840696fb11e447f4b7b81ea0f525bcc47d02c211b254bc2f7120100ce019805911391af654b86bc96ef00b41894b75845a22c2293c6d10a4d2dce26184bb04012dc64d08a4c96df021c4da4b6d84620a125b5c49d065e11b24b7c22d16d505de02b817712dd2dae0168a8896d30bc45b3c47b047d2d9608d8146855f0c6416282ae96c70f7c2034ad780ba0ca456b48c180be2302298c35906e110be29884c6885710a421784c6884f109c2154b5183a629845334b13834a01240e2833512fd07ce0ea806f03e523060d288c09607011401e834895db0a541b84ad785be0d22556c05b11e101b60368ad693df003415c45838b0608523dbc22b0f6d272603b807b0be526be1998b13085a0034160472f872a1cba468c4cb09922d441c1812d0db1223e19982c090db234419c47b7911e03b410f47b593921f3a3adc75b0f5227b4581814d01261d8a3d4c9af0f1d1e5657681368eb71d4c3ad814d0ea11cfe3da87950e7e1e5c3cac7b5029e052c3d4473f829a1e4a18ec35306f905c6241886c82df072c5564001863a00020b6c8c9118505ae0b8816d0e7205ac39f416d82da05bc3cb473d897e27ba111c229044505c639e879502e21eda59fc4e307ca2cfa5b0c39106e5277e4ef8a40967b144c55ac443167919661198ab48bf719641de85fa941312045044b5f87c604c45204b5789962d5a2f2c32f0bc927062d989c1095a0fe25aec8eb08651886096862096b70cb419a846696b304b431fc1290c7d2d5e0bd813696ab12b40ed4b538996132422b4b518996133409686b6969f132410686fe956b2c3c55a45b188ea16c21c5c38b0d6d2d36273820895070f942344987825a261a10ec21d10d22a0a5a5c48f08d12d26266886c968f13345a2c201040a03c456c809081170edc04583b08b6304bc2d84b43898e07d421b4b4182ba223a59fc48f08612cf609685b09677123c49d44038902100a4bac33512e92ce6247822694030bdc5004b37866a0cb411f4aef81de2bba3dac7b50f4d09be27f826e966b0034002822d15252cce08889209487290c112440988fe1022583c1ab160d2b2e25e8aca96630c9415f4b2f965e10fc22186e4965f1b9c21e86ea965b111437347658eca025c3df47618f46025c3b041f1828e07c408d4b2b91062482594c231019d047e08f8166913f03b410d80b6902f0e6405a4779823e227a3aec75d0ef1036606c88168ebb025c3ae4b27918a1892581cb030ea52c961ee844908052c6e54380e5019921ce19582930581165e0d2858510e5122e2cb848a94e311e458d486785ee0eda2d8c5b1094229c22d8c86709d9151e28c85468a5716c42954b238afa230a590c42d05cd25261848948963f11ec4cf4b1d81c6017445e49678526259c1f282c08243059c090846696370f7c23445b5845a088210ac1cb04290fd62da83f49633130c25d82048b3f14440e5859e924f08ac4934b1793be101a58ac92b02c22972495c47d12552c4e2168ad08c0f00c448d45af8b5e181a588c483141126a611589a8932711ec4c94aff89022bfa0cac0d903292c3e0de81bb00912c361dd85c893030d3c0e58980961701dc4624b0989c6126c29b4365877e0d92583c05d118125d60d2897484a309441278048955b2ab45714a11804a2842582c469034e10da56fc7dd15be1fd22bbc1cb047215da581c0930ec910ae21584c6886b139c21a4b0186aa0d6405d4aff87c604c42014afd80d20342507c03f141d2bee07180ba95f3034c067806512d12a2600780a91511179e11c85e7118507ce0f984c6936b1e0c4da875495ef03bc0654ae182522b8257ac35706e12bce0738ad502112bc611c82648d4b1af41df86a495df03d4110419f833e06942344a9f807a2a7a576c4c30801248e004892295d71d643b68ae981261e32573c29905f5239e47382048da30f1c36845778aee076a572c1ad028d2b8e11c826695c309942c688c295bf0b243f24add89ce2b4c2634acf959e1e6256dc12911852b661028ad780de131a56ac03f007a097a166c2cd0f892b4e0e98ad2959f2b3c3dc4ad383aa003a1a1c32706851dbe3b7837b0fcd2b460d78146815702ac1db4acf82921eaa566c85b001e02041b74acb898a0802109c23904252b2607981fe958f13845614ac580ce01a42634ac383aa0802560c0e704bd27264e487b894e7230c11c857e930f261c46349ff804a033a337c4d509d917ae33783c70bd527260a687aa91fb08cc1ef847d02c211a412289c9015a27fc11181b10a6603d447e49c989960f7c23e816108d211b419789c905f60a6453949c9848a0f7c23e816108da11a411980311412264417a818d034a04c40e2805b001e02a406745eb8bd62722539c1610466074453989610bca087a122c16112ad090e1218244860f0c1c29143fd87fa076a55fc0ad076d18e6095863884b308b412c80a5044129c653883f693d30f9c4f44abd815a088255dc2eb073d2ae60568a38956f014c19c45918b2215321d0c3a10ae52ad62f680488d0f0a94151868695671b3c1dc86ba93cb14f44f28aab079d2ac601680d2955f) (ReplayFast.packedGroup 6 0x1aec1e0861a9843006c1b94c1f810a0d7257bc0f301e214e2577c0af15ee0ed42628aee95ef02bc1db432195ee0f3a01dc3210075273e4e781868d3b120c45846138d3a18141dd86128d3b0f0c1de869c859b0b343e4463b877e0eec31d49bd846626f260ec88f11f614d2606c97d18192e1e5c381e0983713945ed897e983301bc1014c178032006c0694c15825218f2609c07506b9304633884770c611a6e34d86ba981f2a2c2538bc38976130c26084cb1316018c048804301e22f0a604c00b000e22d42408c08981b051c0d081868bd300fc02383468887110c21c8b7c84d709ac2f44c0b87ba10e42004b8992fa2e22604c439126610025e1c3e3028e2dca1c1c3830ce528de07d861881db03b45e149cf946e062a496c92d139d301e5c58b6497bb2f743654121824211aa358c03d0d6130162738201040605140478048980713341aa84c69803133442d8adc97ff096c0244bfd802e063a12ac25304aa01225fdc3d501de0eda1b7c4c117720dba5fcc35706d92fde0c3876f031526c61928054925b24b44d84bf592fe0cd449d444388861b5a5f9c93515a50e861de83a08d0f139c0d181a50d0d1636461858d11ad0be617c83b094eb07441168a7504ae2fc64d08208886b050c21a449b893612640244bef8496012258ac22b16292fb61198be78062033a249c491092601224d1c49113460cac11f4abd97da08fa48bc4cd10d51df624789e705722cfa3b0c41f082e2d1a3a2c0a5161d1d0e3b0877c8607245c14142ff8e860c0c17f83050e89243648680d090f314e443c853684b308b40e8825704b22af44f24bcb85ee2f2a5e9c23317cd23d647a81869637268458d45a5898213145e9434f8b4a0d3a591cb230b752fb6440843697d7120c4454be9806225544e28607163a0342516c483145929de11980310c0e03441758a76960b0f945824b4b88f62d2a5e5c47b17952f9e2418031031929760b08a5d16f12f96232822497c7005c1b841fd83fa086c43341fd88f60bdc54b846b07ca07f244fc9391402130417b8a97113e0ed257ec56d098d2bee2478998940705740188a030532246a501c22d14ce003c10d8afc921b2bec069405b80b6280a475c05f11d501b603680908e8724343a14be182921be2596c47d08d12c3611789ff88fa148a3b1c77f0eca025c3b081490ec5273e11689ce93c30e6417d494589022d2249fc50f16190fd611980310906063a1edc47307b60fd244dc10313fd06ae0e8893c823f119c23681ab023d129e23f89e083bb129c0ee84a9095e251234ac44f072224fc2814693897a0e4444d40cd8a360332223c6950886111c3494695965a1a525c6c3a9065a2b9a4edcb8d13b602ea5efc3830d911a1632781b50d092d560da864c86bb216c1b8435b86ba0d6c0074a3b920e011c5ec4821889e2df240cc3df177a2e9221dc12d147610ea40acb79065e24aa3b7c0190271037e5aa866481bb139426340db8ede1fe206cc47d07da057c23440d581aa036c06b80df1041035606c80d501ba206206cc0d91029175e11581610bad2eee5dd86a286730b0c19c4bdd878e1b6a5edc5cb04112f6602f83488d230e2434848c99192054a5ebc16114e129b625f84c3086518de23a84730c6d26fe09689bf087a29b25eac25b16112f4e02a843692d713041aa835712d52f461ac8084979f0db42608a40979b067c4834bcb891e08fa20ac4ad08292f26269843f09d92f1e03b8600978b0cbc17d474b812e1d2a5e1c1b104bd2f060a3897d03420612307c07b00ee183a5dfc65508e6199a5dec493047d0e8605083a111892eee1e1861a9753130c4c54ba7898610da5c3c65700fe17f22b5c1250ad525ae247896a86fb0d4c1e3837c95d30f945d345ed846217b24c3c443130d2ade18d8ab692cf0cac4b34a118462284256cc4b517752aa602f8ba895130cc42b1494981ca1762063c323129100d6063803483db006c0f64a67845a2a22505c1d515b1065626f8a0a809f013c0ca49f988ea27e204ac09515d127ee0e98a6693ab119c236833313f5274e1d68aa8914f006c45340e1803628bc4b4403b81c200ea3ebc7d713a627523ebcb870fae0b443f14bbb8976130c5cb4bb9810602044f44bb78906267a5dac3ef08a12ece1c8894c90eb21d4193803d07a9048e0a1812297630244031806f06dd2ebe2418b48975b0f745204bab890624ba4dec4cb1379045e08b83ff12410bce179831297530ca41a44ba7891e08fc237847d034d00de11680ad006d2e96236846703561272344c385070e1a225d1c05b02112d8e0b2812296ab072c0ef498b840608140d68b648bbf11e45b144a1825a177c28a85b70afa2d541fb43d987b212844c584688d172a5c26088668d0f2dcc21942a18d0e1a2c150869897430b7c1a04b9f81ea14cc26dc33507a912c618a82fa88770f6c26d84b087fb072c1fe403387be2a5c23f8b63132600640bc8032817310ec269855c816702cc05c80ef076124363ed83010fb1004e00980150f35015648682b88073015401c4977808a25da5cec01b003203425cdc47d14592e6603280b4806b015400b8034972f243415e46d18da21b8a4e3c47b138d059e00681670356279a1fcc12d07f207825cac3ed152d1dfe3be878102921dfa526c47d02c208ac0c64989846603321fcc98907f1276e52689db043d))) (q (q (ReplayFast.packedGroup 6 0xac630499984ae27da4c3c24113ed24261b68bd106e523fe2498b68915b30bc233481985ea003a26dc52d045a206426084da8a5b11ec116852d147a2062296c0ad0a590ace21b82dd08650a4e1598292913f020c558488f90b62bf2446c3c909322662433c2df138920e64f3896502ca003a40cc2f7157d1d8623d896508ce058c44744db85ee271c5008aef09b51d160318aa48d57003450b461b8c36299a349c1370171186e0b28a928a9300bc4c941fd85ee2de447f84c103f90bbe17b847b06aa24c443380ef05dd0ef636783bd0c3513562ef874514ae110c26a861f00ee1aaa0ebc1d70d2513563a280b90bbe135433f81d10886177c31b89a9124e0e242a444d58bbe1d14221861f09aa13b42e685751616199a1b4c2a506d11d166298ab48e3711cc55a46af87ca2b721e8c39907a117ce0aa82128be317cc1df83c10be11aae4e6849f095222b234ac07b069d1a4e1f68b628c7f08cc5f4421d88f2087231ac1d51211048e1f481228c130f945a544d18d261a52147c1d51809067627387608077067401d4243849a306a111c4e514e907f60fe889e843b011c40c40b984462cec11185df088602e42748451043a11f4275839513c61fd210ec223043a24ec0d2897f0386223411185df088602e4118821d127606940e1805700be040c4bf84e907322ae45c780cf075a090c1b0807509d21144268837f072e13c416185cd051e15d40948b2689a30e243fa424388a20e5451382e91071087611180b9049a14fc2f6893b16da040424a40b9844624ec10e85df0486091455a8bbf091e04b40e580b90d5508762ef86350446177c10e85df0c6e295c333863f0a2108764bf893b09ca13a41148957147208742668389010e18241ca871a8447110c2688223156a11cc35744d18446177c37442238446090c4c386628487177c36b42238e8a134423e89a9149a2844015822304862054261856d015224f23a2c5df18ca281455a84730e89281652b8c551409319612284d094c72de440a82fa8e8b261c32a463b88a20b92111c16111fe088c58a832f0e89134626885df0c6b18dc55a44d18bbe1ba422188c70b9a15d4268850d0bbe191431a863715b6233432f8ab914c518d62ef8443118e1734286863714ae1662308c609139218442e641b183620a12319c35515b90ee631d8633077218d25f8c1291059152611b81b30a912e360e88bf104412b261ea8b7b159114ee2338b8d0a75318e0368202914b011c4524b8589822e141b84ba989822ea2630c003010624324edc23104da09dc59480d30102276a561c373010628ba091c1d30245287e56185cb03fd05060a08c3c89d714fc48b44a380fe128c50f84ea98bf1204265888a885f0bdc4e38a9702be003c1ad83b7127201c42174c3985ee271c5d2832906192a6e4be8a9a8dcb1b94312490989ca24225ffc7c105ca1a3a5aaca2506292c8620f8b208c870e243214b09891e29c257dc25d17fd242612e808f041120f661c868e907717a4483483988aa0b3e34782cf12120b5616a868e8ff70e54170428f907a1fec41c883b00260a3a55ec3e5157917be2f883650bdd1a0e5aa8682911f0bc4024471f90e6223c2354495892e125402441c78032071a2f1c4e3091e2bec29b871f0bc52ba634c84770c791b9623b8654849f14fc1278b088d571aac23986e48e3f123c1f282b5065a2ba438f452d85ee219c1da84c10a5a271a1edc2a507b5315e23986548c9b315c3264c4998921b5a3c2c1610f0931762368467092e25b262dc4e50406172c29c4c5988d211ac1f582fa98af11dc3564c558dae314e23986a2988331041104c2f866a2e92366cc2f06191a2e0aa868a8d731b341dc86b88beb03ec2fa4c518c6211d433f46d38a1a143c3694785844a28cc5cc47698f0a025c3b44c4f87ca25940d3843295bf2b7c3264c4988ea19025dec3e5177a25b42364a3194620c4a346c9a50ac5059e1f581671891185601f804109390e2e346838b0db10a4e14982b11749183630a86b5077a1832626c41f08d1312e0228ba498930bd44804c47865a11aa622c3eb08dd257e4af83b284fb09f459446378c6e191423b86a6988711c461e4adf88ea1b9a4e8c2f511ed1f862df8bd885af0e743f542d58fc2310c16a82d70fb50b3e56f82cf13a11d463a781490ea11f8662187e105a21fc25e1c3dd1785310e3ee87ed05a61fd2620c9a103fd30fe440897112311a461c38690987b2dac2344c3b8ada11a24ddc7b313761e8a082c03f0086041261cc2b90fad21263e487cf05a61f0a166c2cd109122c623f88b0986f23e44b882268c2b0f041dc8614986b1b841e386ce9867222450e4a1b8f1e1e3650d878c9863020c4a145f38be60f0c31946198c320ef43664b5f90e60c32255c4ab06d129de4ef8b5f02660d724c2c98500ea29da35bc6b707721b2a58bc521162d185e36583bd0c2d30be43982e2985b13c4615c5d30ad206d40948152985303ec30d405b87ea016c5e94c2793be29045c2c083010224ca557c61701f619e252ec2bd052a0db2343c1a10d0d226e117889a86fb13641be48ff845629721f0c3e11515087610d821c910b082c5c2452b8a1a14aa428c47f11fd14462888884909711d455748499092212c16288508b4b12f42d24c25805a00720c3c5190a36061a0e3c17b038d253e23f894e9847) (ReplayFast.packedGroup 6 0x74122820f09960f7c23c85230a7e0c4425e806b115a02e409a801b14aa2ae444289e3072a182c3ac406b841e11e41ef8407016a255c0b2801d041e08a423c84cb0a46074410f8163048a28e444288dd026a006c120831316fa28dc035845505be2c7404a40b592ae059400e80af041e0f7c11484790996148c29f81d1043e091451c80b91246090405a82fb18950906120822903a2013c13d8c40862308a40e8821f048222444c3420f815e110c114801d048a09044428451026e02e4107872b106e176c29f8865088612f425d88ad079a30d4420420f848a2d620bbc4430e15029609b80390e55013e60b8134803b255c0b18245147209041148885009e02bc00e851d099a145c265823f0f6e04dc24884930172029414285ed124902960bb805f80be0c4200ec24509ce0f940578443009e00744ab816503a228e41208229098e01cc1078137017211ec5b385db171a2684110841f04f6029405a803d062622ec4f640a596ce11ec03980a516ee124c007885b004e289c069420f89ce0904114891916fa107c5c640b18106216a057c8850dbd013e00e8b3b09ce255c0b1824514720904114888508ba013c05785230f6e13342658049026e23fc4d180b9087202c2057c01d03a20f942738517098e28e403980af016a0114573895705362cec1e9845d05d6027c1228885041e1b7c1a6844306ce30d418f8389062a0dac5818291026e2d6441f4367877a182c42e84f10b9a16842d58367074a1aca107c01d015e28e40e883e509ce145c263807312ae059414d800f048a013c59d82eb013e221400c88bb0bbe083c221831f877a0d7c61a837306fe13c42e685ab07461b3a107c3bd0da62e4456f8039147d02be51c81d107ca139c28b84c700e6255c0b2829b001e2cec0b18245009e118c22e801d0452221405287610092268c21c835f0cee09ec60b80b90bbe193453486d3015d02c6369864d0d2e02be25086e6809f255c59d845d003a0f94273816503a2091451c8241045200f4020804f0a2e131c14d8ae710be25bc30d810301a6227c43d404f92ae118c51c82410452221429184cd015e0f5c02740af808208a42f6810302ee017c0698a270961013e2658137099a00f45cc85af009e110c057872d0e521c9438885250c1d02be02784cb099a17dc057850d118e184438a40af825a154425186c2809f132c09b84cd0e3a013a00ec3e509ce07441228a39110a2ae4601801d05ee0ebc49484c7026e135438e8087009f1c4401cc12d0c8d00762738a39016202bc2ad899b03a2255c0b2835b157221a425b83e5180609141208229110a083c0438221003a146413c827b047e0e544f1842d0c162044404880d1016203c18f804e803b0f9403680870a46176c23c81370c7200e400e4639872a02522adca39015e139c0e883e518062ae44ab8163048a09041148885076224a4263851d0a2e04dc11f8b37010e249414281770ab60c4426a871d0e221c5c38c87350c8e0c0431c4925810e14745838925062213544e8c71d0de123363eb868e8f6f156450946478252191a2b7c231099614fc2b743a7890a149448c82eb074d145628a8a4b119915fe2bf88c483fb0f7c58884cb045607f40b0892b16f2274454981d90bca24f43db885f0d5d256e26f8c4c912308a4432c1d115362e323ddc95b10c919fe617867e8f5b277434745958456058444842fb916a248c52f82fa826704cc098800e8b271384106455197be1b8a213c7bb0fce05343d643ff835e07c40f28426851b0b1414642a987fe27c2146c5510b26165414682af0552102c5da4a378a320c52317c12d025218ba33dca370cf52016614867c8807112420147c797720dc23b9c7c70f9a0e743b947878f0e0b243c4452d8a5a0bdc3038bd08be711ec61c43d9895a17cc1ec421d91ee08744b6475f883a25c20a0c97d02822e223a5c0871009039e07380e914510256575874b012a02643af474b8e961d323e9c63d036a19d23b4c7690fa51d8e3b189ba82fb05f40e04585808e1612143c9a5050d31ae5d1804311a531a60a687be98cf0a6c17d4c65934a28720d1c1a30ac10fce3cc83f30f85318e1e68c61986a1f32612c083184907ee0e889a103f5317600e835c942312f45084c5b86d60b8a629c36b136931362248504985f06d4322415d82ba048a0ccc4e50a85043e087819902ad306e1c888a898332b945688560843f25f4572821e91df23bc14143e389020f8c098840694131304504885a980b13246024c079832131a602c53d02e12fa609285de97a311fc1ef85df05ee31725dfc3df18792e3e1aa84cd14aa29e25c1c3df138d0cae19589d496c704445c4422183a22e0c1104b4b87ca069c626486390c62c02477c8ef05012c9e2478b049173239c45c88b704062c660218090961713141b64a3194620d0257ec41b16312bbe27084c9180e07fa56ecb9315d92afe00481d318b52ac61038b1a910b07441208885147129d65c98af494cf1464290828894af2fd41e7897e949b0f2c4bf4a3d805a264a14ec47b05260bd414e4a1789c21324508c4c1098a2d121edc3bf07b5281617a86069403074449349cd91020c4a4ccc4e513311e16115878492bf074412b892692730d544af48ad88f624e417b88ac8cef13340e8824112ae28e405280a9152225f427383e518c519ce33b86729353)) (q (ReplayFast.packedGroup 6 0xc5401688188493110c2d8421384922fba026c04d0602084c01145d9961e13b21fac8e307e913b6470818e87db003423e83ed02be13b20ecc00f03b22d022e4cb0f14cd16f6529813884df3034137820889db11a45e2846c89a72124347441589a613b42e685d30aea16f420a81da8b8f1c4c29145b982221dba2d9c34111991696171883c8b37166c44943a38e920e8c39c459b866223ec22685c68b23021c4b481711245162601f88e48adf10f44f941df877e04b423982a503bd02664dd80990a750e061c0868e8ad727c44b4437b8eda1fcc1bd87e48abf2b7415c42cd859a1a3a2adc8c50cc5154602e80948a771d443a9452d883a224c11341a3834a068a073c0e70bb114a622788988a4b06d432044f38bea18b20cfc3df165a2efc30a819e87c30f8435544e3819224da26dc23313fd0fe61e0807f043f04b40f083f9043e15ea0fec95f03f912c611788b089571e1c3c74407928a12044b48406894b0eb41b844a389221df2250c4b70b49124e11989a886d30efc1b4444b8976112a21acc090d550d0e02e834287d30fa421a440387ba100a248c49116d111de54c8c0e88bb12f429d444b896a2ea21f5c1e515350a4e1f5829282cf00540b3429f853e1a3a21fc47916e910be5f488c28623095450043038b4216ac1814247891e138c123831087ef123c4f3434b88f60d2c02c899287b3059409143d7948208345e143cf8d7602ac34a424f87ae093c26684e30a7e14dc5b683d917d625342ac83ce849f04040818563049e01221ecc3d9091e158a1ecc4cd06de0f5c275853f16da0dcc0418a2f12b2003459480ef0c660f3a1ebc94d07990f4e3e0868e877b0074106899880df294412b81d1138601bc09743af88962df2039c44900e50eb625e84c506b222e21d1c14b0e750e0e26b852886b711dc2e44351825a04a4324431f8782128a188c24f062100ce29680328187005c03280c301090c461ee8479161225b4203430386a2261210bc2330062085c5e942ed826e0bb4322820d06050bb632082ed0b62110c1764303838219fc5f842ed83821a0c09b8039041a20b2162c4510bb9091e29f82468533148428c830314cd09063d98c690fe9087601f81a516b9084e2c882ec82e72fec1e6416786320c141628166806b155c0ac803482cf01344368020813b157c04e40c591f6107417440ab81560314559412b916a248c1af40c58dc2059c062843902e61a6c23d821d0482144c33e86d715e208e4095858b0b1216cc2c0886107b20fda0b9c69b05ee08741208b8311ee12140aa867d036a2bc411c858b0a521604252821282cf1a6c61184db0cc50316611869b09b6198c1c18241036a2df4188858d0dc102ae0628c230d3609040b48ab309b610e410e81c102ce2df417b8a3d026e02ac5ca81190e7d03161ad80c4825f13945ed8a28818b0314265869b18461b7c29e8b1f0cc60f7c34d821d0482144c0948adb0af20d145598a9702aa05cc0da867c818b090428980c505321af436c831f025e2c8c4a942998dae1324611869b0a7a2c7c14c8240818b1a6c1208c23074604bc1d686b90dd6132429e83af118615e41a285db1326007c062868b13f10ebe611869b0d72136c33043ad8d36308c1d6866309b6095c24785610d790eb6120812f118615e41a2869b043a2f2c304867302aa212a1d1c69b0d6e2f2c36a4383843a19f21adc69b043a0904611812906b619cc26d8651118615f42ea838309e10d6e09481b5185613b425288c91501087610e869a862309040b48b58843b08741888443075a308c55984db075e231c2e68575074508761ad8ab3075a09040b48c2309b60bdc10e435b975a0d6a1d6c35b18462acc29f824f111a14fc526824d127625fc02488a1004e17b41d688c1061d0ebe59e86da874709042898ab506cf2b6c32f435b86b60c4459e86d686b7308c55984db0cc6308c2b786e10622090436e843f118e17342ba8ada863f308c35284db0cc90c4661182310622254436f431188f61a6a14cc12f0a26254c2dd857d048b230c331424185320c4435e824518461a6c3208241167a1ada188cc230d36190401889928533190434d8a2d048b091434d421781a2055410b41ab815a06aa122c24505321b7a17dc4b5138d0a663208b3d184601c436b427b88861b7a055c35b0156003a122c6411566132461182330d3601c412280ad12822f9c27081d100b6089435589f1173a280c453424598461a6c60282448213039c084427581e6243a122cc23046619f433181b30dc1037609b81c1106101ce26f850280e308cc13a8071048a132c1ef8ac50482020411985db0b2627145be8c6509e6219c4f187ca80e30a64119803101a2038c1ef8b110996176c47e824100e2150c217890d12c601cc06e4071846600c406884cb07be09ec0398071149d0a66120860700621204005800707c20a644e288af1462042443380430b3618fa13dc2410266016a120c233048209d64aa8be700ca09162ef8a050265090624084cb04ea040c080899102b6181c45e89c483fb23f40fe419f833e273a10ac20d142106ce11c80310366162c2ba8581118a21fc10a41b395c6235c07b81b317ce0fd404f856a83bf077c2dc857b07f6087e2d184aa841f107c0d788b682c7001448140b592662a2a057c399079901ae0818048803b02bc114895702ca) (ReplayFast.packedGroup 6 0x5dc25984b90092010c02288d5011e09dc1388aad0405023e02486ff11aa09b404786f50de613242668097072a1c1a047c4c9099a1b1c03d84b30a3e12dc0f780eb01e6023c5c68aa5076619b404381c30c1a1c3c050862c8093132405c84cb014a00e409d8049038a2fd40dd8b2f054a1ccc14286d08377132426682b514920ca43fd40a5899202e4265851f0a2e133428e80a5027607140dd82770e461b1c4f8824c8377029409d84c9099a278c0de413b899206840dd820d027506f626484cb0a3e13340de88cf13e225a457c89d0837b132426683950e4d029605280b98992132c01f803d0082015c5a781bd04a202e401c86f68173147405c41c38992188a052c4cb096a12cc26485590b7e070c052821d165d0bce26486ac854b12d428e8b5a850b12dc17c40b996aa02e2128c4cb161e04da126c96900f6171a09dc4b3097204ea052c4cb09920292123c48300620bca0cfc22b033d0916289860f025a26e2012c025005628040e88255127a2054054856c841722044ea83e515b106ce11981b2838f110c02fc38900bd06c62e6857504890696092824482bb1aec055838c820713c42e685750886177c0928401093d03be31c897f01de263c20f893a81df082c12681ff158e172a013c02718be009c12384f11276173424b85df0aea049449188b707f6090a049c0ab0d960c0c35d40338a720cd429b40278362024c4bf8033020224ec08189fd17ea009c2748975093626442288347112e2ffa019c1b1034a024c49d897f049a2fd42728231004e14fc5b680330cb203bc5f680b913e225a40e3815c836313c42e68575003a03120d2c93b049a139404980270a7e13ac0d281b108b621e449d824d0a7e2db42ac8b1300ae276a0d8c4cd12fe09342728231004e14fc5d78a5710f202e40778181019d0696049824d09ca08c4013853f10f20a0a049cb3b09d211440d284f10b9a15d400e80c512fe009c52b80f309ca14fc1268879088613a4117869d010e0e544f1881f1026024c41541a589e2173400e80270d9e143c26a81250aea184c08285991186315a082c4d5024a15d44618666818b2d64122405f8c3e0c7c35f4033834a06c2013c4e90a7e017c1178443004e1a745f589e3072a00cc39840279276093402f822f004e25fc1e583c9077213a429f84d50d562c3c142810504a20e5441e80c50b4909462668b0c80bf0ee4349897f079624ec1a58494804f08c44bf83cb0792017c013853f08fa285424a82510a6d009e4bf802707721a4a02fc97f004e0ee402f847d0d25017e4bf853f02060ee4013805f16da14cc43584b508ce274c44d869280bf06f4349402784620f2c1e4853f054a0bdc23d8497173e01242f6802700bd100646186e48773132c29f83b908f221aa1fdc1c903b50ee61dc860b08860ee427489e30bbe049453743b98bbe0d5452a8c5f0996139453c4369815628fa1b2c4e504ba23a429c416d82da0542190c22d0c35057629c8879064104c612e8635025d04ae00d8a78806f139c27885cd0aea132c1ee851503a2131c1c4813102d205741dc85df024a078403a812b06ca08b40568b9d006d0d9627885cd0aea177c09281db0952173c221860306b6181418f869882bb0f740ae8a8b026205a41d7836882bb14541ee84e703a2177c0928c03026200741c4844309d211740ae8543087d05760ae8613093d05760b48c2d182104c628a84cb07ba139c0e884c706ca05740988a0882bb0ebc28a801d07ba13a423c815d08010d961b283b98aba0ebc54c83698a2a0074274815d841a05721b2c55d075e139c28a801d0712132c1ee81d1098e13c42ea858f0b9a16842ba84430bbe04941b281e100ea0da44658ae9063e22d4491835f125a17ba1b4c5f1125a0ee21b2c6290c560d94313415d89d20da41fd4131826205722aec4e707ba14540e8822b0996058440a8b7903fa290c63345158bd611fc1ee84f10b9a15d428a8a21118514562f5855d00e2189409485150cae13c42e68575095917ae27885cd0aea17ac2ef8125118619522f5c4f10b9a15d42ef8125118614541d785a10cae0d94347455d8a2a13c42e685750bbe04942ae45db89e217342ba855d91862e1a28ac55d0bbe04c427885cd0aea049450483dd0996139c28a84c68abb0ebc27885cd0aea177c09288c309ce11e45de8881164e2c142428b8f0cb613c42e68575024a230c22185ea8a2b13140e48a5a88bb123c23c83dd03a2095c22e892889e3110c33744ad80f6078224fc515093e12a42ae43fb89ce0f740e884cb16890da61b4868f07f6177c22b43fb884a04f421c812513ae0dfc27885d30ad205421b4c01d0d0607043dc42fb8eca1e02152c2fb0bb5077e152812d08e6077c25684af07f6288c1b44649926e114a323c95b0a322c92320c7e50a021f9a31cc20b049a1372319c41f143d16de0f085130af216dc307462d8cba260435a43d787ae277a26ec53d09ba14e455f8c19143d0a9e03d82a685970b2c34742c7858e1a3a30aca4108a118463eb82e30d1d00ce5e5803308a1092e021824b116e07fa307c43d1469085e03a8216891b1e4404b8770820b04142464407880e22d20cfc16103fa067a304c07b0d7503a606789eb01d224e22fbc41f15a10fb6260835906aa0d5c1f68a630926003a2fac3ef0b6313a4176430188fa0bb2016c47b061a)))) (q (q (q (ReplayFast.packedGroup 6 0xc4423b8a7501d20fa40ac8179005e0c2442d800f06ba022c1478afb01bd05e6273820d08ee246c4d681850b86250c1b8896b01bd0566343890681d3041c1068b2f100a20a206fc3cd186a09ec42a40a78102007c1b9894d1616029c3c28483003e25341b98081014e24241b684c1179a005c00d818502b628940c7851b131a0bac4ce81630d9e01d41a68b0b01be08344598bc106ca30d407485130bf6185c4df861881d30e7c2d688a30ab5037e1b9890906da13044ce894d097a141c0e285e318c5029e1b684c1090600c41198ac3179a13b2040c483045e0074040836d0d3a029c0188ac309da09e4431827c814f0044117801d01021a74241888b129a0f341b980df1212170c00b818f04f23182040c011003e037c241888b02b2020461a817881030044018822f0906222c19e8943048e30c40748081014e17640074179802200c4117848311160f34249869d03020fd20acc0110906222c0bc8c3502b105e6008848311160bba0acc011003e306c06f82df045e120c34e815911160f340bc818f030309e43e64179802205e41b5801f1836037c16f8a75005e1fe43578b2e82f3004400f8c1b01be0b6416f8483067a222c4a183710d9e09341a684c106b205e4368824f05d60c4c0178c1f07d22e920bcc3cd02f1056600884831116170c4a18371079a0d34260815902f3110c61a87f882b3093436784830da2093c175831302f2240206fc01f07c628241b682df16f9007e00f8483138a0c5401782510d9a06ec1c882e514ea06f422883e314ee307c06180630302317c1178a390962066406f8b7f097609ba06fc45114ee01d40ac82eb138a049444e86cf0496187406f83530439092e27885cd0aea156a0cccc5f08962904125893918c50606008801f04a2120c18a86cd072206ec172845114ee00bc4e283e3183e018c5048a75037a08341eb898b03320602128c011113a1b3c53d801f09060c54017815905d6271453a8909072209341f286af18020d3406c848f186a093e1cf85ad0b9e085627886de82eb0dc4530835c803f227400f4155826e00b65ac8742803f004423d830d003e05d410a83710982259401684a705ca04dc439842d142209cc39f402d803e08541b88359097a0d341b9847b02ea055400e830d05d60b7412783af164e2d2c09b89ab005a093410e80c4849f085400f83710982259423d831502ea055418682f5037a0bc40088359098211ec30a83ad16c609ac12189c31632127210ac47b003e05d4186821514e22a0c4b3863a842b004423d8315061a0bd400b821505c6117c0de8c5b098e139426782e508721abc1bf848500ea007c0ba8615024a29bc0f0857310c2149c37142158022012443982e906d61aba0bac47b061a0bd45b089830722130462d825112c90556008801f08f60c3417a831502aa0db41b880170d5e06ec1728175187611a4031820d089505d600882f506e2005c35781bd08be131c2728615026e17040b1854309c5055600f847b061a0bd4260896502aa0dac1304155802211ec18a815500320d74088821482ab130452082ec803f007c0aa8371097a2d841b9847b061a11942318315003a23740d38a41056606ec31d415586e22d8423d831502aa0d74176801913bd055600881190429007e008847b061a119418a82f5002e007c1b689830d5e06ec17288dd0c29007e008847b062a005c186846508c6055417a82f105d6007c367834d06b20dac42d88390d9a044c08c83af032a2844136820d04d62cec12780c516b2198c6248579043a28341a2839b02ea190c41f426d802e2422130cc5b04a30124174424d8c3a2cf430b421d8d9e15cc2be85a90baa0e7c27886d0838b2fe416241c3832e08220dec4c517c62b4a0ddc2d916bd06e66128bb91801065e10385310121064e23e8a0102c20c4443e8c4683070c942af4177939a0c94542413f89c2141209dc147159d02fe1b0807b06d102e609481b50f7621c2052c2a30d1d02860088baa811f17342ea85750b1e078405f88d880a70b4434740498666060a01cc07b0d91004600880b90142012409d80a50e0a1be437d819300a6132c09b816908162d3c130813f0aca15c40dc401180721bf4024817711ba044c48f8011099604dc0b480b90142132438286f90dde1c040478915060a1c2c2a9828d08ae161c38182c3156e10743864177814204ee0528be10ded02e626584c90171028626584c9014202e62288b2f0e15028605c80a1084a1c2a05cc0a50142102c024870b083e1c3438281970e060c64380848b055d029601c86fc814300e437e80490e0a132c28e814f0dee16e418a86ef0e020c1422182f2809300e402480a10dfa053c37b40a181421c2c16f8b528143012437b88d10e0d023e01c814d0df9012604780a1009210e417384c9099a0e52050c17700920b64383408f8092023c16d82d902ee1cc2047c04909961c0c38582df13e21c1c1bc86f306ee172c38440498d1e2d4c04784cb064a1aac15c4039809200e426584c9088e1c2a047c70b0e060b24380404996a600e601c8c6b0992133413b808e8073028405286f702ee012405084c90dfe132c09d803901721324106812d0996132426686a90d820efc4c0801d0cd105de26484cd13c504ee266815c8173219c38340a58a3e13345ab8af881431334043860b0de1023e4f1872e8093) (ReplayFast.packedGroup 6 0x3112141c041007a00fc477806b05050a8e0fa82a4853b2bb415c429b94361e2c1658788850b2fdc088818684e722040bb830c84df2e9c473417782ee0d02132c4c3097e10cc199873c84c31fa41ce87ee849313945698080847b00741b6423b883e2b3a080c4c109862f94095406b820201aa032c065102d088e02280410655015e144808b00ae05fc14c41fd8ff20b5c3bd41db891a1fda0e7c22d015a08920e6c3271221071e220868e8363111434741ab85a61a3a0d4c2c90d1d06961c3868e833f0ab4347415d87320d7a05dc3990175054e1da86ce82570edc367410585ee1b3a081c3a90d9d03f61e586ce815b02b4367404d862e0132054c44d0a59029e0ea826e812712ac347408f85c21714347407f8cc62d64288407d814e16f202fc5dd059d00be2af8392804f160c331400180021b7a012c21b035100761aa86ce800301f427885cd0aea00040d285de800300744af8001003a009c01784e905da11e41ef85df16c6088a00ec4e90002009423c822d003a0412012c001045a00bc00e81d100fe009402f407f89d20074180402583560584012893d14b2175c0548c3d0b2e1614483856d14ca316202fc01d0b610006017800100fa01fc4af805e80ff13c42e6857500fa092403f84d5024a024c278407f80fa0f7c00085df1516049421c81fd036219ba03ec12b0dad017e23e819e8003000427885cd0aea04ac27482ed0c8a00741b34001805e13a41ef815d0252000403e805f09e217342ba88c30caa17f41e1810280fb00040ae81290bb500060ae812909e2174c2b48443003a0f7c01784e9038e098402f85f30d9e16bc0008601036a054a000c1290b9a15d40ed81cd039e12bc0f085d50b1e16ac017807f00fa1b1433a86c904ca2364047823b047a03f41d283a700021052130c15d025213c42e6857503b612a42e78bbb06b61a8a0e3c47907be00bc2ef8b6309d20ef20aec3df005e13a40ae85df0c9617e402f812517920a6c443415d89aa0494017864b0bf22f24049c5cd0aea01dc0f0405f803e115454540378c9606d4340402f805e074427885cd0aea00dc0628093005e131401b84e902ba017c547812b09d20e2c2748457088613a41cb87f480bf0f9426284f10b9a16ac221801f053a09842a486cf015604ac5ee8a6b05d6181c02f415d806e13a40ae801f05dd04162a1808a812700bc0e884f10b9a00dc09581d3098a057433381050aea24d460988c4805f00dc017809309d21a4c176409385e20f9401784e7088600dc09584e9071e024c60182f305da115c01383cd072e2162049c037054600be017803702ba0f94273808109e217340958c0306ae0fb45318104805f11f41f284e701020d3427885cd0b5600dc09584e90922024c1ac801f1806015436781c70c2e09cc14282f3005e2aec48d42f3806e04ac2748bdd05df115c251427388ae0fa20e3c01f09ce08cc01883971586050c2768273168d024e27885cd02560e240e380311326024a0e3c12b038d0a8e27885cd0aea1aec5ac84ac849310bc2fe422f920a0dc2095c71b0255083603a815f92861b3a09cc7c7010104ae35184f10b9a09241f7812b024a272c03a89f102720834124822b03a2058452c8a330c7e165209cc15f132600bc09c420d888604ac09282f109d21a3c27885cd13820a8c4e580750aea230c5468656825704ac178844307de13a422b820d05dd04ae00e824909e217342c08575045e04ac331422f85e213a41f784570492110c241822f072e1a44139885285df04b441b422f8492120c117818f049200bc17884e9072e242417742f1803e0572177c60b09e2173409689ca82bf057c5ca4249849217d427885cd0aea04b400e88c30c490b461d886ce858b27ac36742c38d1e2a241a189dc856b220453e8931044e2f72159ca4113be0db42808bc2855f00241ae42558456296447a4029892228042eb802904a90a9620d8423010106f60d38a1703790a6e03f863c851f1dd41ce87d8842f08cc57c41f186ae0f9c0f8412b91862314092821680230044095428d802229e2142c011111d09f6008859084e70044139427b8022136a13cc01107fd09de00889b084e30044183426f8022301a136c011142109ae0088b6484c30044357425180220a6a127c011172d0936008842083e700440f9424b80222d12036c01100d9047e008811e83ef00440fb42478022229a121c011163d08760088bb680ab004402a4215802210aa109c01116a107c60088b4283db004459541c5802207c20dec0110ef105c6008817083770044505419980222b120c0c011154d05e600889fa82b300444cf4135802224ba08dc011023503a6008896081bf00440f640a78022220a045c0110a45020600884c6803f0204053808b003e2ecc176408b814e022a00fc0a7003e022e268820d0115007e040801f014e0cfc19e82ed0722037c1e6813716b230d43d240df85da042457d89e5145203cc0aa40a7814e306c040801d018a15f42ea8214816b079439e40a7803e02d40538c2105be214205acbcf05be1022053c01f067e0cf4109847f14f6020409a892311b6074c08880b504860b7c1b689c31762010c5df408b94f6007c23b82df06da0eb45e740818022007c19e833f0102029c1c882d905be083423b808b0c0e05c42a184e501be2cbc3e740df82b226b44c8408b841a)) (q (ReplayFast.packedGroup 6 0x7462d83cd058221cc022832b04c21e2c580875c84ab032418187ed0f9206840f7876b0686025c3c540c98222032412a8b330f42021c5ac87c905e20ba414dc18504f509560d08a95028d000614d80008347068c0004035806a095201bc035006d04fe09f8000826304c400043f5806a19ea1f8c4dd00010f9e3238000850f00d414343e38c8200021efc035114903b601a80ec804b00d401243d7806a283a1e6c59b000102a6054800080e701cc00040e7806a039c00043cb806a1a121e4c03509e501be0378000825f04bc0004109800200d408443c3806a164a1dec0350cfd0ee601a8af2876f00d454e43b5806a31921d9c03518d50ec601a88f281bb00d406e417d806a05f21d7c0350b090ea66028000874f00d446a43a5983200021d0c03514750e7e4ad8000873b00d4558439b95de00021ccc03517450e5e01a883a80b700d402d4395806a2c6a1c8c03518a10e3e61b8000871b00d4557425984b200021c5c03515810e262688000870f20840004369806a2f1a1b3c03512910d9601a862e86c32ce4000435f8ba200021aec03515a90d6e563800086ab2aac0004353954200021a8c035150d089e1138000869729440004195832a00021a2ca2900010d0e01a88d2867f226400043358e8e0002195c03513490c9e01a8906864b00d429743239166000218fc5610001042e0858000846b00d411a431d8a16000218cc50300010c5e27e8000862b14f4000431189f20002187c4f700010c3627a800086131384000430789be0002181c39100010c0601a867485f700d433842f9806a180212fc03504bd0bde01a8678820f00d408342f5806a1a02179c44900010bc62268000838300d40e042ef889e0002176c50100010b86284800085af141c00042d1806a18c215bc0350cf9062627d8000830b13fc000417b806a194a064c00102222ccc3d087bd029e1fc422682b7166625f40c281890192021a088c001089e05ec16b8111117e12043f8843505a10b5e01a80010fe21e840a787bd034207044798aff08062f020bdc001089e05ec169c2a50f4105ee0008035089e05ec0e0814c82f70004169844f02f605363f887b1029a1ef2169c00109a2021a0bdc00102f608cc16b82d30ad50b5e00084d1006a31ac57c42d387220ba2168c29105920b920bfc17f01150b261608047028d0b0e308804703010ade01a812d0cfd0ad601a880485670f1c37042ad806a1a32060c03501810a9e01a8912854b1ec40a587f0853300041198aa5072208f207ac0010a7a137c3af80a90a6a14dc15b80f483e307c43e7428f83621ba2144c0450082011c193828884ff00041bf878d012508c601a813706a21a140e08720845f00d43e94229806a182c114421f814a087a01ac001110a00d405586bb1302198a077c13716b21e6201ac001045e057c13f803511521404118839101de02bc14787ad11020afc15e80450016205c3b9428f800222a413f8501045e00d42528001115209fc1c8822f006a15042298341162e22c2077c0ef000108be00088a904fe14041c8803504622e4c15e87ad000222a41b5827f006a08c41c8854108a60d0415984b1045d0a2645e80b6845f006c1174231800208c44c741a983521f8a141c243068107f60fe8281050609843bb428383560a3a140c7ef03561f7a118c001046222a41c88541006a0a0432483408503000445483910462150428080350f5a220415f88f9057a02dc5768281051216fc4a28452850300041c887ad11020a6213fc98f000102b605685b4848f000429486d7025a1a52114c107100a1d2a04ec07b054e02720f8c1f1045202aa0f8c1f10d7608a6000843909c204fc2848519072206c40e386d718161b720f8c00108722264370850d0bc21a541f88125080a1b5a0edc0010a8e256a060c0c1020d063e00088a9020e079c04a415b800213441a040858582184201dc03b07c6282201dc4c1097a08a40c7803b00da2c0c308403b8002102c1ac801d069a22a408389b7012a13f403a80850036005c308874306822c0c51d80a1123607340c282fb08c6056c39b8b3903b6097c3b4803b03e1063e000835706b2130425e88a9020e042c2818a1914fe146428d81ef012a021400d80170c222aa40c7422986ae114c16741f183e20e84109c12d0ccd07c631081f1047217f20f8c12d0bfd06f64cb8000837301ac4b94175803a091c0af4123833e0c7205bc01d05a102ce0cf87e680d7010c4554057816604aa019c911006602ba01ac449089a137c45485410a0200d45d08b03145a1f8409b805704fe01ac0e6801d016d01ae4548501089a00d45d08a2d0fc2137c2a08449026e015c1448229046201ac02c827f037a048c62e836b016f0a8c567406b96060d2419180b70ee60b1202bc7e117422c0c6198ad7143a01744d98c25064a0a040f88175042606e201ac057089a22a401a850101de0b0c3d6888100d60dac1688283053303043b942839112157a035c44d006a015c22488a90a0203bc16187ad084a1d7c1b88aed094201ac44483ed026d00d622688a90a021eb4440842500ae0c3c01a826d06e101ae3e682b5025a1e6202bc057089a22a428084df0f5a1d7c2128b9b00d503d607a891080d70a6455e4057889a22a42808541007e00f402087ad0ebe220415c855f001a08c448b806b0506172402b80cf12ba) (ReplayFast.packedGroup 6 0x25f40fd84c1001a057414c8c4300fd05961848175159e080400c8ad280c70484012830300c618243aa40cd8a361d140664153824200940a0c3030451048608883ef0242114c2694121804a0e4c2c48b0302220fbc184819708a60e6c225813f04be14640e881410409047e1848b85184e01c445b88b5075a2fcc5a341118dae1b74088819f187e1f12088c02506060bbc1e7813f024a13ba085c881020307f40a940d781ae0afa074c0250f5a0ed413f40d7808201141054051838208cc0b483b30f9203a40f887670f06035c02887ad0f86109420e87ab0fa20c6c0cd85550a9a24540bf874081d300940c481f0812f01040358041004a0c0c57a82b9020e0ad413f406b804a0c0c5c985c305721eb41d08ace80a70f741798a8a808f114c19f403787260096029835f004a00dc3e5819505de0b6c09b8b5910660de41bb876704ea20d2012c025030e042a012c05306120b841778025008e0ac401b813706120b5c28c81c10e3e25f4567404786120b5c28c835f0315009601b830905c20bbc21c81c1004a011c0358295108901ae1af806b0481011e01b81370f962d641bb8832804b00dc18482e10382025c0e881b9004a06a412581d106120b840d4820505ae146c23089a1044900960e8804706120b5c28d851906be04440a38201066e119c12a80af004a040204bc04706120b5c28c80370382025c0dc8120812f0d7c1ef830905ae1464170803703520cbc5658b73023d00de029818d006e0ca419982e2806f0c2416b818d00a6059428c8037067a1b3201bc193078a06341d787cb01d200dc1758097066d03a60c680530562059418482d70a3203a41af871f044605841ef8b72832706340c983310f99064e0dd835f031a0f7c0c6804103261f320ddc30905ae06341d7851901d22dcc23381b985d600da0d7c1ff03430d6c048418d86120b84029818d05b61f143e581a106ee1f320d0c0e906be2b220c6c30900a6059416b851906be18440c5c293058105d63da8acf05de1aaa074c0e902ea0e9c1d788ec82eb062c18482d70a36146417081750509062e184818b05c103a618482d705c21f2c28c851b01d2062e4be818785e2014a074c18d03160e9c1d781a111d625ec4d387c905e203a20bbc05106361aec36e86d707b60cea0bac2ef00a5025e3e2837706be25e43e6403786be1f2c0298165030e00dc0bb81af0d6205d442781b9065a098c1ea809701e620720d7c857109a116422f846316d505de1af805302ca05dc021806b10ae213422f85e5061206b60dd8a9082ef0d7c0bb806b035e215a0bbc16512fa051c002800906120b5c1708519035230ea01bc35f0f96014c0b287c5030e09840e482650f5606b40bb82a5006d06b603581ad108d099620986dc8393014c0b281c904c60d7c11b82a5006e0bd43768265047219ac18489f6854b014c0b281c904c60d7c20684130f560994156829590aa0bbc09b83bd025a20d2132c05302ca0f5c0bb426386be209c412806b065a09065bd824107a90726242816506be1f2c37082b70dba13641ba82630a4a103c20980d90a561eac0e481cb15ca249c33142619086211419686b103720f5441180f3012e206a0c3c7c506ee1f2a0bbc97d116e0c240c382d682cb0bc4085405380a609843e58b3102c9014e3e5830705ae146402987c902ee0592130c0530f910956235846f0a3212ec16b424181e60e6a0d4c35f12fa17dc0d78309023a2dac28c82d6832b0c24170417580d6252a029c7cb00a61f0a0b2c7c5058e1f0a0acc20503fe07441c54149808a205a089c00d000a0c82088c009000a15b40b2846880030ad400040e985961f12044c31907860c72042c689048100fe074803f001a0b3a01fc005001200fc0448111007a024404a403f861203a40068009010a114c5e78175010a03a4229804108fe003415d8bcf022600140048933007a00fc4888c3d06be0d140f581a506f503a60748085810a16ca074c47b028600140068ad3007a00240748091169903a60a1800d0082002400289e9032a03a45cf830715a60524040803d04da01b418b8159011215420acc005121205641b0835c8303312403f4001887200020a4c041001a0ae41f4411180ba03a63088085808227ba033c0850352019c0a481110f920f0c18c8611084a10741b684a1008a2ec419587ed0f16025c3b540678f9202140d4875707860524176836b030203a408881790986019c0e28a7f04ca157c1698251880e16f20f3c1c50e7d03a644080e900aa02044498045016e2ee403281fc835302141c981a8838b079410a41a9810a03220a4c0850eae06a40a4861083531f243ab808505da06a447c82bd128e002c0038297052a022415f834b016e011405d81fc83531f2417681818fb606a43f8414f8c8a05c4353414d898a01520a4ca5d144e0af2088c0850f920c5c0c282d481931a243f640858eae0324042801f029a1dac08881490f1505363e4806303ce081c4d085cb078601143bb82c504c209444f041498606025c3f641118f620c0c08887c906560f0c1d98b0b029a1ef4178814903021e8462d81ec810b03243ab87b1022215ac51387a1054a05243de87c9075e0bc4176808481931d5c08887c916661e8406482550f7a053c3f8830f062e0bc43e481e506060b0c3e481e903de25f41818757028e07140068163166a))) (q (q (ReplayFast.packedGroup 6 0xdc1138361009a242c02780df003609ec5668495026e0e2401f404f8016002418a85df037a007c1db8762809b002c19a82270092184201bc1cd079a1842019c00b06d900360058009062a0c2457b825d13860db2004c00100160cd418a830903d20d5418f85f7083e083c08d803300122a5400e85df000e06f401e8c5b003e0d1a004c0010612002c19a81e9063e17dc08d8345006e09641d5811d02320034004804d02ba040c07e846d0a420d42026c00b06e500de000800b066a07a418f85f702c60dcc00081e903de0c240058335063e17dc08d834510d2041c06a8163023a0464086800d00120574017810308da11f40e083c913921ffc40088030ffa201c03082110322028a00cc001062a0c240f58af7000d00461d981a30762032a005c0190016000401b813680170004176800b0032070400882e500661cfa00cc013056a004c0058303010e041c00c4033800207a44d7831e80270c5413d40118002002c18182ed062a039c16c80130022021c026823300661cfc4de856a80670004043825903d200cc1a2806907562a92026c001152a004c17685c10e7e2cfc1d240118002004c00580e7062a00440f4803306aa0d14260804d04b20eac0658059018e0d1c437830b034e11b2026c00b06060ad407380198c161d32009c1a3064d004600080e705da0c0c3d48011056a0004176873f01ce0c2400983550032032c4d0820915f2085c290879480330c2402c8019068e0ea41464013800207ac3ad401186121304262813100da1d6a005c00105da0c241c9800b01ce0e8458181970022057c00381e90eb5004600083a10682039c1c982ed062a0c241b580330e7e1ea400883e103da05c443b8053084e067c1fa400b80020e4c1768315061200a4440838f17aa011c15c8055001a002c1458357052e078c0f2804f00ea2e4c03382510e7e07041d383b102d2001c1d18013009a1e7c3d7814b0fd5013e014838f053a011e24c8331044d001e18a80068087000401bc2ed16f900ce00081e904f20c7a017c02f0c1605a404381b5020e070415a8802805f182c09481e10af6168c180807905f100a6000861105da0f4a012c0010c220bb4172400384f618da000c0010006009418180ab048e1aea003c0330689000e000833f0612000c1f883450c660c7a001c00104ba00dc001809104ae0c5401480430f5a00bc1a08a75000e011c4588a41026608d2003c001006e010c3d6825d067e001c262801d033a07341134043806e000419f838f01520d5c003402f806e000412d80e90f5a03dc1a0802f023e011a017c037000209740018091004a314c003c001062a0e7c01b825d00060cfc18482a3005e001c054826f093624d404b402f8002000c0bc800f005e0fdc1a0402f8006000412b8037067e1eb407a888102be014402b4003806e0004001800b06b20924014889506e100a6000833f15fa112a000c02500020c0c027400180020c240178029098201b40228b0301d900be1368029805e00a40838309004a0e4c3c1838d025a01f43cc402f80860bcc1ee8001005e033a027c0290451000601481070086000403f81ff148e0f7c035804e80ff00a402181f105e60bc42128107004a26d42e1879904fe04b41c640018052010c012807f00020504017c04500520094581802f0599000608382f1084a2c0c000407f80860114014810700fe01ae17982f1006e01ac4da407f874e1ed2014c0290086029c03f80cd01ca2c0c0d080cf083604fc28d839c81cb0c2401280e5008a03ac0798393058a03b45b9843711021dca076c30903f201543d640e58342033c20d84290599033e184806c819b010c03f8029019a0ed40ff80e503e103365c581ff136a07c4184802503120bcc21281ed0f5a1e641a0817116b101fe03f8042814f010c06680ef00fe010c01480ed06520c241a4834116060ed41f2805908f6029c06780bb020a0c4a077c0430a3608cc09f839f038204dc11d40cd80520c24077835b15962dcc0ff80f10086009446f806d074e03341c981db00fa2b3a066c02506060bc4066813e81df03bc02140f1808600a407880eb03fe03be20f80ee81e3010c014830901e2105c20f81ac81e300a40d7804301df10b417282cc81db0c241104029808600a403fc2f103e1013e09f825f064a05145368a44805301fc02180ed0742050c031851b0b122c0c12f8341076a00a402783e701dd03b6021807f00c6146c2c48b0304be03c4523407f808601fc09f82cd0a362e04088812101e229145238a6d01da042a078c0f1073904860fa8214822301fc09f8519059a010c136842d110208fa03fc04300fe09b4072c4250f5901fe03f802506e20e4a03fc0430f5a1094136805185e61eb420c8425061207b40fb8051159d018e1a085891606090c12f4043804a04441f781210606010c031807f13e225a44da407f824204440218063004a0c0c184807f05be1f2416e844b16de26d43e187c5017a066455181670e8101fe1f987ce80c70c241eb804302b2048408380250606112c0a3897d001200340e9820301020ee40ae81ce80870c24090804307ae0cac1b388df01ca0024005806d07320b0417282a90275010e4d081530612048408883ef00c6024407883a7008609b4567816503da032a021c0630122010c0908025060626840a98309015604441f7826b028e) (ReplayFast.packedGroup 6 0x2a7c01582af017500ee010800d0085008e18480270dc2003418c8001004201d41b5855b0ae6169c01d80230087041c0b8828680770c2401380750ab615cc2d3800d06320dfc370800105560df2011c093001a0c2418c837f004605c41a0402380460acc26c812307e9009e00c836d004e0ed40104027801e0c2401084c504ee006401d80210032003458184c1061201b41a0800f046a22c40aa400f8042000400686630dc2018c0078239056d0006026801d0dc2006c02782c51342009c06d81b100860bdc0008928804f0b1404f866304720834013404f90ea0086010802900370074440801b016d013600e804b80320db2010c0af06120acc010801906da18442628a5d00aa109402283df0385010e0e386dc80470c2400083e50101008614087f880370cc44408172802b0a044f6400f815e0acc3ea400d801a005400f8037129e0c5400781a5051e1fd2007c021002a00dc006894f062a0db400e800f015e04dc5ac801a804300341b9401b878e1e92007c0150a32007c0068bf9006e253c28d801b09820d6402f827314fe10c41f4861116662aa45fe800e802b0c5437080150dae00dc006838902b60b5200ac12d0d4611cc006850d009d004e02681a50026010c0268487091214341778b59026e070400c843908161e5c1de8053027a015c16d87a10f36005439c802100a21d3c1c886370aae007c3bf80f902ed008603a836306e608ba00ac04b077a005418283390b3a153c0118021036a11d405e836900a1014e0a889f50ade159c31b89cb00f6007c31e405196b20ef44a989d90b750136009804300320134177813716b21e8a026c043006e006421c840b090a06f4538891912fa251c3d984130099004e24280430032135c2058051002604b417b82ef1232251c0cf805880271214009817b003210e420588c302da15cc20884130b3e014c17b82ef1232251c02cc1a50fc9014e1a681cb048a0db44c083008027036423e801914022f5c49582530456058401a8013022e0182028c48501b211f40b48043006e006421c848700a201d403d807700b2014c02d8a0117ae094c1158161002601865fb83430129016e32b8b490bf90166028807500860064096837300f600dc30589bd0d7d01460b4848709120144092812700b200d42ef8212806b11f40b0803480b308e40b7857f01f203fc0ab405188fa05a402180370062006421c848700a607842bc857b0aea15a42a5858b02a204f40288b49026a17f407d809b04ce023411b8b0b0411014635d8487008610e40b48053006e1434242805102e202fc3318bd718a901460f085750b16121415a805104cd015e3c984130f39014e2c68a730aee05b40db80f9021d010e5be86d7008604b41e74051846e08e458a86628087010c1c486d70712007c181850d025a1a8c62a804e8087010c205847d01ae071c0594043856e014c0e380570086071c5ac805080af0b541a0894f026e2d643d3405387121b5c5ac843d00a3149406e404f86e60db403a801d077628fa000c0b5000101361f18000807f0fac0004037862e0002019c311000100c6187800080370c34000401985da0002009c1eb000100360c280008013000400482ed002600341b6861106ae0062009c01300120bc434440138002004c00482ed0fb9004e00482f305e2004c000800905da0bc40068611083a22045b3401980120bc419582b8801b0024178800d0681004e15086a7053e1afa006c00905e2124450e4009800200340c280130012041c00c824304f60ed4181801a80330edc004cbff00020f5c00c81bf002604dc39f8107001200641168521034e10b45414009800200340c2808b0012000400c8013026e0f5c0df873e803702ac0c0400980020794006832b060e006c181800880370064238801301ee02ac00d8031003600cc1b280be806714941344031860208bc134401b800e143411840198002003414d81068027010c006c00d060e0c6428d810707ae006400d801300b601c401889c50ad603440718a248027004c00dc307076a023c195814d00020ed400c83b3011e07140424019820e003400c83b5138a0fb41b64019801a0c1c083836f003e2c2c1f6808080270edc1744011836a18f2006c00d05ce0cac08383d705d20edc02e88f1054e281c18383190a320a4400884c5138616d45908c4e8023000409b81c103cd00361da800d0d1203243fa81ab0fb90036003832b0ac60ed41b980c1058a023c44081fc80171d643a98381045d002602a8028800f001c00583730c12006400883b30212017400683a90156001c004800b0a76049400d83530026198c62a851080371a243ac400d800e002400586bb00f614ec45a800d0c21004600c80330032001c004800b012a2684008801b013100ce0038009001602544d080110efe006e00081eb068a0c541848af700160cd42e582a900d90066000801903d6002c08380070129006600080090032006c09780070016063a00dc00100120c240ea81f30411006618f801300120c2426084c30412247400c845f0255004e004830903a2095c037831f041211845b84007800e021c12c800b00360d4c00380ab0302001c00980868037001c513800900160c54006802907420d0413e8689137500360058335062a0c240548c1c800f002c11e8001001a081c0058335062a0c24003803306ae)) (q (ReplayFast.packedGroup 5 0x2b200ec0010d31005e002807b002d006e01b8008802f005c09685b6802f04b41a7400d85e200260008609000a0024286801716fa003200bc00101560f3c4c08125006a198a00ac3c101f60272007c1b1043d003600080ab16b2312451f4009800e1b82002c6bb0003005c00f800d000a00541918009001e000400d8a2b0186294c0108bff0126008c0128065000e243c00e80b6804b00140068015064600845818bfe8047001400f801b00422ffc02280650511008600d800d002a0c8c00f8b9311020ae444980b7008a019200dc00d000a0054191801f0036157c00480428037007c0068005002a0c8c5c98009003621dc021401b801a0054191801f000a2e4c5ff8881008e224c0fe801a803f00040e88015060e003c09c40158002007c00a8033004207441274021800a2ffc00f8001001a0a0c00480050085007e0028303001a022200ec341014209c41e4821917b205aa00bc00f06e10026000800d0012041c00a830306560a0c15f8028802b0db4007c0050002003425e84c506320c0c0078009020e093c1418bfe801f003400284bd06320c0c007804d001e007400284bd000e02bc006831906060d642628bff110201540a48100801f007400284bd000e02bc006831906d60c0c000822d05060e5437083c70029001600c8373001e00341918389003200041b6800516ea08b4041803f10b6005c0be8115026e030c2eb401790b6075c000400580320db41ac8545000a003c00f81630c2225dc00c8611001e005c00f800d0646065c1cb85e9028e1d8a002c01906da0d5c00b800f001a0c8c1c482c1008a0ebc0cb800512420b243b1400582c6001400c836d06ae003400783230582005c024801f003a0f441ac84c10002044c010821b08dd0086116804103b2265200bc00f001a0c8c00c836d06ae005c012832b0581005e007801f076d003e0108017001e0174014400f8032008400b803d00020034007820700520db414183590a8a0d040508bcf0059008600c83730042000400c8a5d03a209341ac803100aa011404883af0012003403984250b861d8a010c01914ba00040e8824d006209dc0068881045a003c12180b107b2045406182ff0d45005e000800d002e0a0c01440178052003c0b1804b10b6005c1a0847b1461003e00c83728003001c000830306da003c03a8001003e00341918389069a007433188c51146072c2878c55127e1a8421d869e801f000418183728003003c0838021004e008c01585730b4e0034184831906fe1b84000837d0556010a015c55b018a01d4253815a804700040138021004600ec015804d8306010e15a8092805708cc4aa898901a6) (ReplayFast.packedGroup 4 0x20034001400180020024179800380161b72000c00500f600040078007000a004c00886e9000630bc00a4003802e000c3534017802e06cc333400385fa0a7c00181dc802b002400c800516b204dc0e08381105d003e0048019000a004c00883bf0d4e007400a81b5070207043df40018002001403d800e8007006c001401d8036053a000c0010155005e00d821c802b006c0b840138002004c35d8011002a187a009c0010156000435d80010c16003a008c2f70022004c0048001003604b4180843905e202941fc82f9048605ec1fe827b0721004e00582f48023000417b830105f601ec0ef400b802e1b5c000800b070e1a22005c0010016001c20586e10026007404380050c16004200ec3870012006403883410fee25c4308401587020052008c0090032041c15a83851011002e000800b005e0b4400585f900021aec1c280148017001c005864f0016001c1e581290002002421c803911920782005c011003a01ec5f4800a803b005c1de81c1026e2d643cb400b8002002400c81c1070e0e0400587a3152a248c07040118002007400886570036090a00ec001060208e4570863c8023007400f801100022ba200fc0011829004600083010026135c2f3850d00220e0c11b86570c7a08b40e880b90776)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17358 : (runProg 6 (evenMask 217) (s17358,get4 s17358 0) p17358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h48 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h112 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4661 u48 48) u56 56) u112 112) u120 120)
  have u67 := (R (R (R (R Z4662 u48 48) u56 56) u112 112) u120 120)
  have u5 := (R (R (R (R Z4663 u48 48) u56 56) u112 112) u120 120)
  have u69 := (R (R (R (R Z4664 u48 48) u56 56) u112 112) u120 120)
  have u12 := (R (R (R (R (R Z4886 u48 48) u56 56) u76 76) u112 112) u120 120)
  have u20 := (R (R (R (R (R Z5175 u48 48) u56 56) u84 84) u112 112) u120 120)
  have u26 := (R (R (R (R (R Z5400 u48 48) u56 56) u90 90) u112 112) u120 120)
  have u43 := (R (R (R (R (R Z5799 u48 48) u56 56) u107 107) u112 112) u120 120)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17358 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7070,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u91 Z1389 91),(R Z2607 u98 98),(R (R Z4988 u56 56) u120 120)⟩,⟨Z473,Z1654,(R u126 Z2816 126),(R (R Z5644 u56 56) u120 120)⟩,⟨Z787,Z1928,Z3117,(R (R (R Z5998 u4 4) u68 68) u98 98)⟩,⟨Z1119,(R u43 Z2244 43),Z3591,(R (R Z6782 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7298,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1496 u125 125),Z2647,Z5046⟩,⟨Z609,Z1724,(R u57 Z2939 57),(R (R Z5733 u48 48) u112 112)⟩,⟨(R u65 Z856 65),(R u7 Z1997 7),(R u126 Z3208 126),Z6359⟩,⟨(R u71 Z1161 71),Z2318,Z3708,(R (R Z6801 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7564,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1580 91),(R u20 Z2676 20),(R (R (R (R Z5295 u48 48) u56 56) u112 112) u120 120)⟩,⟨Z679,(R (R Z1817 u67 67) u107 107),(R u121 Z2961 121),Z5777⟩,⟨(R u91 Z954 91),(R (R Z2077 u112 112) u120 120),(R u126 Z3303 126),(R (R (R Z6721 u4 4) u28 28) u68 68)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 Z2367 62),Z3824,(R (R Z6837 u4 4) u68 68)⟩⟩,⟨⟨(R u1 Z398 1),Z1606,(R u117 Z2758 117),(R (R Z5567 u48 48) u112 112)⟩,⟨(R u7 Z725 7),(R Z1865 u98 98),(R u121 (R u91 Z3048 91) 121),(R (R (R (R Z5851 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u117 Z1058 117),Z2136,Z3437,(R (R Z6750 u4 4) u68 68)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2541 121),Z3877,(R (R (R Z6861 u4 4) u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7078,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1393 91),(R Z2612 u98 98),Z5015⟩,⟨(R (R Z490 u76 76) u90 90),Z1658,Z2843,(R (R Z5665 u48 48) u112 112)⟩,⟨(R (R Z809 u76 76) u112 112),Z1954,Z3121,(R (R Z6018 u4 4) u68 68)⟩,⟨Z1125,(R u43 (R u12 Z2252 12) 43),Z3614,(R (R Z6786 u4 4) u68 68)⟩⟩,⟨⟨⟨Z289,(R Z7451 u28 28),Z289,Z289⟩,(R u126 Z1530 126),Z2655,Z5236⟩,⟨Z631,Z1735,(R u57 Z2944 57),Z5741⟩,⟨(R u26 (R u20 Z875 20) 26),(R u71 Z2013 71),(R Z3233 u64 64),Z6390⟩,⟨(R u71 Z1169 71),Z2332,Z3733,(R (R Z6807 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7746 u28 28) u98 98),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1584 91),Z2694,Z5302⟩,⟨Z695,Z1821,(R u126 (R u121 Z2992 121) 126),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u20 Z971 20),(R (R Z2081 u112 112) u120 120),Z3333,(R (R Z6729 u4 4) u68 68)⟩,⟨Z1235,Z2441,Z3841,(R (R (R Z6843 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u117 Z2767 117) u125 125),Z5575⟩,⟨(R u71 Z740 71),(R (R Z1870 u68 68) u98 98),Z3071,(R (R Z5861 u56 56) u120 120)⟩,⟨Z1076,(R Z2161 u58 58),Z3512,(R (R Z6755 u4 4) u68 68)⟩,⟨(R u91 Z1372 91),(R u121 Z2548 121),Z3881,(R (R Z6869 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7167,Z35,Z35⟩,Z1461,Z2626,(R (R Z5029 u48 48) u112 112)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u1 Z1672 1),(R u117 Z2863 117),(R (R Z5691 u48 48) u112 112)⟩,⟨(R u65 Z840 65),(R Z1974 u110 110),(R u62 (R u57 Z3131 57) 62),Z6114⟩,⟨(R u7 Z1132 7),Z2282,Z3620,(R (R Z6792 u4 4) u68 68)⟩⟩,⟨⟨⟨Z293,Z7520,Z293,Z293⟩,(R u126 Z1542 126),Z2660,(R (R Z5244 u56 56) u120 120)⟩,⟨Z644,Z1792,(R (R u57 Z2948 57) u58 58),(R (R Z5761 u48 48) u112 112)⟩,⟨Z897,(R u71 Z2021 71),Z3254,Z6694⟩,⟨(R u71 Z1175 71),(R (R Z2342 u110 110) u125 125),Z3763,(R (R Z6813 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7761 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1589,(R (R Z2714 u84 84) u120 120),(R (R Z5514 u48 48) u112 112)⟩,⟨(R Z703 u110 110),Z1829,(R u57 Z3019 57),(R (R Z5821 u48 48) u112 112)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u57 Z2089 57),Z3375,(R (R Z6735 u4 4) u68 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2450 u107 107) u112 112),Z3861,(R (R (R Z6847 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z430 65),Z1640,Z2772,(R (R Z5605 u56 56) u120 120)⟩,⟨(R u71 Z748 71),(R u117 Z1900 117),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5958 u4 4) u68 68)⟩,⟨Z1088,(R (R Z2187 u98 98) u110 110),Z3547,(R (R Z6763 u4 4) u68 68)⟩,⟨(R u91 Z1376 91),Z2573,Z4926,(R (R Z6876 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7193,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1481,Z2642,(R (R Z5037 u48 48) u112 112)⟩,⟨(R u12 Z559 12),(R u65 Z1703 65),Z2868,(R (R Z5714 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R u7 Z1984 7),(R u126 Z3201 126),Z6150⟩,⟨(R u7 Z1141 7),Z2295,Z3661,(R (R (R Z6796 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7544 u98 98),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1557,Z2666,Z5266⟩,⟨(R Z650 u69 69),(R (R Z1813 u67 67) u107 107),(R u121 Z2953 121),(R (R Z5769 u48 48) u112 112)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2053 u56 56),(R Z3260 u125 125),(R (R Z6717 u4 4) u68 68)⟩,⟨(R Z1206 u56 56),(R u62 Z2354 62),Z3782,(R (R (R Z6829 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7849,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1595,(R u117 Z2748 117),(R (R Z5559 u48 48) u112 112)⟩,⟨(R u7 Z713 7),Z1849,(R u57 (R u43 Z3030 43) 57),(R (R Z5841 u48 48) u112 112)⟩,⟨(R (R Z1049 u5 5) u53 53),(R u121 Z2119 121),Z3386,(R (R Z6744 u4 4) u68 68)⟩,⟨(R u121 Z1280 121),Z2507,Z3868,(R (R (R Z6857 u4 4) u68 68) u98 98)⟩⟩,⟨⟨(R u12 Z453 12),Z1650,(R u126 (R u117 Z2803 117) 126),(R (R Z5632 u48 48) u112 112)⟩,⟨(R u12 Z764 12),(R u117 Z1911 117),Z3107,(R (R Z5978 u4 4) u68 68)⟩,⟨Z1108,(R u43 Z2198 43),Z3568,(R (R Z6775 u4 4) u68 68)⟩,⟨(R u91 Z1381 91),(R Z2584 u58 58),(R (R Z4934 u56 56) u120 120),(R (R Z6881 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7071,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1390 91),Z2608,(R (R Z5005 u48 48) u112 112)⟩,⟨Z484,Z1655,(R u126 Z2818 126),(R (R Z5650 u56 56) u120 120)⟩,⟨Z798,Z1931,Z3118,(R (R Z6002 u4 4) u68 68)⟩,⟨Z1121,(R u43 Z2245 43),Z3593,(R (R (R Z6783 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7434 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1497 u125 125),Z2648,(R (R Z5054 u56 56) u120 120)⟩,⟨(R Z625 u5 5),Z1726,(R u57 Z2940 57),(R (R (R (R Z5735 u48 48) u56 56) u112 112) u120 120)⟩,⟨Z859,(R u71 Z2007 71),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6362 u28 28)⟩,⟨(R u71 Z1163 71),Z2319,Z3713,(R (R Z6802 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7691 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1581,(R u20 Z2681 20),(R (R Z5296 u48 48) u112 112)⟩,⟨Z683,Z1818,(R u121 Z2962 121),Z5778⟩,⟨(R u91 Z958 91),(R Z2078 u112 112),(R (R Z3315 u112 112) u120 120),(R (R (R Z6723 u4 4) u68 68) u98 98)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 Z2368 62),Z3830,(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98)⟩⟩,⟨⟨(R u65 Z415 65),Z1614,(R u117 Z2761 117),(R (R (R (R Z5569 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u71 Z733 71),(R (R Z1866 u68 68) u98 98),(R u121 Z3055 121),(R (R Z5852 u48 48) u112 112)⟩,⟨(R u117 Z1064 117),Z2151,Z3446,(R (R Z6751 u4 4) u68 68)⟩,⟨(R u91 Z1368 91),(R u121 Z2542 121),Z3878,(R (R Z6864 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1427 91),Z2613,(R (R Z5018 u56 56) u120 120)⟩,⟨(R (R Z492 u76 76) u90 90),Z1659,(R (R Z2848 u53 53) u56 56),(R (R Z5669 u56 56) u120 120)⟩,⟨(R (R Z810 u76 76) u112 112),Z1966,Z3123,(R (R Z6022 u4 4) u68 68)⟩,⟨Z1126,Z2256,Z3615,(R (R Z6788 u4 4) u68 68)⟩⟩,⟨⟨⟨Z290,Z7484,Z290,Z290⟩,(R u126 Z1535 126),Z2657,Z5237⟩,⟨Z632,Z1765,(R u57 Z2945 57),(R (R Z5744 u56 56) u120 120)⟩,⟨(R u20 Z877 20),(R u71 Z2016 71),(R Z3234 u64 64),Z6394⟩,⟨(R u71 Z1171 71),Z2334,Z3735,(R (R (R Z6808 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7752 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u91 Z1585 91),Z2695,(R (R Z5304 u56 56) u120 120)⟩,⟨(R Z700 u110 110),Z1823,(R u126 (R u121 Z2996 121) 126),(R (R Z5817 u48 48) u112 112)⟩,⟨(R u20 Z974 20),(R (R Z2082 u112 112) u120 120),Z3337,(R (R Z6731 u4 4) u68 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2443,Z3854,(R (R (R Z6844 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z424 65),Z1633,(R (R u117 Z2769 117) u125 125),(R (R Z5578 u56 56) u120 120)⟩,⟨(R u71 Z742 71),Z1871,(R (R Z3092 u58 58) u64 64),(R (R Z5866 u56 56) u120 120)⟩,⟨Z1077,Z2166,Z3519,(R (R Z6759 u4 4) u68 68)⟩,⟨(R u91 Z1373 91),(R u121 (R u117 Z2550 117) 121),Z3883,(R (R Z6872 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7168,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1469 u30 30),Z2632,(R (R Z5033 u56 56) u120 120)⟩,⟨(R u12 Z547 12),(R u65 Z1698 65),(R u117 Z2864 117),(R (R Z5695 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R (R Z1975 u98 98) u110 110),(R u62 Z3191 62),(R Z6130 u28 28)⟩,⟨(R u7 Z1135 7),(R (R (R Z2290 u76 76) u107 107) u112 112),Z3635,(R (R Z6793 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7524 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 Z1546 126),Z2661,Z5258⟩,⟨(R Z646 u69 69),Z1794,(R u121 Z2949 121),(R (R Z5765 u56 56) u120 120)⟩,⟨Z909,(R u71 Z2022 71),Z3257,Z6702⟩,⟨Z1182,(R (R Z2344 u110 110) u125 125),Z3776,(R (R Z6814 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7764 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1590 91),(R (R Z2715 u84 84) u120 120),(R (R Z5518 u56 56) u120 120)⟩,⟨(R Z704 u110 110),Z1830,(R u57 Z3020 57),Z5837⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R u57 (R u43 Z2095 43) 57),Z3380,(R (R Z6737 u4 4) u68 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2451 u112 112),Z3862,(R (R Z6852 u4 4) u68 68)⟩⟩,⟨⟨(R u65 Z431 65),Z1643,(R u62 Z2789 62),(R (R Z5610 u48 48) u112 112)⟩,⟨(R u71 Z749 71),Z1902,Z3102,(R (R Z5962 u4 4) u68 68)⟩,⟨(R Z1098 u30 30),(R (R Z2188 u98 98) u110 110),Z3563,(R (R (R Z6769 u4 4) u28 28) u68 68)⟩,⟨(R u91 Z1377 91),Z2576,Z4927,(R (R Z6878 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7238 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1487,Z2643,(R (R (R (R Z5039 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R (R u12 (R Z567 u4 4) 12) u28 28),(R u65 Z1704 65),Z2869,(R (R Z5725 u48 48) u112 112)⟩,⟨(R u65 Z851 65),(R u7 Z1987 7),(R u126 Z3203 126),Z6154⟩,⟨(R u7 Z1148 7),Z2299,Z3665,(R (R (R Z6798 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7555,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1562,Z2668,Z5269⟩,⟨(R Z651 u69 69),(R Z1814 u67 67),(R u121 Z2955 121),(R (R (R (R Z5771 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2054 u48 48) u56 56),(R Z3263 u125 125),(R (R Z6718 u4 4) u68 68)⟩,⟨Z1210,(R u62 Z2356 62),Z3783,(R (R Z6832 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1597 91),(R u117 Z2749 117),(R (R Z5563 u56 56) u120 120)⟩,⟨(R u7 Z716 7),Z1850,(R u57 (R u43 Z3032 43) 57),(R (R Z5842 u48 48) u112 112)⟩,⟨(R u117 Z1053 117),(R u121 Z2126 121),Z3388,(R (R Z6746 u4 4) u68 68)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u57 Z2509 57),Z3874,(R (R (R Z6858 u4 4) u68 68) u98 98)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z1651,(R u126 (R u117 Z2806 117) 126),(R (R Z5633 u48 48) u112 112)⟩,⟨(R u12 Z770 12),(R Z1919 u69 69),Z3114,(R (R Z5982 u4 4) u68 68)⟩,⟨Z1114,(R u43 Z2207 43),Z3569,(R (R Z6777 u4 4) u68 68)⟩,⟨(R u91 Z1384 91),(R Z2585 u58 58),(R (R Z4972 u48 48) u112 112),Z6957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7072 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1391 91),(R Z2610 u98 98),(R (R Z5009 u56 56) u120 120)⟩,⟨(R (R Z487 u76 76) u90 90),Z1656,Z2825,(R (R Z5651 u56 56) u120 120)⟩,⟨(R (R Z806 u76 76) u112 112),Z1937,Z3119,(R (R Z6010 u4 4) u68 68)⟩,⟨Z1123,(R u43 (R u12 Z2246 12) 43),Z3610,(R (R Z6784 u4 4) u68 68)⟩⟩,⟨⟨⟨Z287,(R Z7447 u28 28),Z287,Z287⟩,(R Z1498 u125 125),Z2649,(R (R Z5232 u56 56) u120 120)⟩,⟨Z628,Z1729,(R u57 Z2941 57),(R (R Z5736 u48 48) u112 112)⟩,⟨Z864,(R u71 Z2010 71),Z3231,Z6366⟩,⟨(R u71 Z1165 71),Z2320,Z3715,(R (R Z6803 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7694 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1582,(R u20 Z2682 20),(R (R Z5300 u56 56) u120 120)⟩,⟨Z686,Z1819,(R u121 Z2963 121),(R (R Z5780 u56 56) u120 120)⟩,⟨(R u91 Z961 91),(R Z2079 u120 120),Z3319,(R (R Z6725 u4 4) u68 68)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2401,Z3833,(R (R (R Z6841 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u117 Z2764 117),(R (R Z5570 u48 48) u112 112)⟩,⟨(R u71 Z736 71),(R (R Z1867 u68 68) u98 98),(R u121 (R u91 Z3057 91) 121),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u117 Z1067 117),(R Z2157 u58 58),Z3501,(R (R Z6753 u4 4) u68 68)⟩,⟨(R u91 Z1369 91),(R u121 (R u117 Z2544 117) 121),Z3879,(R (R Z6865 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7141,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2619,Z5019⟩,⟨Z493,(R u1 Z1663 1),(R Z2850 u56 56),(R (R Z5687 u48 48) u112 112)⟩,⟨Z811,(R (R Z1971 u98 98) u110 110),(R u62 (R u57 Z3125 57) 62),(R (R Z6026 u4 4) u68 68)⟩,⟨Z1127,(R u12 Z2258 12),Z3616,(R (R Z6789 u4 4) u68 68)⟩⟩,⟨⟨⟨Z291,(R Z7512 u28 28),Z291,Z291⟩,(R u126 Z1536 126),Z2658,(R (R Z5240 u48 48) u112 112)⟩,⟨Z635,(R u43 Z1773 43),(R u57 Z2946 57),(R (R Z5750 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u71 Z2018 71),Z3245,Z6398⟩,⟨(R u71 Z1172 71),Z2336,Z3737,(R (R Z6811 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7756 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 Z1586 91),Z2700,(R (R Z5310 u56 56) u120 120)⟩,⟨(R Z701 u110 110),Z1824,(R u126 (R u121 Z2997 121) 126),(R (R Z5818 u48 48) u112 112)⟩,⟨(R u20 Z977 20),Z2083,Z3372,(R (R Z6733 u4 4) u68 68)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z2448 u107 107) u112 112),Z3859,(R (R (R Z6845 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z427 65),Z1637,(R (R u117 Z2770 117) u125 125),(R (R Z5584 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R Z1893 u5 5),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5867 u56 56) u120 120)⟩,⟨Z1079,(R (R Z2183 u98 98) u110 110),Z3522,(R (R Z6760 u4 4) u68 68)⟩,⟨(R u91 Z1374 91),(R u121 (R u117 Z2551 117) 121),Z3886,(R (R Z6874 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7173,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1470 u30 30),Z2634,Z5034⟩,⟨(R u12 Z550 12),(R u65 Z1700 65),(R u117 Z2865 117),(R (R Z5705 u56 56) u120 120)⟩,⟨(R u65 Z845 65),(R (R Z1976 u98 98) u110 110),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6134⟩,⟨(R u7 Z1137 7),(R (R (R Z2291 u76 76) u107 107) u112 112),Z3645,(R (R Z6794 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7528 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1547 u90 90),Z2663,Z5260⟩,⟨(R Z647 u69 69),Z1797,(R u121 Z2951 121),Z5766⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2023 71),(R Z3258 u125 125),(R (R Z6713 u4 4) u68 68)⟩,⟨(R u20 Z1193 20),(R (R Z2345 u110 110) u125 125),Z3778,(R (R Z6816 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7766 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1591 91),(R (R Z2717 u84 84) u120 120),(R (R Z5539 u56 56) u120 120)⟩,⟨(R u7 Z707 7),Z1832,(R u57 (R u43 Z3021 43) 57),(R (R Z5838 u48 48) u112 112)⟩,⟨Z1023,(R u121 Z2115 121),Z3382,(R (R (R Z6738 u4 4) u28 28) u68 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2452 u107 107) u112 112),Z3864,(R (R Z6853 u4 4) u68 68)⟩⟩,⟨⟨Z440,Z1646,(R u62 Z2790 62),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R u117 Z1903 117),Z3104,(R (R Z5970 u4 4) u68 68)⟩,⟨(R Z1101 u30 30),(R u43 Z2191 43),Z3564,(R (R (R Z6771 u4 4) u68 68) u98 98)⟩,⟨(R u91 Z1378 91),(R Z2581 u58 58),(R (R Z4930 u48 48) u112 112),(R (R Z6879 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z7256 u28 28),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,Z1490,Z2645,(R (R Z5040 u48 48) u112 112)⟩,⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z1706 u98 98),(R Z2876 u120 120),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u65 Z853 65),(R u7 Z1990 7),(R u126 Z3204 126),Z6158⟩,⟨(R u7 Z1149 7),Z2310,Z3690,(R (R Z6799 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7559,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1563,(R u20 Z2670 20),(R (R Z5274 u56 56) u120 120)⟩,⟨Z652,(R (R Z1815 u67 67) u107 107),(R u121 Z2956 121),(R (R Z5772 u48 48) u112 112)⟩,⟨Z917,Z2057,(R u126 Z3291 126),(R (R Z6719 u4 4) u68 68)⟩,⟨Z1222,(R u62 Z2358 62),Z3789,(R (R Z6834 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1598 91),(R u117 Z2755 117),Z5564⟩,⟨(R u7 Z719 7),Z1852,(R u121 Z3045 121),(R (R (R (R Z5844 u48 48) u56 56) u112 112) u120 120)⟩,⟨Z1054,(R u121 Z2128 121),Z3390,(R (R Z6748 u4 4) u68 68)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2535 121),Z3875,(R (R (R Z6859 u4 4) u68 68) u98 98)⟩⟩,⟨⟨(R u26 Z457 26),Z1652,(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z5635 u48 48) u56 56) u112 112) u120 120)⟩,⟨Z772,Z1924,Z3115,(R (R Z5986 u4 4) u68 68)⟩,⟨Z1115,(R u43 Z2210 43),Z3570,(R (R Z6779 u4 4) u68 68)⟩,⟨(R u91 Z1386 91),(R Z2586 u58 58),(R (R Z4976 u56 56) u120 120),Z7038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7073,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1392 91),(R Z2611 u98 98),(R (R Z5014 u48 48) u112 112)⟩,⟨(R (R Z489 u76 76) u90 90),Z1657,Z2842,(R (R Z5660 u56 56) u120 120)⟩,⟨(R (R Z807 u76 76) u112 112),Z1953,Z3120,(R (R Z6014 u4 4) u68 68)⟩,⟨Z1124,(R u43 (R u12 Z2251 12) 43),Z3613,(R (R (R Z6785 u4 4) u68 68) u98 98)⟩⟩,⟨⟨⟨Z288,(R Z7450 u28 28),Z288,Z288⟩,(R Z1499 u125 125),Z2652,Z5235⟩,⟨Z629,Z1734,(R u57 Z2943 57),(R (R Z5740 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z866 20) 26),(R u71 Z2012 71),(R Z3232 u64 64),Z6386⟩,⟨(R u71 Z1167 71),Z2321,Z3716,(R (R Z6804 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7738 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1583,(R u20 Z2686 20),Z5301⟩,⟨Z689,Z1820,(R (R u121 Z2964 121) u125 125),(R (R Z5786 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z2080 u112 112) u120 120),Z3328,(R (R Z6726 u4 4) u68 68)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u43 Z2413 43),Z3837,(R (R (R Z6842 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u117 Z2766 117) u125 125),(R (R Z5574 u56 56) u120 120)⟩,⟨(R u71 Z739 71),(R (R Z1868 u68 68) u98 98),(R u121 (R u91 Z3059 91) 121),(R (R Z5860 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),(R Z2159 u58 58),Z3509,(R (R (R Z6754 u4 4) u28 28) u68 68)⟩,⟨(R u91 Z1370 91),(R u121 Z2547 121),Z3880,(R (R Z6867 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7154,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1447,Z2625,Z5020⟩,⟨(R u91 Z531 91),(R u1 Z1666 1),(R u117 Z2862 117),(R (R (R (R Z5690 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u1 Z823 1),(R (R Z1972 u98 98) u110 110),(R u62 (R u57 Z3130 57) 62),Z6106⟩,⟨Z1128,(R u12 Z2262 12),Z3619,(R (R Z6791 u4 4) u68 68)⟩⟩,⟨⟨⟨Z292,Z7518,Z292,Z292⟩,(R u126 Z1541 126),Z2659,Z5241⟩,⟨Z641,(R Z1788 u3 3),(R u57 Z2947 57),(R (R Z5751 u56 56) u120 120)⟩,⟨(R u26 Z882 26),(R u71 Z2019 71),Z3246,(R Z6554 u28 28)⟩,⟨(R u71 Z1174 71),Z2339,Z3756,(R (R Z6812 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7758 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1588,Z2706,(R (R Z5311 u56 56) u120 120)⟩,⟨(R Z702 u110 110),Z1826,Z3018,(R (R (R (R Z5820 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u20 Z983 20),(R u57 (R u43 Z2086 43) 57),Z3373,(R (R Z6734 u4 4) u68 68)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z2449 u107 107) u112 112),Z3860,(R (R (R Z6846 u4 4) u28 28) u68 68)⟩⟩,⟨⟨(R u65 Z428 65),Z1639,(R (R u117 Z2771 117) u125 125),(R (R Z5585 u56 56) u120 120)⟩,⟨(R u71 Z746 71),Z1899,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5954 u4 4) u68 68)⟩,⟨Z1082,(R Z2186 u98 98),Z3531,(R (R Z6762 u4 4) u68 68)⟩,⟨(R u91 Z1375 91),Z2560,Z4925,(R (R Z6875 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7179,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1472 u30 30),Z2640,(R (R Z5036 u48 48) u112 112)⟩,⟨(R u12 Z553 12),(R u65 Z1701 65),(R u117 Z2866 117),(R (R Z5710 u48 48) u112 112)⟩,⟨(R u65 Z847 65),(R u7 Z1981 7),(R u126 Z3200 126),Z6146⟩,⟨(R u7 Z1139 7),(R (R (R Z2293 u76 76) u107 107) u112 112),Z3649,(R (R Z6795 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7529 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1553,Z2665,(R (R Z5265 u56 56) u120 120)⟩,⟨(R Z649 u69 69),Z1803,(R u121 Z2952 121),(R (R Z5768 u48 48) u112 112)⟩,⟨(R (R Z912 u84 84) u90 90),Z2024,(R Z3259 u125 125),(R (R Z6716 u4 4) u68 68)⟩,⟨(R u20 Z1199 20),(R (R Z2346 u110 110) u125 125),Z3780,(R (R Z6818 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7767 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1592 91),(R (R Z2718 u84 84) u120 120),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u7 Z710 7),Z1835,(R u57 Z3029 57),(R (R (R (R Z5840 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R (R Z1046 u5 5) u53 53),(R u121 Z2117 121),Z3384,(R (R Z6743 u4 4) u68 68)⟩,⟨(R u121 Z1279 121),(R Z2453 u107 107),Z3866,(R (R (R Z6856 u4 4) u68 68) u98 98)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z1649,(R u62 Z2792 62),(R (R Z5625 u48 48) u112 112)⟩,⟨Z758,(R u117 Z1905 117),Z3106,(R (R Z5974 u4 4) u68 68)⟩,⟨Z1105,(R u43 Z2194 43),Z3566,(R (R Z6774 u4 4) u68 68)⟩,⟨(R u91 Z1379 91),(R Z2582 u58 58),Z4931,(R (R Z6880 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z247,Z7288,Z247,Z247⟩,(R Z1495 u125 125),Z2646,(R (R Z5044 u56 56) u120 120)⟩,⟨Z599,Z1723,(R u57 Z2938 57),(R (R Z5732 u48 48) u112 112)⟩,⟨(R u65 Z854 65),(R u7 Z1995 7),(R u126 Z3206 126),Z6166⟩,⟨(R u71 Z1158 71),Z2316,Z3696,(R (R Z6800 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7561,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1574 u27 27),(R u20 Z2675 20),(R (R Z5292 u48 48) u112 112)⟩,⟨Z653,(R (R Z1816 u67 67) u107 107),(R u121 Z2957 121),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),Z2069,(R u126 Z3294 126),(R (R Z6720 u4 4) u68 68)⟩,⟨(R Z1229 u84 84),(R u62 Z2365 62),Z3823,(R (R Z6835 u4 4) u68 68)⟩⟩,⟨⟨(R u71 Z370 71),Z1603,(R u117 Z2757 117),(R (R Z5566 u48 48) u112 112)⟩,⟨(R u7 Z722 7),Z1861,(R u121 Z3046 121),(R (R (R (R Z5850 u48 48) u56 56) u112 112) u120 120)⟩,⟨(R u117 Z1056 117),(R Z2131 u107 107),Z3433,(R (R Z6749 u4 4) u68 68)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u121 (R u117 Z2538 117) 121),Z3876,(R (R (R Z6860 u4 4) u68 68) u98 98)⟩⟩,⟨⟨(R u26 Z459 26),Z1653,(R u126 Z2815 126),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u12 Z775 12),Z1925,Z3116,(R (R (R Z5990 u4 4) u28 28) u68 68)⟩,⟨Z1118,Z2242,Z3589,(R (R Z6780 u4 4) u68 68)⟩,⟨(R u91 Z1388 91),Z2590,Z4985,Z7053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17358 ok17358)
