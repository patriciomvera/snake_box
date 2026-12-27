import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s15500 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646433132596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564735) (lf 8560036935707285307424) (lf 1564735) (lf 1564735)) (lf 2040055) (lf 94563637493784)) (node (node (lf 1695879) (lf 1117002666804428872) (lf 1695879) (lf 1695879)) (node (lf 15772278987) (lf 1071975471858434136) (lf 15772278987) (lf 15772278987)) (lf 3473717) (lf 12482723892)) (node (node (lf 14966595743) (lf 738671711003901972) (lf 14966595743) (lf 14966595743)) (lf 52232909905947) (lf 3473785) (lf 16643981408)) (node (node (lf 11611234445) (lf 828744804740546580) (lf 11611234445) (lf 11611234445)) (lf 16712016073) (lf 9060483112) (lf 900814488306352172))) (node (node (node (lf 1409359877) (lf 136347495694388) (lf 1409359877) (lf 1409359877)) (node (lf 9371810785588751483038) (lf 747687703466000420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1007675) (lf 5772050456)) (node (node (lf 10134659219) (lf 139646433149012) (lf 10134659219) (lf 10134659219)) (lf 16040714439) (lf 3178833) (lf 12482986042)) (node (node (lf 2617548835) (lf 7969669054559328321544) (lf 2617548835) (lf 2617548835)) (lf 53332690018337) (lf 3506559) (lf 94563771711528)) (node (node (lf 16040452263) (lf 891802896105242644) (lf 16040452263) (lf 16040452263)) (lf 7315742765) (lf 1144016568994218042) (lf 94564040474668))) (node (node (node (lf 1122439) (lf 1116994970223067194) (lf 1122439) (lf 1122439)) (node (lf 15235375299) (lf 8191327236412815376420) (lf 15235375299) (lf 15235375299)) (lf 3416479) (lf 128649974775832)) (node (node (lf 47830433718291) (lf 6443188310) (lf 47830433718291) (lf 47830433718291)) (lf 12544308434414017740820) (lf 3375457) (lf 13422461000)) (node (node (lf 55528894308389) (lf 891802895299936264) (lf 55528894308389) (lf 55528894308389)) (lf 1876069) (lf 139647037456408) (lf 102260621656104)) (node (node (lf 12550824083) (lf 1071965572898340884) (lf 12550824083) (lf 12550824083)) (lf 140203773485231) (lf 136348502523990) (lf 1053936877919010860))) (node (node (node (lf 1155211) (lf 1116998268757950528) (lf 1155211) (lf 1155211)) (node (lf 57729796874309) (lf 1044953873154637912) (lf 57729796874309) (lf 57729796874309)) (lf 3195163) (lf 15704342568)) (node (node (lf 10404224882845061103626) (lf 1117021358502264922) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 53332287332425) (lf 3457387) (lf 17046683732)) (node (node (lf 1400875) (lf 972886380290703368) (lf 1400875) (lf 1400875)) (lf 127558718357668) (lf 737291) (lf 139646433132584)) (node (node (lf 1107989974287171734) (lf 972878684648833046) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1859795) (lf 688152) (lf 1144019866924613684)))) (node (node (node (node (lf 1335429) (lf 6845808692) (lf 1335429) (lf 1335429)) (node (lf 11732417495893935505438) (lf 1044936279357980704) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1693419988264583272) (lf 1053936877918584856)) (node (node (lf 7600842271574581133446) (lf 1026930672914923592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 13624713357) (lf 3391803) (lf 704564)) (node (node (lf 12819095703) (lf 5534689829625983565832) (lf 12819095703) (lf 12819095703)) (lf 1826911) (lf 3219847) (lf 136354743648356)) (node (node (lf 7449468971) (lf 8191029990041315360788) (lf 7449468971) (lf 7449468971)) (lf 61030211084331) (lf 9060401204) (lf 1026915279751774252))) (node (node (node (lf 9463472261) (lf 136347495743540) (lf 9463472261) (lf 9463472261)) (node (lf 21475368992) (lf 108864000524324) (lf 21475368992) (lf 21475368992)) (lf 69826438225983) (lf 136347495596056)) (node (node (lf 10403111059) (lf 136347495645268) (lf 10403111059) (lf 10403111059)) (lf 1513254010252492816) (lf 3473749) (lf 128655343566906)) (node (node (lf 12013838499) (lf 6051252706886319079432) (lf 12013838499) (lf 12013838499)) (lf 1585320401457315872) (lf 196619) (lf 1116987273641295912)) (node (node (lf 1581229) (lf 8560036929110215540756) (lf 1581229) (lf 1581229)) (lf 69826438324327) (lf 1116998270033264704) (lf 1053936877918912556))) (node (node (node (lf 40133852274697) (lf 900825485436059712) (lf 40133852274697) (lf 40133852274697)) (node (lf 125907571876035) (lf 972878685722574886) (lf 125907571876035) (lf 125907571876035)) (lf 3178761) (lf 128649974824984)) (node (node (lf 18143619768341) (lf 6845890646) (lf 18143619768341) (lf 18143619768341)) (lf 12618104422856315822102) (lf 3514795) (lf 125357748158536)) (node (node (lf 94569074278532) (lf 828753600028393480) (lf 94569074278532) (lf 94569074278532)) (lf 107598678076773038304280644) (lf 1105972) (lf 1026926274868150312)) (node (node (lf 11363716796102272647188) (lf 828750302432985110) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1007735) (lf 125353386082400) (lf 9371972904725949218860))) (node (node (node (lf 1206973497100812292) (lf 1144019866924875840) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 57730333810761) (lf 972886383914582078) (lf 57730333810761) (lf 57730333810761)) (lf 3211559) (lf 102266124582956)) (node (node (lf 1302559) (lf 1053967664244621408) (lf 1302559) (lf 1302559)) (lf 48933972287513) (lf 3342703) (lf 835670)) (node (node (lf 102815948431523) (lf 1044909887320621064) (lf 102815948431523) (lf 102815948431523)) (lf 57731273498697) (lf 15301959780) (lf 139646433148968)) (node (node (lf 1531963) (lf 8191327228716233981974) (lf 1531963) (lf 1531963)) (lf 991349) (lf 15301640216) (lf 109957605818420)))) (node (node (node (node (lf 1597575) (lf 125351037190196) (lf 1597575) (lf 1597575)) (node (lf 140200686117051) (lf 7969876233336327274528) (lf 140200686117051) (lf 140200686117051)) (lf 136905775456441) (lf 1053944574500093976)) (node (node (lf 5436088337) (lf 9150611991234194735176) (lf 5436088337) (lf 5436088337)) (lf 1695823) (lf 3309887) (lf 835636)) (node (node (lf 53330676293657) (lf 666607517010395144) (lf 53330676293657) (lf 53330676293657)) (lf 69825498701903) (lf 3441021) (lf 17046683750)) (node (node (lf 1433771) (lf 6272613642368306118676) (lf 1433771) (lf 1433771)) (lf 109412288176132714901618730) (lf 136348770959412) (lf 7379535393577343860780))) (node (node (node (lf 13221601413) (lf 864793389076840506) (lf 13221601413) (lf 13221601413)) (node (lf 13356277955) (lf 8191210142822503530532) (lf 13356277955) (lf 13356277955)) (lf 140203773386943) (lf 128649974693912)) (node (node (lf 46732801122323) (lf 136347495694420) (lf 46732801122323) (lf 46732801122323)) (lf 6107619411) (lf 3424599) (lf 12885590080)) (node (node (lf 15235080355) (lf 7010483398720960593928) (lf 15235080355) (lf 15235080355)) (lf 7181475939) (lf 109960223064088) (lf 109955995041832)) (node (node (lf 1466419) (lf 1071957876316946452) (lf 1466419) (lf 1466419)) (lf 13503584176538449985582) (lf 9060401236) (lf 94564443144236))) (node (node (node (lf 79174032212100) (lf 105559559422016) (lf 79174032212100) (lf 79174032212100)) (node (lf 15369543813) (lf 1044926379995037734) (lf 15369543813) (lf 15369543813)) (lf 3162383) (lf 12885426216)) (node (node (lf 48930482233367) (lf 1144050653250650198) (lf 48930482233367) (lf 48930482233367)) (lf 66526426882133) (lf 3424613) (lf 139651399532616)) (node (node (lf 10846892702916925472774) (lf 108864000294920) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 107598678076773038304034852) (lf 12886007872) (lf 1026930672914726952)) (node (node (lf 12819308695) (lf 8191075027137100775446) (lf 12819308695) (lf 12819308695)) (lf 1007667) (lf 139647037456480) (lf 102260621656116))) (node (node (node (lf 1187975) (lf 1026930672914825288) (lf 1187975) (lf 1187975)) (node (lf 128106595131529) (lf 972885277557784644) (lf 128106595131529) (lf 128106595131529)) (lf 3457321) (lf 11543429164)) (node (node (lf 6375612447) (lf 136347495743584) (lf 6375612447) (lf 6375612447)) (lf 66526963769369) (lf 3424627) (lf 15301640282)) (node (node (lf 129205167022243) (lf 8560289124092278980616) (lf 129205167022243) (lf 129205167022243)) (lf 57731273269289) (lf 16644104312) (lf 125351171489832)) (node (node (lf 105015911276715) (lf 7010501426313609642016) (lf 105015911276715) (lf 105015911276715)) (lf 2023543) (lf 17046683672) (lf 1144024264971190324)))) (node (node (node (node (lf 1335443) (lf 139646433181748) (lf 1335443) (lf 1335443)) (node (lf 17114325179) (lf 999907979665588256) (lf 17114325179) (lf 17114325179)) (lf 136905708208312) (lf 109956800512024)) (node (node (lf 1319057) (lf 125351037157460) (lf 1319057) (lf 1319057)) (lf 13893198023) (lf 3408193) (lf 105565599039546)) (node (node (lf 12886220958) (lf 5903633718300100444168) (lf 12886220958) (lf 12886220958)) (lf 17047478430) (lf 3359103) (lf 837764092583575592)) (node (node (lf 11745452199) (lf 7969714097152671875092) (lf 11745452199) (lf 11745452199)) (lf 130857656139946) (lf 102263641866298) (lf 8412580083304722071596))) (node (node (node (lf 1105927) (lf 9371846811632964010042) (lf 1105927) (lf 1105927)) (node (lf 13624729795) (lf 999907979934023716) (lf 13624729795) (lf 13624729795)) (lf 140203706269886) (lf 128649974726680)) (node (node (lf 1220754) (lf 1144039658134208596) (lf 1220754) (lf 1220754)) (lf 48933972254741) (lf 3440987) (lf 12885737536)) (node (node (lf 29139809902627) (lf 8191075019440519381000) (lf 29139809902627) (lf 29139809902627)) (lf 15369789603) (lf 125353386082328) (lf 139646432870440)) (node (node (lf 1532083) (lf 108861583917076) (lf 1532083) (lf 1532083)) (lf 16040943791) (lf 139647037456468) (lf 1026915279752085548))) (node (node (node (lf 106507) (lf 105559559454784) (lf 106507) (lf 106507)) (node (lf 113263121064070) (lf 13289062480) (lf 113263121064070) (lf 113263121064070)) (lf 3293455) (lf 737320)) (node (node (lf 48929945329673) (lf 139646433230938) (lf 48929945329673) (lf 48929945329673)) (lf 53332287348761) (lf 3457383) (lf 15301640276)) (node (node (lf 57727112241161) (lf 7969849198544423469064) (lf 57727112241161) (lf 57727112241161)) (lf 128108474179749) (lf 1106006) (lf 5772050472)) (node (node (lf 855785096216887446) (lf 8191093041535610290198) (lf 855785096216887446) (lf 855785096216887446)) (lf 111830139851395718072385586) (lf 426008) (lf 105559156588596))) (node (node (node (lf 1302667) (lf 1144024264971288648) (lf 1302667) (lf 1302667)) (node (lf 1044953874296258696) (lf 122059079008336) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3457325) (lf 11543560236)) (node (node (lf 6375596055) (lf 1117018059967348836) (lf 6375596055) (lf 6375596055)) (lf 2031833) (lf 3375481) (lf 17046683738)) (node (node (lf 8633913991695749628042) (lf 8781388846397831544844) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66527500509225) (lf 102263909990440) (lf 136347495743528)) (node (node (lf 104466155454618) (lf 8781388857392947822624) (lf 104466155454618) (lf 104466155454618)) (lf 8523800679) (lf 125351036780568) (lf 125351037141044))))) (node (node (node (node (node (lf 1106053) (lf 6040502324) (lf 1106053) (lf 1106053)) (node (lf 69823350956091) (lf 108864000491552) (lf 69823350956091) (lf 69823350956091)) (lf 2089207) (lf 94563771711512)) (node (node (lf 1433759) (lf 109958008619080) (lf 1433759) (lf 1433759)) (node (lf 15772246211) (lf 1071978770393317470) (lf 15772246211) (lf 15772246211)) (lf 3506485) (lf 12885426228)) (node (node (lf 10671579287) (lf 972858891627593748) (lf 10671579287) (lf 10671579287)) (lf 12765696389844703002698) (lf 3506553) (lf 17046683744)) (node (node (lf 11611185293) (lf 891795199523733524) (lf 11611185293) (lf 11611185293)) (lf 136355080077512) (lf 139647037456424) (lf 94563637559340))) (node (node (node (lf 2483101701) (lf 139646433230900) (lf 2483101701) (lf 2483101701)) (node (lf 1581121) (lf 7969741127546529169444) (lf 1581121) (lf 1581121)) (lf 1007725) (lf 6443139096)) (node (node (lf 10403094675) (lf 6443188308) (lf 10403094675) (lf 10403094675)) (lf 16040845519) (lf 3375445) (lf 12483035194)) (node (node (lf 2886000675) (lf 8191029983444245594120) (lf 2886000675) (lf 2886000675)) (lf 53332689952801) (lf 3539327) (lf 94564040146984)) (node (node (lf 16040583343) (lf 8560027921910960783380) (lf 16040583343) (lf 16040583343)) (lf 7315693613) (lf 105562176667712) (lf 94564443127852))) (node (node (node (lf 1237127) (lf 8634103149472806371386) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 8560262117887677497380) (lf 1613893) (lf 1613893)) (lf 3449251) (lf 139646433230872)) (node (node (lf 10256524826167014998022) (lf 128649974726742) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12544308436063486509076) (lf 3408225) (lf 13422477384)) (node (node (lf 55528894341157) (lf 738665111048454152) (lf 55528894341157) (lf 55528894341157)) (lf 59930430971973) (lf 1105960) (lf 1026922976333217832)) (node (node (lf 29140480991253) (lf 972858889278717972) (lf 29140480991253) (lf 29140480991253)) (lf 1144045712696787118) (lf 136348770959446) (lf 1116987273641721900))) (node (node (node (lf 1269899) (lf 1144019866924826688) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 1071975470918910040) (lf 44535120437257) (lf 44535120437257)) (lf 3277083) (lf 16643981352)) (node (node (lf 10404368998033136959498) (lf 1144042956669141082) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 66526963769429) (lf 3195245) (lf 737366)) (node (node (lf 58827831877675) (lf 999907978054975496) (lf 58827831877675) (lf 58827831877675)) (lf 13208400242012188368994) (lf 1106016) (lf 6443155496)) (node (node (lf 1107989973884518550) (lf 972886381230227478) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1859763) (lf 704536) (lf 109956800512052)))) (node (node (node (node (lf 1597573) (lf 136347495612468) (lf 1597573) (lf 1597573)) (node (lf 11732696719070832476190) (lf 8560145022098342395936) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1693419988264583256) (lf 5637570584)) (node (node (lf 1140957193) (lf 109958008668232) (lf 1140957193) (lf 1140957193)) (lf 1663117) (lf 3440955) (lf 737332)) (node (node (lf 14966579351) (lf 5903624711100845686792) (lf 14966579351) (lf 14966579351)) (lf 53332690034775) (lf 3375485) (lf 139653278580836)) (node (node (lf 4228243495) (lf 8559964871516177481748) (lf 4228243495) (lf 4228243495)) (lf 109412288176133265261609034) (lf 9060483124) (lf 94564845518892))) (node (node (node (lf 11074084997) (lf 139646433280052) (lf 11074084997) (lf 11074084997)) (node (lf 12953575609) (lf 972878685588357156) (lf 12953575609) (lf 12953575609)) (lf 14093884496544902529118) (lf 6040502296)) (node (node (lf 14161207443) (lf 125351037239380) (lf 14161207443) (lf 14161207443)) (lf 1513262256791076880) (lf 3490133) (lf 136351925076026)) (node (node (lf 15235063971) (lf 6125039683181291503624) (lf 15235063971) (lf 15235063971)) (lf 12986944728738332016672) (lf 1138712) (lf 1144008871808172072)) (node (node (lf 1417361) (lf 855785094202769428) (lf 1417361) (lf 1417361)) (lf 69826438291535) (lf 1144019867529101376) (lf 1116987273641623596))) (node (node (node (lf 40134926082057) (lf 9150485886046581620800) (lf 40134926082057) (lf 40134926082057)) (node (lf 15369543875) (lf 1044936279760633894) (lf 15369543875) (lf 15369543875)) (lf 3227913) (lf 11543085096)) (node (node (lf 13745439023113) (lf 128649974775894) (lf 13745439023113) (lf 13745439023113)) (lf 1777753) (lf 3539297) (lf 13422608456)) (node (node (lf 125355869642914) (lf 747672310303211528) (lf 125355869642914) (lf 125355869642914)) (lf 107598678076773038304280612) (lf 425995) (lf 1053947873035026472)) (node (node (lf 1387172460461588500) (lf 891800697216172054) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 974947) (lf 9060532320) (lf 9150638997438796218412))) (node (node (node (lf 774698310208405636) (lf 1116998268758048832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 48933703852041) (lf 108864805142596) (lf 48933703852041) (lf 48933703852041)) (lf 3227943) (lf 105564659515436)) (node (node (lf 2214846491) (lf 1117018059967332448) (lf 2214846491) (lf 2214846491)) (lf 66526426865689) (lf 3482023) (lf 16643981398)) (node (node (lf 129204227498147) (lf 8191327221019652587528) (lf 129204227498147) (lf 129204227498147)) (lf 57731273498665) (lf 1106022) (lf 136347495645224)) (node (node (lf 34638576050203) (lf 972886381498662938) (lf 34638576050203) (lf 34638576050203)) (lf 958565) (lf 835608) (lf 1026930672914726964)))) (node (node (node (node (lf 1204363) (lf 6845841460) (lf 1204363) (lf 1204363)) (node (lf 17114341567) (lf 8191237162221244547104) (lf 17114341567) (lf 17114341567)) (lf 136904835801273) (lf 105558753935384)) (node (node (lf 9731940489) (lf 1117002666804559944) (lf 9731940489) (lf 9731940489)) (lf 6376005711) (lf 3326271) (lf 15704342580)) (node (node (lf 53330676293649) (lf 7969660047360073564168) (lf 53330676293649) (lf 53330676293649)) (lf 69825364451415) (lf 3473789) (lf 136355146301546)) (node (node (lf 1433767) (lf 828750302298767380) (lf 1433767) (lf 1433767)) (lf 131407411962027) (lf 139647037456436) (lf 837764094731173932))) (node (node (node (lf 11074183301) (lf 8412580091001303466042) (lf 11074183301) (lf 11074183301)) (node (lf 13624713411) (lf 891820489365291044) (lf 13624713411) (lf 13624713411)) (lf 140204243271902) (lf 139646433148952)) (node (node (lf 46732801155093) (lf 139646433230932) (lf 46732801155093) (lf 46732801155093)) (lf 5839151123) (lf 3490135) (lf 12885606464)) (node (node (lf 12013887651) (lf 891800696276647944) (lf 12013887651) (lf 12013887651)) (lf 7181492323) (lf 9060401176) (lf 5771788328)) (node (node (lf 3959857203) (lf 8560145015501272629268) (lf 3959857203) (lf 3959857203)) (lf 13503584176538181550126) (lf 9060483156) (lf 1026915279752052780))) (node (node (node (lf 900799099506311300) (lf 105559962075200) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1026930679425286276) (lf 8191327237512327004198) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3211535) (lf 13422362664)) (node (node (lf 48929945346057) (lf 125351037239386) (lf 48929945346057) (lf 48929945346057)) (lf 48934106603545) (lf 3457381) (lf 704596)) (node (node (lf 95668720124038) (lf 972878683709308936) (lf 95668720124038) (lf 95668720124038)) (lf 128108474425541) (lf 1106004) (lf 109958008471592)) (node (node (lf 16577454265) (lf 8560009908611962896406) (lf 16577454265) (lf 16577454265)) (lf 811091) (lf 1144050653854679160) (lf 1026922976333217844))) (node (node (node (lf 1302673) (lf 109958008569928) (lf 1302673) (lf 1302673)) (node (lf 1044953874296258756) (lf 999906875724660804) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3195179) (lf 11543461932)) (node (node (lf 4228112411) (lf 1117021358502264928) (lf 4228112411) (lf 4228112411)) (lf 66526426767385) (lf 3506547) (lf 835674)) (node (node (lf 6862972516324592599178) (lf 891794099475218444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66527500738633) (lf 17046683655) (lf 1053967664244621352)) (node (node (lf 105015911211163) (lf 891802896910549024) (lf 105015911211163) (lf 105015911211163)) (lf 8523817079) (lf 94560953106456) (lf 5772050484)))) (node (node (node (node (lf 1597587) (lf 125351037239348) (lf 1597587) (lf 1597587)) (node (lf 140200551866527) (lf 1044943975939375136) (lf 140200551866527) (lf 140200551866527)) (lf 1040507) (lf 109956934729752)) (node (node (lf 1204243) (lf 6845808724) (lf 1204243) (lf 1204243)) (lf 14966972619) (lf 3440961) (lf 109963645616186)) (node (node (lf 105563922088080) (lf 828744803935240200) (lf 105563922088080) (lf 105563922088080)) (lf 139652943691934) (lf 3383707) (lf 864785690750451752)) (node (node (lf 12819226795) (lf 8191075026037589147668) (lf 12819226795) (lf 12819226795)) (lf 130857655943338) (lf 102263910350906) (lf 900814489111822380))) (node (node (node (lf 73735) (lf 102260353433658) (lf 73735) (lf 73735)) (node (lf 14161600707) (lf 972867685371740196) (lf 14161600707) (lf 14161600707)) (lf 3187075) (lf 139646433181720)) (node (node (lf 10000416900) (lf 136347495743572) (lf 10000416900) (lf 10000416900)) (lf 12544308436063486623812) (lf 3473755) (lf 128655746220096)) (node (node (lf 55528894275619) (lf 8560009900915381501960) (lf 55528894275619) (lf 55528894275619)) (lf 15772442819) (lf 9060532248) (lf 864793387331960872)) (node (node (lf 1466531) (lf 972886381096009748) (lf 1466531) (lf 1466531)) (lf 17114718415) (lf 9060434006) (lf 1053936877918961708))) (node (node (node (lf 221195) (lf 1026926274868363328) (lf 221195) (lf 221195)) (node (lf 113263053914246) (lf 118760544862296) (lf 113263053914246) (lf 113263053914246)) (lf 3162391) (lf 786472)) (node (node (lf 48930482233353) (lf 1053967664244621402) (lf 48930482233353) (lf 48930482233353)) (lf 66526426882121) (lf 3359083) (lf 835668)) (node (node (lf 57727112224777) (lf 8560145008904202862600) (lf 57727112224777) (lf 57727112224777)) (lf 127558718603460) (lf 704523) (lf 6443139112)) (node (node (lf 1107989974287270054) (lf 8781388851895389683734) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 2023651) (lf 12482723864) (lf 1026926274868150324))) (node (node (node (lf 1433739) (lf 109957605933128) (lf 1433739) (lf 1433739)) (node (lf 1044953874296242312) (lf 127556637229136) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3375413) (lf 128654404042796)) (node (node (lf 6375858207) (lf 9150639028225121796196) (lf 6375858207) (lf 6375858207)) (lf 16644776136) (lf 3408249) (lf 15301640288)) (node (node (lf 1417261) (lf 7969876222341210996748) (lf 1417261) (lf 1417261)) (lf 16712016101) (lf 105562176487464) (lf 139646433280040)) (node (node (lf 104466155389082) (lf 891803996422193184) (lf 104466155389082) (lf 104466155389082)) (lf 8523800663) (lf 6845431832) (lf 6845792308))))) (node (node (node (node (node (lf 1138821) (lf 6443155508) (lf 1138821) (lf 1138821)) (node (lf 69823350956079) (lf 972878685319921696) (lf 69823350956079) (lf 69823350956079)) (lf 2039929) (lf 94564442800152)) (node (node (lf 1695903) (lf 1053952271081750600) (lf 1695903) (lf 1695903)) (node (lf 1053955576127045770) (lf 8781650096957661364312) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3522869) (lf 13422362676)) (node (node (lf 12819095707) (lf 855774097408770084) (lf 12819095707) (lf 12819095707)) (lf 12765696389844703002650) (lf 3539321) (lf 15301656676)) (node (node (lf 95119165653132) (lf 675621313334919188) (lf 95119165653132) (lf 95119165653132)) (lf 1925227) (lf 94567060471852) (lf 94563771777068))) (node (node (node (lf 1409392645) (lf 1117018059967332404) (lf 1409392645) (lf 1409392645)) (node (lf 21475369022) (lf 8191102056431446442020) (lf 21475369022) (lf 21475369022)) (lf 208915397509228) (lf 6845792280)) (node (node (lf 12013707411) (lf 125351037190228) (lf 12013707411) (lf 12013707411)) (lf 1071978770998051014) (lf 3391829) (lf 125356808634426)) (node (node (lf 11208532131) (lf 8559964864919107715080) (lf 11208532131) (lf 11208532131)) (lf 53332287299617) (lf 9059893259) (lf 94564442800168)) (node (node (lf 1433773) (lf 8781388850795878055956) (lf 1433773) (lf 1433773)) (lf 1639370194860933164) (lf 105562176749632) (lf 1026915279752036396))) (node (node (node (lf 1368199) (lf 900825484362317888) (lf 1368199) (lf 1368199)) (node (lf 46734143692867) (lf 8560289139485441769508) (lf 46734143692867) (lf 46734143692867)) (lf 3514795) (lf 1053967664244621336)) (node (node (lf 10671546515) (lf 136347495645270) (lf 10671546515) (lf 10671546515)) (lf 12618104422856315822162) (lf 3440993) (lf 13422510152)) (node (node (lf 125905692565667) (lf 7969732104954111623176) (lf 125905692565667) (lf 125905692565667)) (lf 59930430971941) (lf 1138728) (lf 1116994970222805032)) (node (node (lf 1387172460461703204) (lf 999880487445594132) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1958121) (lf 139647037456470) (lf 1144008871808598060))) (node (node (node (lf 1400971) (lf 105559962157120) (lf 1400971) (lf 1400971)) (node (lf 48933166948361) (lf 7969876249829001691198) (lf 48933166948361) (lf 48933166948361)) (lf 3293467) (lf 17046683688)) (node (node (lf 86871821664394) (lf 1144050653250650202) (lf 86871821664394) (lf 86871821664394)) (lf 53332287332377) (lf 3285391) (lf 786518)) (node (node (lf 90068884478223274941366282) (lf 1044943974328762376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1908841) (lf 1138784) (lf 125351037157416)) (node (node (lf 16711688377) (lf 999907978994499606) (lf 16711688377) (lf 16711688377)) (lf 1728691) (lf 737304) (lf 109956934729780)))) (node (node (node (node (lf 1204359) (lf 139646433148980) (lf 1204359) (lf 1204359)) (node (lf 12953575611) (lf 891820489096855584) (lf 12953575611) (lf 12953575611)) (lf 1693419988130267224) (lf 5771788312)) (node (node (lf 2214731789) (lf 1117002666804510792) (lf 2214731789) (lf 2214731789)) (lf 1613965) (lf 3522875) (lf 786484)) (node (node (lf 14966841503) (lf 828743704423596040) (lf 14966841503) (lf 14966841503)) (lf 69825498701915) (lf 3391869) (lf 15704342630)) (node (node (lf 7449468967) (lf 6051252713483388846100) (lf 7449468967) (lf 7449468967)) (lf 109412288176133265261609002) (lf 125351036878859) (lf 1116987273641361452))) (node (node (node (lf 13221568645) (lf 1117021358502264884) (lf 13221568645) (lf 13221568645)) (node (lf 12953575585) (lf 1044936279626416164) (lf 12953575585) (lf 12953575585)) (lf 14093884496544902529086) (lf 6443155480)) (node (node (lf 14161240211) (lf 6845890644) (lf 14161240211) (lf 14161240211)) (lf 5839167571) (lf 3539285) (lf 139650460008506)) (node (node (lf 11476983971) (lf 6272613635771236352008) (lf 11476983971) (lf 11476983971)) (lf 1859683) (lf 9060024344) (lf 102258474123304)) (node (node (lf 1581201) (lf 972878684514615316) (lf 1581201) (lf 1581201)) (lf 69826438291503) (lf 109960223178824) (lf 1144008871808499756))) (node (node (node (lf 79790579942186610048679940) (lf 105559156752448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15369576645) (lf 7969876236634862157862) (lf 15369576645) (lf 15369576645)) (lf 3178765) (lf 426024)) (node (node (lf 48929945346069) (lf 136347495694422) (lf 48929945346069) (lf 48929945346069)) (lf 53332287348821) (lf 3375461) (lf 128656283091016)) (node (node (lf 125355399856260) (lf 7969741112153366380552) (lf 125355399856260) (lf 125355399856260)) (lf 107598678058756990325784612) (lf 1138740) (lf 109956800512040)) (node (node (lf 12819308723) (lf 720658409120333846) (lf 12819308723) (lf 12819308723)) (lf 974899) (lf 128651921014880) (lf 9371999926323713490988))) (node (node (node (lf 81605370723245044590002182) (lf 109956934828104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57729796874249) (lf 972886384317235268) (lf 57729796874249) (lf 57729796874249)) (lf 3309863) (lf 109962706092076)) (node (node (lf 2214846487) (lf 1144039658134208608) (lf 2214846487) (lf 2214846487)) (lf 66526963769417) (lf 3359091) (lf 17046683734)) (node (node (lf 129205167038635) (lf 8560262102494514708488) (lf 129205167038635) (lf 129205167038635)) (lf 66527500755017) (lf 15704342535) (lf 6845890600)) (node (node (lf 11585104751532957909034) (lf 6125057710773940551712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 958549) (lf 15704342552) (lf 109958008471604)))) (node (node (node (node (lf 1335435) (lf 128649974726708) (lf 1335435) (lf 1335435)) (node (lf 12819325103) (lf 108862389223456) (lf 12819325103) (lf 12819325103)) (lf 136905708339416) (lf 105559156588568)) (node (node (lf 1187981) (lf 1144024264971436104) (lf 1187981) (lf 1187981)) (lf 7449747535) (lf 3350935) (lf 16643981364)) (node (node (lf 105563922088080) (lf 8191020976244990836744) (lf 105563922088080) (lf 105563922088080)) (lf 17047478478) (lf 3506557) (lf 139653681234026)) (node (node (lf 1564847) (lf 891800697081954324) (lf 1564847) (lf 1564847)) (lf 131407411765419) (lf 900822189384204346) (lf 8412553061706957799468))) (node (node (node (lf 13221666949) (lf 8633941019886220738618) (lf 13221666949) (lf 13221666949)) (node (lf 14161584323) (lf 108862657658916) (lf 14161584323) (lf 14161584323)) (lf 140204243271870) (lf 6443188248)) (node (node (lf 46732801122309) (lf 125351171489876) (lf 46732801122309) (lf 46732801122309)) (lf 14161559698) (lf 3359067) (lf 12885639232)) (node (node (lf 15235113123) (lf 720650712538939400) (lf 15235113123) (lf 15235113123)) (lf 15772459235) (lf 9060433944) (lf 6845530152)) (node (node (lf 3557187619) (lf 891820488291549204) (lf 3557187619) (lf 3557187619)) (lf 17114718443) (lf 125351037141003) (lf 1144008871808516140))) (node (node (node (lf 109960827576454) (lf 1116998268757917760) (lf 109960827576454) (lf 109960827576454)) (node (lf 927851487757353094) (lf 8560289140584953397286) (lf 927851487757353094) (lf 927851487757353094)) (lf 3244303) (lf 688168)) (node (node (lf 18143619751945) (lf 128649974775898) (lf 18143619751945) (lf 18143619751945)) (lf 53332287348809) (lf 3506533) (lf 737364)) (node (node (lf 22542605918217) (lf 1044936277747367944) (lf 22542605918217) (lf 22542605918217)) (lf 128108474425509) (lf 688139) (lf 1117002666804314152)) (node (node (lf 12819259543) (lf 6125057705276382412822) (lf 12819259543) (lf 12819259543)) (lf 811059) (lf 327704) (lf 102261426962484))) (node (node (node (lf 1433745) (lf 1053952271081701448) (lf 1433745) (lf 1433745)) (node (lf 972888033719779464) (lf 8191327254005001420868) (lf 972888033719779464) (lf 972888033719779464)) (lf 3260715) (lf 11543511084)) (node (node (lf 6375596059) (lf 1144042956669141088) (lf 6375596059) (lf 6375596059)) (lf 16644776136) (lf 3539315) (lf 15704342618)) (node (node (lf 8633859947400709554314) (lf 891797398010150924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 66527500738601) (lf 17046757502) (lf 1117018059967332392)) (node (node (lf 102816351084699) (lf 7969732118148251156512) (lf 102816351084699) (lf 102816351084699)) (lf 8121147495) (lf 3489988632) (lf 6040485940)))) (node (node (node (node (lf 1597603) (lf 6845890612) (lf 1597603) (lf 1597603)) (node (lf 17114325167) (lf 1044923081460154400) (lf 17114325167) (lf 17114325167)) (lf 1007723) (lf 109957605818392)) (node (node (lf 1543675923) (lf 128649974693972) (lf 1543675923) (lf 1543675923)) (lf 16040714443) (lf 3522881) (lf 12482936890)) (node (node (lf 105563922088080) (lf 891795198718427144) (lf 105563922088080) (lf 105563922088080)) (lf 139652943691934) (lf 3408255) (lf 900814488306286632)) (node (node (lf 16040452267) (lf 8560009907512451268628) (lf 16040452267) (lf 16040452267)) (lf 129207784521898) (lf 1053944576715079738) (lf 900814489514475564))) (node (node (node (lf 188423) (lf 1026922976333479994) (lf 188423) (lf 188423)) (node (lf 15235342531) (lf 999889283538616356) (lf 15235342531) (lf 15235342531)) (lf 3195139) (lf 125351037239320)) (node (node (lf 10000416900) (lf 139646433280084) (lf 10000416900) (lf 10000416900)) (lf 12544308436063486623764) (lf 3490139) (lf 136352327729216)) (node (node (lf 29140078370853) (lf 6125057697579801018376) (lf 29140078370853) (lf 29140078370853)) (lf 15772442787) (lf 128651921014808) (lf 102260219002920)) (node (node (lf 1466515) (lf 999907978860281876) (lf 1466515) (lf 1466515)) (lf 17114718383) (lf 9060483158) (lf 1144008871808548908))) (node (node (node (lf 352267) (lf 105559962107968) (lf 352267) (lf 352267)) (node (lf 1646665) (lf 122059079745630) (lf 1646665) (lf 1646665)) (lf 3277079) (lf 15301640232)) (node (node (lf 10330573015638421438472) (lf 1117018059967332442) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 48934106505241) (lf 3391851) (lf 15704342612)) (node (node (lf 1333122667058085924) (lf 891820487486242824) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 127558718603428) (lf 1138774) (lf 6845792296)) (node (node (lf 1107989974287270038) (lf 7969741119849947774998) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 2023635) (lf 12885426200) (lf 105559961894964))) (node (node (node (lf 1695883) (lf 109958008586312) (lf 1695883) (lf 1695883)) (node (lf 1663051) (lf 999917877820375128) (lf 1663051) (lf 1663051)) (lf 3391797) (lf 136350985551916)) (node (node (lf 10805829787) (lf 9371999957110039068772) (lf 10805829787) (lf 10805829787)) (lf 16644776136) (lf 3424633) (lf 835680)) (node (node (lf 1351139264859291684) (lf 5903633724897170210836) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 15638241481) (lf 9060384808) (lf 837764092583641132)) (node (node (lf 102816283967642) (lf 747685504442744864) (lf 102816283967642) (lf 102816283967642)) (lf 7986798679) (lf 94561490010136) (lf 128649974677556))))) (node (node (node (node (node (lf 1204357) (lf 125351037157428) (lf 1204357) (lf 1204357)) (node (lf 69823350956063) (lf 999900283084193824) (lf 69823350956063) (lf 69823350956063)) (lf 13872496543863466164312) (lf 1026915279751708696)) (node (node (lf 1695919) (lf 1117002666804461640) (lf 1695919) (lf 1695919)) (lf 1663173) (lf 3359035) (lf 688180)) (node (node (lf 14966579355) (lf 1044925281758674980) (lf 14966579355) (lf 14966579355)) (lf 12765696388194831515674) (lf 3187075) (lf 128658162139236)) (node (node (lf 3154468903) (lf 7969669061156398088212) (lf 3154468903) (lf 3154468903)) (lf 61030211084363) (lf 5771788295) (lf 94564040212524))) (node (node (node (lf 4630683653) (lf 1144039658134208564) (lf 4630683653) (lf 4630683653)) (node (lf 175926223028256) (lf 855785095276511268) (lf 175926223028256) (lf 175926223028256)) (lf 2089087) (lf 128649974677528)) (node (node (lf 14161191059) (lf 128649974726740) (lf 14161191059) (lf 14161191059)) (lf 53331750412361) (lf 3424597) (lf 12483084346)) (node (node (lf 11476967587) (lf 5903651732698609958920) (lf 11476967587) (lf 11476967587)) (lf 1585320401457315920) (lf 1105944) (lf 1053936877918584872)) (node (node (lf 1581231) (lf 891803995616886804) (lf 1581231) (lf 1581231)) (lf 1957999) (lf 105562176798784) (lf 94564845781036))) (node (node (node (lf 1630343) (lf 900825485033406528) (lf 1630343) (lf 1630343)) (node (lf 55531042054213) (lf 108864000540710) (lf 55531042054213) (lf 55531042054213)) (lf 3383707) (lf 1144039658134208536)) (node (node (lf 86871553228934) (lf 125351037239382) (lf 86871553228934) (lf 86871553228934)) (lf 103367511432038939215151126) (lf 3490145) (lf 13422559304)) (node (node (lf 125905692565637) (lf 8191093033839028895752) (lf 125905692565637) (lf 125905692565637)) (lf 57731139018789) (lf 11543085063) (lf 900825483422728232)) (node (node (lf 1387172460461703188) (lf 8191327227616722354196) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1949928) (lf 139647037456474) (lf 9150611975841031946284))) (node (node (node (lf 1663115) (lf 1116998268757999680) (lf 1663115) (lf 1663115)) (node (lf 57729259970569) (lf 108864402489406) (lf 57729259970569) (lf 57729259970569)) (lf 3162407) (lf 11543150636)) (node (node (lf 102265185853578) (lf 125351171489888) (lf 102265185853578) (lf 102265185853578)) (lf 66526426865737) (lf 3309935) (lf 15301640278)) (node (node (lf 102816082665643) (lf 972852292208951304) (lf 102816082665643) (lf 102816082665643)) (lf 66527500755045) (lf 15301640203) (lf 6845808680)) (node (node (lf 16644571321) (lf 1044943975268286486) (lf 16644571321) (lf 16644571321)) (lf 135255098540210) (lf 786456) (lf 109957203165236)))) (node (node (node (node (lf 1335431) (lf 6443188276) (lf 1335431) (lf 1335431)) (node (lf 106115691405487) (lf 882793493264105504) (lf 106115691405487) (lf 106115691405487)) (lf 136905775456473) (lf 125351036878872)) (node (node (lf 5435957257) (lf 1026930673049174088) (lf 5435957257) (lf 5435957257)) (lf 13557596300) (lf 3244351) (lf 15301640244)) (node (node (lf 53330676293663) (lf 891794099206782984) (lf 53330676293663) (lf 53330676293663)) (lf 69825498701911) (lf 3416479) (lf 16643981414)) (node (node (lf 7449600047) (lf 6125039689778361270292) (lf 7449600047) (lf 7449600047)) (lf 109412288167125515646877738) (lf 136348502523956) (lf 1144008871808237612))) (node (node (node (lf 11074117765) (lf 1144042956669141044) (lf 11074117765) (lf 11074117765)) (node (lf 12953526433) (lf 855774094523088932) (lf 12953526433) (lf 12953526433)) (lf 14093884496544902398014) (lf 125351037157400)) (node (node (lf 1220629) (lf 128649974775892) (lf 1220629) (lf 1220629)) (lf 6107603027) (lf 3359063) (lf 109964048269376)) (node (node (lf 12013854883) (lf 828750301493461000) (lf 12013854883) (lf 12013854883)) (lf 6913040483) (lf 9060122648) (lf 105557411659816)) (node (node (lf 105564794618000) (lf 999900282278887444) (lf 105564794618000) (lf 105564794618000)) (lf 13503516619794991923246) (lf 109960223260744) (lf 94564040491052))) (node (node (node (lf 79791760605864921497911300) (lf 105559156768832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125907571875973) (lf 972886382303969318) (lf 125907571875973) (lf 125907571875973)) (lf 3244301) (lf 12482723880)) (node (node (lf 18143619768329) (lf 1144042956669141078) (lf 18143619768329) (lf 18143619768329)) (lf 48934106603593) (lf 3391845) (lf 136352864600136)) (node (node (lf 125355869642884) (lf 8191102041038283653128) (lf 125355869642884) (lf 125355869642884)) (lf 107598678076771388835266596) (lf 12483387450) (lf 109956934729768)) (node (node (lf 12819308711) (lf 7969714098252183502870) (lf 12819308711) (lf 12819308711)) (lf 1007699) (lf 136348502524000) (lf 102260353220660))) (node (node (node (lf 1187979) (lf 109957605916744) (lf 1187979) (lf 1187979)) (node (lf 57730333745161) (lf 1044943978355294276) (lf 57730333745161) (lf 57730333745161)) (lf 3408169) (lf 11543412780)) (node (node (lf 4228128799) (lf 128649974825056) (lf 4228128799) (lf 4228128799)) (lf 53332287234073) (lf 3391859) (lf 786522)) (node (node (lf 129205167055019) (lf 8781623031379431981064) (lf 129205167055019) (lf 129205167055019)) (lf 66527500754985) (lf 15704342539) (lf 128649974775848)) (node (node (lf 11585104751532957909018) (lf 828752502127362080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 958517) (lf 16643981336) (lf 1117002666804314164)))) (node (node (node (node (lf 1597579) (lf 136347495645236) (lf 1597579) (lf 1597579)) (node (lf 12819325087) (lf 972886381901316128) (lf 12819325087) (lf 12819325087)) (lf 136905708339384) (lf 1026926274868150296)) (node (node (lf 1187977) (lf 6443155540) (lf 1187977) (lf 1187977)) (lf 7449862223) (lf 3375425) (lf 17046683700)) (node (node (lf 10805821584) (lf 8559955857719852957704) (lf 10805821584) (lf 10805821584)) (lf 14966964382) (lf 3539325) (lf 139654620758136)) (node (node (lf 1958063) (lf 720657309608706068) (lf 1958063) (lf 1958063)) (lf 130857656139978) (lf 102263641784378) (lf 8633913990591875072044))) (node (node (node (lf 13221798021) (lf 900822186095870010) (lf 13221798021) (lf 13221798021)) (node (lf 15235326147) (lf 972886382169751588) (lf 15235326147) (lf 15235326147)) (lf 140204243140798) (lf 125351037190168)) (node (node (lf 10000416900) (lf 1117018059967332436) (lf 10000416900) (lf 10000416900)) (lf 48933972369429) (lf 3391835) (lf 125357211287616)) (node (node (lf 1351717) (lf 7969714090555602108424) (lf 1351717) (lf 1351717)) (lf 15369789635) (lf 9060483096) (lf 136347495333928)) (node (node (lf 3557187603) (lf 909835986312708116) (lf 3557187603) (lf 3557187603)) (lf 16040943823) (lf 136348502523988) (lf 94564443177004))) (node (node (node (lf 109960827576452) (lf 1144019866924793920) (lf 109960827576452) (lf 109960827576452)) (node (lf 109964519030918) (lf 972886382572404778) (lf 109964519030918) (lf 109964519030918)) (lf 3260687) (lf 704552)) (node (node (lf 48930482233365) (lf 136347495694426) (lf 48930482233365) (lf 48930482233365)) (lf 66526963769431) (lf 3408231) (lf 786516)) (node (node (lf 57727112241189) (lf 891817188951310344) (lf 57727112241189) (lf 57727112241189)) (lf 125909316706469) (lf 1138772) (lf 1144024264971190312)) (node (node (lf 16577454231) (lf 7969732112650693017622) (lf 16577454231) (lf 16577454231)) (lf 679987) (lf 11543085080) (lf 1053944574500094004))) (node (node (node (lf 1695889) (lf 1117002666804412488) (lf 1695889) (lf 1695889)) (node (lf 1044945627757707400) (lf 118760544075856) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3326251) (lf 125355869110316)) (node (node (lf 4228112407) (lf 1144050653250650208) (lf 4228112407) (lf 4228112407)) (lf 1777864) (lf 3252619) (lf 16643981402)) (node (node (lf 8633913991695816810634) (lf 891800696545083404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 57731139051561) (lf 9060122664) (lf 1144039658134208552)) (node (node (lf 104466155454634) (lf 8560027928508030550048) (lf 104466155454634) (lf 104466155454634)) (lf 8121147479) (lf 109955994943512) (lf 6443139124)))) (node (node (node (node (lf 7158066364012550996100) (lf 128649974775860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 17114325151) (lf 828753601907441700) (lf 17114325151) (lf 17114325151)) (lf 1007707) (lf 109958008471576)) (node (node (lf 1812111379) (lf 136347495612500) (lf 1812111379) (lf 1812111379)) (lf 14966972615) (lf 3547567) (lf 12482953274)) (node (node (lf 12886220944) (lf 675614716265152520) (lf 12886220944) (lf 12886220944)) (lf 53332690018385) (lf 3441023) (lf 94563637493800)) (node (node (lf 12819226791) (lf 7010501419716539875348) (lf 12819226791) (lf 12819226791)) (lf 7315742821) (lf 1116994971498381370) (lf 94563772039212))) (node (node (node (lf 319495) (lf 102261427224634) (lf 319495) (lf 319495)) (node (lf 14161633475) (lf 1044925280483409956) (lf 14161633475) (lf 14161633475)) (lf 3318163) (lf 6845890584)) (node (node (lf 1220740) (lf 1144050653250650196) (lf 1220740) (lf 1220740)) (lf 102762974708232082422267924) (lf 3318163) (lf 139650862661696)) (node (node (lf 55528357437477) (lf 828752500516749320) (lf 55528357437477) (lf 55528357437477)) (lf 1053967672365564066) (lf 136348502523928) (lf 102260353220648)) (node (node (lf 12550824099) (lf 1044943975134068756) (lf 12550824099) (lf 12550824099)) (lf 140203773485263) (lf 125353386082390) (lf 1026915279752134700))) (node (node (node (lf 614411) (lf 1053947873035239488) (lf 614411) (lf 614411)) (node (lf 48933703852101) (lf 999917876880851032) (lf 48933703852101) (lf 48933703852101)) (lf 3408153) (lf 835624)) (node (node (lf 1269787) (lf 1144039658134208602) (lf 1269787) (lf 1269787)) (lf 66526426882073) (lf 3441003) (lf 16643981396)) (node (node (lf 1333122667058069512) (lf 108860778610696) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 125909249589412) (lf 1106010) (lf 128649974677544)) (node (node (lf 1107986675349635222) (lf 108864000409622) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 2023603) (lf 13422362648) (lf 1053947873035026484))) (node (node (node (lf 1302663) (lf 1053952271081717832) (lf 1302663) (lf 1302663)) (node (lf 13893198019) (lf 1044953874094162008) (lf 13893198019) (lf 13893198019)) (lf 3424565) (lf 139649520484396)) (node (node (lf 12819112095) (lf 9372063010803357253738) (lf 12819112095) (lf 12819112095)) (lf 16644776136) (lf 3449251) (lf 15704342624)) (node (node (lf 11611234469) (lf 6124994653782087483412) (lf 11611234469) (lf 11611234469)) (lf 136904835899593) (lf 9060401192) (lf 864785690750517292)) (node (node (lf 855786745484361882) (lf 7969741125347505913888) (lf 855786745484361882) (lf 855786745484361882)) (lf 17114800375) (lf 900814488306286616) (lf 136347495596084))))))
set_option maxRecDepth 524288 in
private def p15500 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ba60cd822095cf0ce419b801e9577069458b4ab18402089a554c16d07312a8e57a8406953705b40fb4a95876a10d2546caf5159912862508a878972211627e8acc860f0abc183445b800e0522226c45b089909c604b802d04e1146e2018432847708f411d83e68a2f139c25c83028a2b0eec2194513866a0d6a287c3b5073501b614a806c8a1b06e40fe41a3821a068a0ebc3b7011107560eb81d507cd068e0d18aa2853f0a7c12c444f889e01a2284c1b303d9112624c8224846308c4105404f809e11243d7450786b2094a27fc4b309d913c6212849d044d08de11b823507cd078605080c683b307641ef81e081e700fc07944eb88362a52274c365156103b64228a86813b03b404e439188362b9a134c26b04d1013e01d804e809b00ec026438f883a0e421c6c41d071d0e2e20e838c869f10741c54303883e0c0a1a6c3eb069905961f5834e81c3016c0704151807e054202ec05d02c9038e02d80e280d3016403441c987de07220e3c3ef038d072e1f781ca857f0fb415f42c387da0b0a160c3ed05810af61f682bc838b0fbc0e2440987d21022215c41b085507b621081ec860f107c1834305883e0c120f7c42103dd10361f4840c85770fb415d442d883610b21a8c3eb06a10d261f5834886970fac1a544e789fe13c2258c4ff0961134627f84d08993143c286449f8a0e2c4224ec49f0939123624f848c890b127c24244c78992131a25ec4c9097912ce26484b28957132425544e189d6138226cc4eb09b1134e27584d289c7146c27144db8a36136a24ac49509d112fe25f84e6874b14241d244258a2e1092288c51508491436286842489eb144c21244f38a2210921ecc4f507b113b627983d889c713b41ec43a589c60e923d7c03f163113de1f78a9a8943107c581442f883610ba247c065157505e6032817882e701940b9417580ca05d20bbc06502ed01560208054818f010c06340538082014a23cc0631519039603180e484af011c12b4259808e096223ac239155111ae015831888c71204275847885572be43eb425b89420aaa105c04704b507ae23a846281e7062c07981eb15d2082c23584f7091d030e18787ae813b027406480c2834306840a9c04502a52c76020802b00a50146014804100a12ad60158ab480af00b402b4b1b893e127411448c391c6235418788c29633061c5744b1783560222228c1a307850a160338284855306741e1406d80da0aa42284b15853a0f0a589c42904152c46228806c961f042c0f144ef8a1e13bc1ec4aeb8402078a21ec03b02aa008c0264001800201b4575843c961b010c063810903b5065e0cb83c29617010c08580c6892303cc02d820901c2124425f84649613049c0a4445388a601b2583c197078d2c1657e822896070ac4185830495e70fa457944e584060892244c50f091111d62728474960306a40a44aff806602da04ac095030606ba035c061012a060c0354afd89fa126a57dc69315f317b405986dc95ef102457ac42509f6143c286447189d611c2205c3e9055e0bac20544c5898a0ca2579c3f308112bc628e84b78a1e12da27ec4ff09f9116622c806c95df12cc2648520894b143c2524aed87de06cc0e3442f87f60c3c2174a9b83660712220c4410849146628d851915c1137627b846a889713dc22544878a36121a239c3ef038a11f4204446987b2109454d84ec88cf0f6426e84cc88bb11a4284847288ab1154036445780da115c22e80c288b7141c22d44498892119a230c50908c10c7614d831c95d714242294aa780e606ba028c09300a101ae017806a8893141c22444dd8a3613b2236c067154d10fe21f846c829f14740a5c50f09b900260a58009029d039e03180e695d3048c0a84ae787e610b4572ca93080d2b8e023823104ad2b3e005801d0291111e2168519088e142e2858424952b0fcc54a4445810a0882098cacf090d04be097813107cd102e15e84ab081611142814ae187e62b4a563cac7090d11f627d84438a1e11f221dc4fd0886126c11242a9887612841544adf87fa0b1256ec40103ca106256dc12b003d2b66088822695af0e041e34ad5894a143c2614ad3883610ba568c519159f146c23d4aab838e11fe2128aab08fd2b361f4840a95030b5454044f189e20f62253c4ff094d2b2e1ff84348947128c25ac51b09692b2625a8ac78a3613e2562c38108292b0e16284a3095f146c2574ac183f207ec0df8174957f13fc23f41a7835a069c0444abd8032006c19f4abb826a06740ba4ab9864e131627e84ff09892ade094812703f92ad6020809700a12ace033829904720a12558c96104d2257a557c07300ee0c5a134c26912c90956023825488bb139422e4aad884a1344555c4ff0a2104ae094812b07cd2aa6023829904a92a9e14d8284954b0f1c0cb8aa385460222550c0a70569047e02080508233047c0398118953f020c08d43198082025c0294271808209c402943158632021418a4a89884a0894286850f09311106288844308fe143422084fb15112a7621284b51537146c2854a9987d210241a584fb099f143c2674a9782fa109423c84eb0a252a56204842d152713e4548c51b0a312a3e1f483f705be102a546c0ad01c92a2e1f48a8988160f340e24847883e0c2c1588302908b211416b82db108d211642282ed10a12a1e42a886705aa212a203c3e9080d) (q (ReplayFast.packedGroup 6 0x11c020890f04da26fc0c68043130603e4149808f0072017c12d4121824205420c6c045008e269c0c683c51381017e023805900be25cc14489b693ff12140e549fd87ee2b3223ec40908fa071a137c9fd14da09bc53749fd84ca099c53f49dd8a322bca24fc3ff0829096e24f825a93af100c4fe432b92460caa4eacb6115d9169e1e681c68afb15f4135826d14fd15f653b826f14f50cae0238041121e0cac29b804b0b010cae195800f0b4e15f40238a76927b110c0e545078022000c283457d8afa09ac12e800f010201fc17e83171279260602380431396032c4ca495187e610aa2bec00f0afa169e17682d50b8115f60238041065625822bdc20315c1154e1d08af48a87110c0e2452d828213da195c25d001e0bf215fc07f00e204742bb400f80fe01c40078553057e04742098047008a291c4a8852d06f62e2c51442bf8af6149c19585430196033c03f855300e2047400782cb008e0104006800305ee09dc12185a7057e02ec510857c857f0ab415f8967894a130c19445a7801a000c05d8a210b010cae2a185270af6032c067832b001e0b2c02380410b5a16f413b85b104860ca456a82c28af7150c03f855300e2149c08e80470086272c0228043001a000c06a80bb131625fc0ac8b8e8a87149c0218041001a000c2bd80bb0a8515ee03f855300e204744c08527008e01040068003019202ec487432b8aa6149c195807f00e20474023857b0b4e2e3c4b389808b4f01fc038811d0096260408885a70b95260602380411265169e0238041130115ee02380410af6169c025898186e225924b3c26d14350d461d18350929b0ab456f45bf808e16fc13189b48b7f011c020890e8aef010c02089808aa7003c29c8413170e020403f831b14b9150e2a989088a7310040f28416845702cc161400f8a8624f45cb8b950a721054007822b078a2b2a007c07f00e2011c0228003001e04744a685bf149e15dc296494d808e01044b0493d808e29f22dfc0470086278c0678a168aff0ab415d457786f605540a68a368a87011c0208531070209e2265cb5f03890cae5ce8543065616fc2654539810201fc18d44cb972a01044b3852d0006003c2658155082a2e2451d44cb966614e2195cb9d172a150c599893d00fe01c408e8b9d172a150c0208003001e05342bf85bf129a259c022804302aa16042bd8577171e0cac4e784c30996032c221849d038e089c0d88aea929b010c02089d7128a033c4fa45bf972a2b14298457f8006003c0a6894d0b7e15fc16c85810b1605042e4494d808a010c020894d13ba033c4ff493d83ca2e6229cc52f0a5a0114001800f029a14e40a08a228b7f01140218041127915fe001800f029a011402180410a6615fc2c485bf028224f649e80d313a914c62988b9f0b7a0bbc2d64b9f85b20b742d745318a6e14c416a8532972b020403f8b94973b011c53c4b9b808e01044b14b998a8629745cbc08100fe10645cac3ff06352e4e4a980d11235260649c8981121a010c0208b918192246a4c0c0431272010449749399272033c06a89809273264c06589c8923f247c06489109247003400180ba922b010c02089231272032448a4b8f8b0204442bd4b3b80fe01c408b44c19676130252ec04714b9296611289df893a148a4c2c0cf01aa26122a1ca59082607942a189df0aa2158e29381110ac5277e03f8071023a277a510c045008226744c78159121528762568aec93fb011402182190372078a4efc045008224d44fe81591439250e51081591285254602380430082277c4a880cf140529660238a58971b05544b44a29808e01044a8815514512e2e001800f029913fe1fe84ff15bd2e261bd814c970f0114021821303b12e160598b36970705e40dc81f88127040c06340298052024a5c0c2a104a92dfe042807702392df62018434962703ec0c78b1296f700f407c845888ef09041f340938126014a1d7c05d08ee12541d74b7989ea13841a744bb89c212ea5bbc4db08f52dd606381e296e71a3c2f480b30db1154e2a480b30aa52dc61fa840696df091c1a4c33106912db62018213086d2dae1f98406849f0c3418142498492093c00f447f87de11fa2cec06700ca0ea41cd859c86a304fc1a84b698702105a5a1cb43065113b627684ab05752d9e126835a96cb0e9c100843496c7071c5b0c4850a0a2b325afc4d3090111fe23f84f696bb13ec22184f696b70cc41a54b5985ca2d5e15782bc96ab14ac2a680b30aad2d4e15682d305792d4615e8b4f838e12b624284ac969b001400a81489697018403281849693001400a814c968f019c032850e9623139c28f4199962213ca096c199025a054a092c193024904ce099813507cd049609281528133026411781ae94272d1c18f832514252d1e53a832314212d161508258951706440bf812702e5126e24c849b088613f454545198a3213e20b2c33102c92bc65788304832b06540d74b43898e1442230c46101c12d0655f849a967f083459ec1b903ed2cee548842a96730cbc1a54b37855a0b3415e40bf86ea101a05cc0bf000e02e259ac201085d2cce1bd84149663134426f4b2f89561442596c30d06512cae1be835a965313d4270838c964f05b40fe4b25866a0e5a591c20103f12c8619c801e963f10ac58cc3a7078d2c5e02d805f060e0abc25c8b11894e0af2581c3f31599) (ReplayFast.packedGroup 6 0xb8c54382e08c3727cc28f45bf95a210b22d3c09303b916761718a8c8a2b106c4e244bb89f6102225cc8ff11c2106c1c744a3899213cc27d8abf0b4e102221ec50b096a0c0c1eec31311950e4659782c0871f2a74170438d89760b82148c313150503ee05985f081db0b9430d403f9566058413e81a90552021413f829d05160a1c1e3817f06ca00fc07d8291067e0d7c1be832d07c60bd41c680ed07221c0c1c788b1114621bc456889707520c4c16d83dc871f215c1f98af309f613e4282814b095e12744fd838f044a23244458429055a0b3c1624391872210f4440886305ae0bb4436443d887a2dac27d84b7029627ec37988470dd110f638786cf12ee1baa1c8c6e111021fba076c0ed087a219c434885910a20e44432443d901610f45b584fb096e052c4fd885d108e214a21ec84b10d625dc42a438d89d208040fc80e50146079c57c89ab0e290cfe1f7833f12e61b641f789730df61c2c378825b0e110cfe36e86ff0e2a1bd4157824f097213f4579871285230d94148833f06be0df41f183db045a0bd41c688010fee1fec3f189770fe50e361c6880f1046201441087e9103a0b3c1c8c31314290e361c8820103f2039405481e2867f1ffc4dc881b12e62044413825b10490b86157824e85231ff440a881f105a20bc12dc2af049e0fcc50940fb8806145201fc365010a01dc08d829d052205a4559816104fa0e041bd833f025a10f404683ef007e25cc36c816107de25cc12d840f082603ec2df425b84b6222446388d311ce20a4476425b8d920b8438586e703e30c3c53e403f8dba0bdc01f40fb83e20f9c0ef80ab056900fe0b086ff007e07c420083e715420c9201fc87f007e1b3412388db11fa0c3453e408d93720fb434987eb071a1a3a01fca6514ea29344bd8a1114e203ec0c5803f011a0c8c12d443d87fe14521c6c39f06620e342ce4269887a09a215dc2af060e128c15d47eb92e61faa431c877117625dc44f4857911a235c46688f110530b3c18983a915091fbe3f7840d09f612dc37688470df11fbe47287ef11a1202e42b88630fdf0c2c53e4407840227721c8c96d0d2e0e443f7880b12ee20a21c8c3f3080e0e4427d83a9096e20244238812942b0ea41ee44e98e2a13a446a88f311960c4c4ee491d81661772274c7131452277218fc30d13b90aa6033828500220aa455d8217063d0c9657c84e914761bfa18fc16902ce2e0a154c285003608cc120823f04fa037c0fa80e501fa05fc1af88af017f02fc1f7835f02c20f9c48e8325123a0fc41f7801b001602f40b0840312e61bec18f82a9078d0c7e18f83650de21c241838ac9080d247636e83f10e261c1c3308375142902fe00d800b017a08cc120823f04fa0f9c1f8868b0d0e1a3434a868f0c9a0c1c18f8ac9017d22be1428241047e21d620083e689d30fbc57c88af10ea2472227c3ef13061bfc225897309d2113c3174983930628ec2f585df0bc62be44bb85f094770c7c48e4a29861a1bd2511c6870d1a260c2ec4a1b8016053250ac6f50e260c1c509cac90811283e3ff89b193621a4a40dc97310350e36598838c89bf137c4fd4a0d8a322b324fdc33307520e3a4d8c9730d1d21fe17082cd10fd26be1be824d04ed26ae4d589b1085226ba4f9c4fd15e5137e27384de8fff0fa41f687fe938f03f404449c5899213ec579444b88961874167862c938702cc2f349c18836132427d8b6a85870b0c4dfc4ad039526e63fc87fd113b0fac4b94325883a0c9436c487590ea1074192889905aa21c243ac87505aa22724cac99509d217823f2c2e1059a1f924dbc1110bb126d61ff8436934f028c05e488185c20b8c16688808c370b84166861a932b112c31482d70c41260e17284e89303049c0a6497787522a023ebc7f90ffa1f5c1f5832492e71074192c39f064924764cc89c30646271a192c33116510c8657a840c863f0b2c190831f064a284c15c899a864324745398321141d1f5e210841d0fad25b617082e30fdd25a620d841d105d247615c89c50642265a2cec39f16dd13ae1d3859c80d30fa42754025804a01a20b2c39f02c9024e0548092813b00f404e448f820e11e21c9c393091d246e1518911833a0222323c3df03ed16fe0dc81da8b6302cc5a9457d84262df2298c36b027e0e8c59c451b899e11ba283c019000e0532274c93912a5113e3238b730c6e0c4c4e3444b9272246c49c80d1125d10f62be84e884d315f44b4826912d90f761f98ae508550cae28d822085270a4c1958667028219da195c13d027e1a3a149c64b0cba050c326422d87b60f84097818d8326054a0a8c2d305b20b7c4584115822a16cc16b85b0822b0b8c16885bc81f30abc15d408b88562a4c566405f82920d7a026c00f0a7d00e61ee83e503c5008601c8021009a01fc038822d02350136021804503b100e6010822f01f1008602f8039022a0084023828d02a10086023802112ee022c227804712ee022c02289fb015e2604010825d0896013421e815913e6286c2838151941a098c50a411580be00e406a852680d3023403440f980fe01c408a405f807201040238043123a0974298896105fa003c4af805f167624ca02fc0c9064614da01cc05f0072248c02085bf122102de05b899480bf017c1318047124626e202fc039008e248c4da40398656011c49189b900720c8c59d89948073))) (q (q (ReplayFast.packedGroup 6 0xc1e1f7830707de107402f827d00220d1c1d087e10a16136c1a78325864a22b21a3c7a30f4e1e8418680f50a3a12dc423879e860f107402f8ab3116600443d683a1099213ec45e83f5068e1024126836d10f1014e02f82e100a60c1a1a4cab916d5014e1cf83ef083a09f402988a91162144425e8847113d07fe0dc81fe80a71b5413e839f07de107402984f309fa0d24459875b15e50d261f784f309fa0e9c1a4844b15e50d261f78511097a211c450434789e613f4546840905960bb41b2827310f10c9616b889a860f017c170841d117222dc4558307074200443d2430787e613bc05f42e180be1a1a0a7c34f029e03d207ec01101f9017e0f9805e8573050c0a0871a81fb084421c80fd053a0ef440d828482cb2ab41a4405f82ca017c00881c280bf017c13e80110e2a106c1f686ff0dea19ec38382e107462a7212dc0b30579059602f827d002205940058285053a0f1c37f86f50e2a1c4c1b2825a82cb09f415c8307064a1f2c47d88f307460592192c2af08360fb43f488e90f820e8c21e430788360fb43dd88db11c223541d18324857323f41f688e3105e1f3447f88f5083e0e8c0a182e308810ade242881e82cb0fb43f484b880bf017c00881650387002c142829d09d1059613e82b7073e0ae40b281c30ffa0f1a0e1c331073e0fb41b28293094e0d2c2668815038505961f6816506ca2c6402942b98d1a1a5c345838d0c8d0ade20e83ed0df61c2c37888010ced070e33987ff0de1059638587ff0cfd017e1f6827d00be00440058285053a0f1c1b2837d02ca070c33e87011102159a0e1c37d07da070c3f486750d8e0b9c2b341c387da1bbc33982e30acd059620e83ed0cfe1c5c2a9859c81eb0ea41fc842a81c304fc54c405f802209f407080f5038610741f6805f10160e7c28584b505c21c0202fc2af083a0fb41f987e900be0e7c198834709e61f8423482b909a2059202fc7bf0742017c3f041c38dee10741f683f3060e0e7c198834709e61f8415b84d109ce0ae40b2c1c302c90c1e3dc88d307420b8c3f040f581ea1e2420e83ed060e0e3c41043078fd21a3207ac789083a0fb44078325102d038613e869710521c5c157841d07da07a4385839f00a622741a384f30a16062405884fd096a0c0c183829701ea038423284bf05220eca414c41d07da236447288df0f7a0b8c1cf81430881207e1e681c4903b05840c2481b803a05d240ac4b505c1202e20e83ed11d61f1c46e880187420e3a3ffc14300b50d1e20e83ed068d1ff65838b148e57050439547f7861e10aa3f7c4d906c51e261cf83a10f111fae1b0835d04a22c82207c7a5081e1e9a3adc3750eb51f8620d83f3017d159e20d83a109ea159c1b289c10e1d12ce25983fb055a0c3c16247dd86f6100417b84148faf0b44173887a8c8f0d3c34844a786620e7c1b2834b0dfa133426d834e868f0e7c2798abf09fa129c0e581c707ae0f3416083470811113e22787e08b6b0ffc219429187ea0a422cec7110e060b8c5b84477847e11da2c6c9ff084915be27a856789c20d3a274c37b078d017e16882e3118d002e00e800b00bd11e60438077035d0d3e19983a9069d08ce0dc820d03f1017e120823300bd113e1d487dc88970d941e3440f8752014a19fc20104490c961f9859c8553050459c429186ce10220fac483090a12ac21283cf058107ce10c8127880610da05fc3ef151900fe1878967166d004601f80bf007e06a40938287051606140a38b3d040205140d580111566019c55d81f3023609fc1e3801f06ca0dec1be8355038211ac0fe8479134e02a41f3821903a60bd451184e903ea265438188ad11460a4444b41f585ea260c4e1844b135907ce033829d1575049e01f828b030a141c0938169010a04141428ab7143505a6072850c824f07dc0fd81bf0fae053207ec647086d02fe0dc808d842e07da02dc41d06620e7c02ccaad0695014e20e8331073e2de201fc053024e00fc13e81610ade016402d83ef12e616d202dc3ed12e6159a02cc89d0b19014e02c81f303ea014c14382a9010a0394054817f06be04b41ed81e280a7014c02ccab3007e016c02c828b12e9014e3f587d7134e06a407e81f303ea00fc0b0827d050e02fc00d80ad01520a1414e8439078e0d94029833f141d014e1b2801b050a0a74559827d07022af402983e7011a103c208844f064a22742da40bf835203f43eb81f5002205a401f805b00ce039400f808502fe22bc120823f050e09f405f47eb80e61faa3b8c37906da1dc2148c3a9052103f607e811b0fd7039403b801b05091f5e003800b01ca0214142419b89160fcc42240118022066a386cb05159913be16b8898881702cc20544df8036002c05d419b81020a1201fc03f03361f5a195c41d06660fd427784ba826304c4284419b87de058413e8127065625cc36c812703360cac13e816107de25cc37882af0e161a940d98705083a0ccc1fc84de86571b74093819b0dea058419587070e261c5435487eb06ce1c323f5c1a90d76119e1018af3158e1422195c2af083e0fbc19583650702198436687070e2a1aa43868141048e06cc19783f908ce0d32195c7eb078d066e3f58439033605e400e8285010a06a419547eb853a06743f547d7807e1f5c093c19102f204d4093828706bd1f5e0b0827d0fae0fb44d847eb82f2007414247e987e6) (ReplayFast.packedGroup 6 0x1fc0608405008a00343df82010989032606080bb07e2100c2d5854102221c32060c3f10176138c29785810806166406085c50b8e15041588a8f094213ec27c850301be110c25784c7058e0ca4064823315da1682060c5990b0214bc05d84e30ab214d43df808b031e088c1f8855f151e140c26384f9095e13ec22182b109420ca416380c101922bb424845358a6a14ec1f883db159a022c27d83a7075212dc29e88470b4b09f41cb4599822a138a2c0c0bb08061602297c4030a5d162e15682c48a5f02ec2c4808100fe011c02180410636164c18789e512c614bc52e80cf045e28622bbc1170aed161605d85818fae0c3c18685ba8a6f1504187853289c710042b844bb8ba60c3c2e0424185c609020a5c0cb019224ea070c4210366138a05dc58100fe01c40228043001a000c07085cf004216bc1c085390b1614dc08e85b3017602cc51084bb029625fa25dc0470082033c487414b808601044c58159121103862e5861b097603842c285a5078a0fd42048505093a13ec0a580210b5e0df42e4885d0ba216642de814e8b3301a410082030b3206e40fb816102da0cc42e645bd840216f42cc820316fa17422dec9d7037217440fb83a902da17322c2c1a901c3172c01085af09760df42e4832f07ea186c2c283a301c112ee2e583f50c3616f425d485d867e2df22dec5bd080a219c42e886490cf00842d78047008209da432c4a5048615fc2d9486389f612942bf485d822a16de2db82cd0b9d0cc61cf833088af00f422b402b80562b6a323c5b10366191a3d3c7a70fc921664d689530196278228cc51916d5215e1d48a6284df09bc4b0485583a60f9a429c8cf11ea0c2c4714851867205141ae407580ea2a7a425c18506be069419c833502f121260c281a502f116fe10185bf09ed05f60b1817c908b0dbc424482f86de21f2416c939125e2e44486438b82c61f8c5bb838a83df06cc0f7482980c601940fe475784061d5a40fc10d03f1206e0f38a6083df080c0f7407b80de01ec0d7477b86f20db43bd41ed82c607b218cc02d06311f1619a835d0f8a088601b835a8107020c5534195844206520a4c3c5164904a61f181290291116e00c845a90330fa44e0480d901a266448980cf130d20561d8849509252036405892101aa273a405c0c9019624da400cb0d03bd1ffe1a388c5061e235a3fec19f02a51f9610182268eaf08945a084f6896b22541b7875680bf017c25a415d827a05723f1c13d09ed088603a807304411f861ce83b902e51f1619a839d16120d723dec1bb0fc10cae1f4832a8f6b1f143de830b0f691f860de801e81170fcc04547df949228ac0aa8952889f113c3ef47d78ba2171c18585c48f9b1f943f982d50fc518b61b687308c3318ac31a83130c5903b607686188c7718ec1858632814f00d405d40a5814a029c1f340ab8156078a01fc0b3007d1e7e0de81da826313dc10181308c3716041b785ca8c072d7457944c583ce131207ec40915e603f2300c61b12a110ae21582d105d6180a215c79f05be1802207c143081d0c161fd8305085510b64ef842c8f970fec18982b115e210aa1d9c3b306951ec618987b080370c4c00d430595de0b1a00dc4fb09f212dc548801b06091efe1f98a0c89430b5c25047ad87460e7c3e547ab87f60ac41898af115a51e964da87a5062d1cae0a1872b0f1d1306260832881870c34061462b861a0c3c315433186620e2a0b2c41d02c917d609f85f48997132c5ad47a79682071a3d2cacb054626d223bc29b062d0a7614e847705091e8e0888ab08ebb0c2455889b48e2f2ad413b405b87d6016a323c0b3169d05261ad803702911866323886d05b2186230ec71710f60b4c30e44a187ee12823adc0c9065118a6264851d0c511c6e0888b1b08491c5e16782e90c59191e16a82ef0c4118a61fd830f163d16760598b4f16b115be0e781f68acf006400e82b4833b08440ce455381662d621ddc3bb078d144618484368a172ae4566443d883a10f2277c4ef06da0dbc3a644ef90e60de43ae44db89b6220402f862902a2227a26dc4ef0fae136a277c89711620b6c43744db911a0b3c46644cd816626b2262c0c703b112fe25f88190616203225fc30f061a200a25ec2f105ae1832190c3e9064107ee0fc81fb00ca06fa25cc06300ca07ea25ac4b505be0bcc43d44b58c3a0b6c31641bf837e070400f419d83f607e403283df033906461f78aaa82eb06440ba419d84222b040fd819d08690e4e0fb839307cd129e108843688d30fcc5b1446594b210b2225c20d03722dd2220c13d038904ae0958148887b106c20f88e2887706e410c81f8887306e410c81f6807f0b3401f440f95e60f0e54c84fb07aa150a1d9c3cd09950e3e38383a30cf5065e0cb83c6871b0c3407a434f82860504394434786260c3446642e187d22a8a120c4c51599070e1f980fd87ea1c4202fc2ed05e2177a029c39f074219da00dcae101be2c8a008c05f0dba014c00881c30022017c170824101fa09f400d83c706ca0fbc1a3834f0742103a120c01100a611e4142823f0482083a1a7c3ef083a0d1c2b783ef116a1ffc3d3434787de22e43ff87ac841f06e443a401b853a0a1400d83c30106083c0ce80e503f50c1e1d084c880a707cc029414f88761022029c05f05c2014c13e8307115222fc45888bb061a00440a783a10f55)) (q (ReplayFast.packedGroup 6 0x2d5a15fc2bf0bdd15964ce814b13a5158e0d985578282132a1c4c38900b907be08c85630aae0e7c0f785e88aaf02e4349855715f226620f7c0b916e6266408886b68337066c0f7453d8a7a2c0a2b1c6fb073e1bfa0cfc1e7033d157e2ab86fe895b1abc08886c6839312b40e4455d84061efa162c2b106260b122acc7ff11c912ce16784b2864b06f4192423f87f61fda0bec3a102f901061ba823e8057010401544ed87da13b2265c39f099507d61f681f4819b0334405437386e61dc2150c397073a0a84488425f87d20fbc40b40f181e21564132825f12bd1566535826b12b903c60788a6c89770f6c1f184ba8aaf17b408886ba84f3054c092c12506720d72118c27b046209e22a8c9df15a5153e201843b037208642d3451587d2145229ecafd0fc91466197836906c503c629e8a7681df03c407785188a9b0fac1f6887083bb093459540ed81da1874437862305ba225a0cfc1dd03be067c097419987da066227ac3e915ed0d2e1f784f5084a134c242834a87670e8c0a184cf08860d2e1d9834a8a930bb4581454585ae27f22a1c203085d0f6605986b086930cbc1fe83d8854f0bb4153831106911316126836084a70d9c1fa8472806b00d426f8252850b0a1414744c1876a15f225dc23b04ad02de05b811914090ee618684c085130e74144818485e31ffc47b42e182820bc40e5415b85c60b820acc141036611ca0abc3b902ae13140ac8323128505665128159128d055e25d815b02ae253c191894a87730ee44fb8a45064628fa1dcc3b90a860554500832314a9150e49d832312e10ee65c68a50864b08cc59f820d015204b40f141d78772075a178cb5f069905460a8854305d60bc444b42c7858e0c922a1c151119a0544172889e8a83041c23b41a183420e6229fc96b12de10a44ac453d84c62582071c4010b4d034e07180d280370ac400d453b82da0e720edc3e307b6076a29bcab3051d14d626d89ac825f04bc0a94533866a0d7a099c13302f10ebe0c483ae83f70a6c0fd42f385e60bb4311452f8bc2179c17185ee81a7281449780d31391036e06980d901b625f2295c5d70cde02cc33345278bb205042ea45258542082a288c511145a292c0aa89548a2314440ac8157127d144650f815b129114362f586db01661a42272c0fb0d2d127e24f85d489c712ec262c9ed02b224a225dc15b02ae24aa24fc65b02221942248c72f05721d22234c09700a9115e24e84e480cf06cc2ce406180ce0184126828e801f003c03e8017041510b60d987a6801f003c2a2842d0a9a056c27b8483095614ac2b2855d170a155a216c44d0a9d003e216806f089a115c2a68b550aca155c007855c88af166c2bc8371135e1652226c06500c61432216c42d00df01bc002811e8897019c032839c885b001400a814d128215342b481410a89103e101842d0fc908b6096822d07310fc614083968797150c1ea834c8787050433143b387aa071204ec3a301390c9e0b68b3e82cb0e7c0b2431b810a2a92163c2e305d618fa15fc6df01661a52159c6190c76190a11fc1410c0508e61da83c683f708fc142409d828602720f8c107103d05de1f983a3081d05ce1868950826b1e543be81410e31045e2bf82ad158504563ba873702861ca2075c13d027e2092071cb9301b6033c4f040c98dfa17ac08886b881831b44363830d0d8902ee14c8239041502de35f8703022217c204fc297052a0c9a04ec09d07960eca04ec3c3081102065888ad280ff127c16584c9168612643ae407185a2218c5814043808607ec054801e809b027c07580e2808f05dc0b98135072d0096012844d0139011619a839880430ed41cc400f95da12b459b400d84021442001c00300fe020418b4003801e2db429380bb000604442a8400380e201fc08e8527008e01040068003004224cc06580b6804301c403f811d008e010c4e5400f8a9215ac0608021001e013405d808100fe0c6c2ba82cb13fa13e42578a9109f6110c1fb8047008a010c187842f011608040c783ab03c606c45cd89e5058a03dc1598a79011e032406581c68193149422b404d801e008416580c10b12013405780c90b8a0fcc03f8045001a275422585968193171405d82cb008a010c2d1853308d22c0c0d8850503c612743d1404d810201fc18d858500fe01c408a8532801f156405d804d0b1e164c187800e809b248c0268021010201fc18d80bb00e2032425d8115822e010c48a81151336033c4c44115819603544e840c980fe02ec038800f061e032408e85ab057e04442098583144202cc2dc40c980fe01c40f28576809b07c405d4021810201fc18d80c10176010c020892300420134064811503e314fc29b800e822b0b6442c40c988321702026c0430082013429982f110b10136021804105ae216429b8a5e8043020403f831b0176011c064802103e20084491807f00e2010c0208533022e2032010c115017603241638021061e0b640264021804203042d68ac50b810b1e0648923010201fc18d80c1058e17040108ac50b590b1e05d804700860c3c0078b9b13d226f4065853e8193248c2c985c5017601fc03880430082150416c880d023a07942e989fd09f612945c285b8818310040608115018216dc2e040c1880215c406082c70b46030416380c901760c3c20185aa858f158c1f8870c8227044c11440c98192) (ReplayFast.packedGroup 6 0xd0415c401d803a286a1dec3bd07e10e761d1839c89730fac1d18143152d0b6e16d8278870710141c1445d82821982127c17308ba093a251c30f0dc511f613e824e87ef08641fb433b8a2a139425183c907a211f20dec0b30b5903160de80c485070cec141449b883e145a109c41f09fd01ae109806a88eb14ac1d18b7288db061c2bd4003955e000a1a6c1b9069911761d385a4888b0d341e9854e886f0ab40704421810e11121fbc3b516f9076659f8233025a024c0ec43d98f3e2c2c0ec428982da0a221a6c34d03f10f4e096856e81f30b9c07c40c5880603121e0c21f0b69031610f80c503c501763d7845d00b90efe23a8b8107350ef61e083bf01110e4e1c986d305621b521cec13f00b10e4e15782ad0dc504961be8124871f261448f438985fe136c406414b8712052c48b40d592b6282c06a89b2808f11d4023801d06760e3a02cc3eb00b1011e12a8b8108ea021c023438f8fc20e5a141c28307390a6e14d839a85e31ffc1788559061623421c4c56501aa033c4c5437588ea2e04592414b829624921b7c33906bd077e3fe81de85830f4c160436d87420c8218ec10706390d5e0a2835e867b11b40084331923a0f64309431b86fa131215cc2b9092204fc3bf415b8742056a168c217072503861f780e0858b0cc419e418983120e2213cc3fb058909ce03b827281430cdc05040e383ca038a040c41b010105661ba81588327064c13c40438972010a15ac42108fd09ce03e831a84df157c1cf82698d6e17a408886fa833f26dc34641098216042421b412587761314126819f03b9014e029838e81cb041c07240ab87ee0fd440440a184960d6a035c4030b122db202fc5a100d6093405085a100be15c409280aa80d7168402f806b014102ae007805f0b4209cc09b8403080a0d940358357006e2b8c12585b307ce02ac100846b05ea09a424d826e8157100c15a8019031a02aa035c59906ca0d6c19b83bb00d504962cc84030afa084c5b6800f06ca0b4401b824b035216cc092845b0b110b461b2835b033f0cdc03540a18b420d942628571080a0bd42d0805f05a20d9413984ef06ba16ec0cf80a106de079c266419f880a017c2d08339031a0f8c1f0819e85a30d94007835d067206341f184030afa084c5b681e30b1203140d3419f880614bc0cf406b80d60a1210ec21d077a2df2118c2f9046109ee19a81dc84e713bc139859505a220ba139c37906da0b6c3b341a1825a068202fc05f0b4210141b2824d0a260be413d827300a214da292c525078d12d64d7802f01760a3a137c8450e8d04a61f1812880bf017c2dc840504de079c2de440b92a626b406a8a0486df102c1b783790c3d102e2fb836d0bf509be25a83650b4216e402f826f15c60c641e38269074e0304045426f80be0d841ad851308d60ce425d826f16022c0c27d841b07d2051c264840b07421b32092c125160116f608c80b9135a2814286836f093d16ee00783650b5f0d8412585ae825304a41ae44b58ef612d2052cabd0149115e22b85048b430dcc32e836f0e090dce202858486630dcc2d0837306621d42023c047073516e620282fc87bb0f7446145b5843a022210ac215042e02222d3c1b90b4e07e22cac74f05a21d32285c7890d250bae1f9830d0a150b7e175860b05be1fca175c2d105d618322becb6d054615f224dc49b0449111e20d844688170fcc3c085ff0f36102c3ce44d1826e2072247c0bf0da10e4e0dc810703f10d3604981e286930e8c38d433186de223a0b1c163066107060e08730864b132400641c182861c7205fc349017e084420181b9167e2db4192812d0b11039624780e503820e4a10dcb5f069902fe05f83490a9a1b2410d85ab0b3613cc26886850ca60504365836b1671086e1ff83b50a1e2a542da821b08f20c5a001c0030b29018e00180628493000c124456b800615aa150c0030541075e00181d68b6f000c573431b80060c6a2d9c0030f7906fe00181be8b5f000c3f5454180062aea0d1c0030345069e00181a68113000c044401f8006007a05fc3490d921b0c26d86cf07ee02fc1d1839f0d9a19b4287c3b5155205b41f183db0a1e07f42a08432817f166c05f86848b5b26fc2d845ab873e1b321a4c6c10a9a1a6c36286c9055e166c3428653036614b4365848506921b0a2d1c52d16be14c20e4c2af0166072412d45a186ea0d9c3a94021866a00822cdc41f0d8916661b282388b2f0ab40cc4593948225ac0aa8a528a5f084c0f144e389c627dc49d815514010e4619782e0867b0cf41c888f906ee224a1c8c37106d6224219ec7550eea0da43bc41f583ea071c1e883d70721018e03189c6830f12fc2c9880e82a30544297412395fe029c1af405d8246061c02e416b867a05ac1cc459580ca246a1a6c32f02820d322c9c823062620122c7c3810471162658581e28b0b161433183670cbd16161b583750e1d160e3958739027e05043c7456b8f7a2152124c37d0ad62144124404582da01122c0c7ad0f8e0e8447d434d86d60d32265c36b099513fe16a82b1061613fa2bcc6bd0e0204442f74577876a10ca2b4c415059615a22bac41f08421f420b2c3eb02c9039e08380e689470fa425145718ae21fb41bc8734801b130c24c811115b20034194457186de18b2068c0d1121115ae2b5835a89cb1394370456b95ce051c1b04569943a)))) (q (q (q (ReplayFast.packedGroup 6 0x39405f858f11ba163c40b876b02821304430840307ee210427b84430932058a03fc6f9024a039405f807f06ca0e0447088dd0ed6146440b407f8df2049407280bf00fe237447088a90e1e23141cf88170ed60aa426a84ab0b6217ba03fc1db00fd039e0a084ca80ff0ffc073807f073e216c40888d30c6e0034452407f87fe01fc073c19d0d2501fe20e807f0fb2213c30a884d0c8e07cc418407f80aa01fc34686d70c6a0b4400186a280ff01fc08885e481cb0394362824901ce21842f788d7102e0034454419d91aa217c453800d0c7103161be88510776063406240e581ca06a401540e5910e1f9c1ff84e91106194c1d383b5035222143ce825b106e08440ce80e5094d04963628253024a017c37884c1035202743c387230a321eea129c29507da017c12987d9102215d4409840307ea0a44282849d02c61a4c1cf84f484a7017c129883d107e0fd41e983dc84a706cc37886590282094c3794295880a0a521f6c6c5024b09ec09243dd881213ec22184f70d410f4e0a0874085a30ffc00686471181071e05981c684130be410441f3843207cc16887a48797044436b42a986d60aa21cec1dd09b509360f380b9023215e41ce41e5863609340f2431186220eac30043b180be0e2420642d38ac2152c2aa852901662c5c169855a875f1234217438f89f22a442a186e886e7128442380df04fa093a16bc2d716d60a5e27c84af04f1027604e8373071e0e8c14b868a871f12f404e868c81970e3c065419f833e1a0a1cec2bf13250d3e1a7868c87170cbc1b5839c83b30e2c0ec8806871705041c54397816626fa1cac13706350e2e09e87b283cb0df40f24003880610ec10c843903e6041c0018434871310140a8437f80be0dfc251838910320e841ee43898f621eda1bfc43d00be1ed41b688528057018401540e3848e038a1bac0b302050d3e27b86a2867f0cbc26642e18a4e18ba162c2c509f22a4431580f50bd503de0a081cb05c203dc2414327899e05041e543238caa02cc3264305860a089a163c2cf022d0a763ee80e786fe0a72072c0e501cd0ade1f482b6858b017c57942c182fe07da10ac2150a250a7614e84c484930f6c0ee40c5849203142a041ed843e15020b1c33f152900861da8021164a0a1c54585328297058c5b281ec81ab052c0e880d48143028422d429d86f609340f241df83ce077a0fdc1fb05390a8e03c84fe852f107c190429583ce153a110c22106b905f61d0817c84b70ccc12d428b87f2119211ec33706bd08ce1e2839884631f740f3422f8b061ddc3e4813d104d06b627781ac841b03342ef420982a226b20fac2af01ad079655a8b2b0e2e08f413b41db83ca10045b44069840601a20ecc733027e1e120d6c6070c1e04f42fc41758e1e143416389ac82e30a8c218845081bb117c06e409d80be0272068c0d1023905564d1891702aa26a20b7c2cf1299045618883ae82070fb40fa40f789560b02071c0b3058502ee4f3841313c501561f58522805b0bfc29a402584662cfc0b781b910520c9c10682230982002c016839502e203dc0d681a700c6040c05d82930172017c004802500aa267c27284750a2900964fc89db134a00941458978817705c459f8233041a00b41ca81b901ee0c9c005800902c2038c11180eb0176015405c82bf134902ee5138905045e045202ac1e9070a02ec02a40f7905207c40d340bb831e0a5c5898429102901560c781e9070a024c4ec80f70412124c24a8055052a28f202ac0bb00a905c6140802c822b27c45188a2f064620843e184b911d501560c783b1085228e2016cb3f02e206e425a820d005a0f6c1b381da805b0e5c0d6805500a2047c016828e80ab0f141db800b01c6054417c8231058a096453f400b864e0cd40058397078a1f12005c1ad064e002c59f811502e205d402a837501720a1c119809301c608bc17f838901e2177a08ac20d03b103ae08a838b01d60d3c3c6438b8eea03ac3e342b7884a0adc27a431385620c4c24d4289866a0a24299403f822200fa006c0b305ca00340e3c443094a071a12dc3a10715071e0e383d704b50d9e0dc83d30699053e1018367029d0c16100851282ef017c0bb417d80be14520b4c13d02fa118c3f141478fe213dc41c414582da05a200fc147028a007a15cc2b909221f6c09e8798806300dc0188848838314bc0e0417583ba0cd40ba42778a4a09da127cb2707c614ea10dc2cd061e0ab411f83050a3a148425284c70eb62d4a07fc21b0a59036e1f7858c81af13ec27c84b71522093a068c0ff020226d2066c80d01b6034406680d71231034606d80d11215032e4cb89350196273220cc4010831159614f8b45086501a602f8068896b04b43fe81f685e3017c17844a3861a128a22dc851003e051c2d7435786720d5a14ec29d086500ae1be824d06360774050845b07c20f6c2db802b096911de20183b5152a10cc592821f08ed0a8625d8ae306b50a6614c82a08ab3054c2b3812e8a6f092c12885b28a470fb41f787f883af075c1e3442f8a4610ba297c141027e1e0228cc14100b5145e34981410d26050c39344ef89de17cc0a085fc81c706e410680e3046513fe2be831716d9045e1238116899b0e8c27f411787fa15fc08b84a90612136426684328a2706e454d44ff82860162276c2ad07fa13b2277c1430be913361d385188573) (ReplayFast.packedGroup 6 0x1534342808d0d361b0436280c1040606cc1578080816f10fc0ce40af8ca602bc36480b70f02166c1c540b78ca6006c14e859b0d920dac19f866c815f0a7400d40ad8da202a600d829d017d006e367801b01520fa42cd83b109f6132436683a10cd902a605486c90036001c36681a90d9e005c368869b0d5e008436540a980361b3c1f4859b076213f42d584f28037006c36780a9015a02bc36480bf0cda1b3c02f83850d0a1b1c35780b70d36144c0608406816f0fcc1d884f9152213ec221805f09ee15ec2338069029e04ec08a40af8036123a056c1a90d9e006c05f86c9015200941d884fb0886017c0e0814681530274364401b80361a1436783b109f6110c329844107ae11dc19a86cf0da21b1406b86c680371a1433686cf076213ec221833500220d7409b84f70d36004419a86cf076213ec221835d026e07140d884770035028e0ed82f6802f005c05180a9083a01ac22e86928153005c05183b109f6110c1f4840309920e7c3498661028214b40e286a9036208642224017814602a420280150022007c00b83bb03da049a054c0a3076213e436c87070e0a0ccc1fa868f0de20abc07080030d49028e1d88505093a11dc02980a30806058c35b40a3876213ec221809d014602a432f86790a5a143c35340a98146100c1fa83b10a0a12740298a9507ee0804112865102b21a62051c05308061a341da8a95078e10cc100836506121a441fa84090a0a127411286b1033e0902035c423083a01ac34940a185ce0bca04ac6790ce205bc336408985f6206a039c3a108821a4a029c07300a501fe04283bc80a71304213808904ba01fc20f83e9076206a427d8053099102260d48383080a017c2dc84db00120a4c52140758d520e8433440638d260e84333406180be14ac1b68afa8087106c314402987fa10da00bc011002e01f4105806105ea003c26d8a7e803f0c5400f801104e60c5a00fc01110a206340168315003e00441ef83c702e221440d281530352031411883d8803f004418a83bb00f20c5a003c00700060c52003c0430022001c1ad81a90372018c00f8235046e083c0ea81d305ea096c03a401f842e06e4226801104420d740d4801f011207f405680a90146083c2b581ab0052017c1c482f914c10226008817f06b901d608c80d280c706e4008800705820d72021c1dd000f0f8c03181f702ce0cdc1ed83e1025e20a40088851000e010c0f14007800e0282031c0030352018c0428077023a021c1ed83e307c20044428812f053a079c0ef88010126001c0fe811f02fe144424f8a0705e22822031c0030022065a010c3a900d100662a18688802300640bf801100320d54119401180320d641aa801100420ec427d8443026e0d9403181b1038a1a4c34883930655018e20183e7030607ec147402d88060a42010c011038606a400c8137076213ec2218021069e13e454884b706ca0224129802d09ee07140e583dd07ae0aac1868173070e0c0a016c3b109f22a443498187020203d4227838f0fa9008600883b109f6110c00c813706fa0dec0d48003037206ac1c48b1d00420bd418a802d030e072c05781e708160aca016c1e714bd004600c8359035200b40dc8011034a0254147402d86f61a541bd86ab06f61c040d983ef06f61c3c1be86cf0e260ccc37b82130dd500a658e811b02f1004619e801104fe07c418b40198032000c0d48019035600b41af83e300420a2419b833d07b60d5c0c6837b06fa0d941a68201051e00a405c81e7049a0bfc26d80b7081618644ee402d80c602e4016406380060062016c0191696094412581bf04e20d4c1bd81a903560a241be802103ce09341ce82ff016e00b457d8a05081617840cf82c51385008603a8b7f00c6046c10b81f880330df4085837b09b60bf4010836f025206a41e283390032048c0f380b7041205d442b8afa8217042c425810b109204a6143814882170df4146835f09760a341ab837d004200a41bd818d05ea03c432980c109b60c542c9402186fa0dec17e837b06fa136c2018565043a06a4010810b0ab204940c2828d01e2194c0f387de821709c4014884a8203017c300868d061a1f6403487d081130ec427d84430d2e01ee27b86ac80e706a400a406b80be051202bc41f09e500ce1f78324805f06441eb8198802b0a74154821d005e00540198129007201dc20183c5062e10ca00ac0150026054c035402f880604a4039835907ca04ac0178acf0066015c01c807708ee0a12039c3e30326015e151807a80730874044857d08f100ce09484030056159410e807900e6087c0938101021615640f1803907c6015c0d38359006603c410641a787c6064e29b835e80af2c7402b835e8253100c0c98129034e0a4610f8b0f024d069e01581a70806159426d81e714b5069e1dd81a70326004c5a6829106b90aa601582f485230f8c035c06b00f500ce019812a80371b0c368801b0d89096e235831906bd094e1d884fb00be0fa42648515083e1be20a2c2b707920f44239408d8372016c366816d011a0512036c2d300d90006169800084930b4c5bd421185a6114a0f9c2d308a90676169845882f320b42f741478f02051c301879081a7034c2f7805f07122982083c3af0a1104160828107136904ce213807f07fe1b8c36a82c70de50496099856702f103964b0841312c901fe37c812500fe)) (q (ReplayFast.packedGroup 6 0x3cc498409f8b1e0e041ff829d014a029c26f8276813b050c27b848108f6138424381b30295022e0d4807480db06ac03640898912110c27b84d10a1100f61a582b506d600f2000c001021501ee000870880eb0004126407380021c3a038c00101d501ae00082be80d300041a3406380021642030c0010b85017e00085a880af00043314053800219f2026c00111a1011600088f6808300042cf403d80021d12014c0010e6d009e00086ea8043000436f401986d2006a00bc0010e25002e00080150b01001e125823c8003001c045833503ba022c0008011000206a4022801b06f202842028088800300f4000868f00021a34003833500be11dc07e80250d2e0b5c0fa87f280030114000800b027a00f45b980410395002e000803d0ced000600b8045027a001c23b83b109f6110c0e283d700020d3c19a807b01ae0092000c00708ee005c005833503ca009400d80a1008a04f41d884fb088607140da81b7079a0f540e58505093a140c263850109b211c4252805f00321afc38885730dc21c0c1128229016a03e4089815d0316043c1228001013e0d8a00cc045027a02841d884fb088607141eb800701ae0a5c372400b8016001a00bc01700a60ec428181e5003619fc33a866f096619c200bc05f000e11dc07e8505093a001c1c2803d0cfe19e433585470cea1454188811302360e9410282070421001e003808b076213ec22180450032005c09e806b039606a40f2801b0142018200bc017000e06a41d884f9152202ac0124019800e022c0d483b109f6140c00b83e90d2600640be87830d1a079400d84b30f0900663498969060e1e3a003c017000e008434b86810762008434684f9152200643414021802e001c1d884f91522008435186ad0d52030c187869e8043022c00b804500ae001c0108011076213ec22184f7026e0d7419684f9004e1c4437080290dd9009e00b808b00ae001c1d884fb088613dc09b831b00360284022802100220d84121835d065a04e40bd84f900be0fcc07080270d6201c43594027876213ec2218aed0a7a15740cd806908ce0c0402681eb031100861d884fb088601d43f1867b0cd619fc0108678800f015c0458017008a027400383b10a0a127427c8a9109f61294221805f03ca006c01282e701f22d5c013824500c602c405583a100e61aec2b687150dfe06d40898225054e08141038000815719ec33f8675071a19e204ec08b000e015c33783a10db9022e00b805f007a1c2c1c486e715e613e425782790049011604e808b002a0114332408b822a02ac32d8025015e01142878768808b027407780ab0cb6001c012830d008a0e9c300808b06ca0bb406041158156001c04e40ef804a195432d830d013a0fcc20d82e30fd2022c13e83a7164a017c330815b0c95030619a8b67003502ae01e865d0156193432780c107e603c44ea40c1802e1992055c65b05c6193439e805f002e196c171876105da006c1ca8602813b00f432e406d889a05b410a809d05060efc14083b7054900f608a806d0352005c01e811501560cc427280c1023608041018513012103064e186d6815702e420281e70411024606085da80db04540d48405002e00f402f81e70676046405c8341073e09bc57d8992807b048c08f8115002e009434683b10a06131c27c84af1522017c34b811b02e608040c78513004a1a340b984bf0156047416f8b2d05d603bc048806d007a0b242c341238352045208fc693073e015e1d884fd004a0fa402b411d804a047423682db0f9d047616d86b28237017c18f8024822b0ec427d805f004a107c08a83a307660b7c1904115804a0ec427d84a5085614ac5ab866e82170f0c34a4101859e006a07ac2b1047e1f2c28e80df096e11f412740f186461752071c0f104ea006a069c3eb0691030e35680f50d4d030634e80b30d0102be2a28ac906e50276226851302da08540d1829a812b0bbc00d402b848e006a012c68b00560a74378865902821bbc01285e50222025437c841b015e10b406d81cb0d420e7c1d184430dea027433940af8182179204ec49906090256057802b8056009601286b480571bbc37b802b012a030c3508025052a1be41d884f915221bc404e86730a262cd437140c3812a11dc37c833503ba006c2a485030daa12cc37140958056097c1d884fb012a1a840038015087a132437a83a10ce5025601586a1004a0a5421e83b109f6097c26486f1073e1bd2020c4850a0a0ec2015c6f700be005c07e84570df1009637781a901461bdc1d884f91522014c37c802507120dfc37a80f50de50096012802b01461bdc02986f9012a030c3dc879300821c8a061c0a30dee014c37c81770de102563c3809d102100ae01280a30dee0ec427c84af00a61be41f9805f03ca196401583dd027a1e8406180948057028c37b80530762140c37c880300561fd2062c1c70985028e0518adc818302cc36a402b835212cc015801a817f050407140af82660a7437840ad827e057a054c08500ee075a046c20309e1006e365801b015902061008446803702bc0d4801b01021aba00dc0af003606a4357401b8ca60234342801b053a1b240a086c30446177c08c84ad13ea0b64363408d80360a74364836b0d0a050400d82230bbe046425689f7082627ba040c01b053a194c364836b065e0fe405780a900360a7436481370a0e) (ReplayFast.packedGroup 6 0xe9c58c8097001a005c1b28049155201b2024c3a71632025c006801706ca01241cd816d00db01b43e7806f107501261f1800d002e09f403680490f9e2c9c06f802500a60aec3f9406d805601b441d4049802e0d94037801706ca1d64018832708de0122037c0b3072201b439f400d802e004400685db03722c9c0b6809f01be0e6c31080ed04fa0094317802b0575003600b85d90baa0044037839907360cb4006862f01fe00ac310400d84fa06cc1f7800d004901be03781610bb2004403082e1026101be2ec81b3002e004420d80b100de02ac03940b182c217641018131020e149c31e409f8372144c593820101be1eac01240998026258204bcb19002e0ea42f68b1908d20ea403380970062026458c8067074e027c29f829f12c1027e00e83a90db9026658c83a9013e0294330801700f2019c1b280110d260264322862700562bec1c84099806211a434980b915f2243c066823b0132095204bc0110ee61a4c2ea875f0056007404b8374815f044417280c5065102ae015832f020213b2028c3a7010500de01b8980800f001c02840a181420142054c1cf00a101e603c805080cf019c02840a583a2014204fc1cd00a1027603b807c803f007c05c805f0022027c0bd80a50526027204fc17b00120a4c4c6409d80be05ec0048901131a02741d180da80e30044038401f8a1a03c4000801109ca2dcc20d838a8037014407180670036007a028c077013e0bdc028404f94ce29a400a8956803f29ac00f8a7a8043013c010400f809e003a003c0e5000d029e0278420814b013c0cf40a3809e0322050c0bb000d027e5b48006813b013c1344099809e2dfa04bc04f03dd023e02782b88117013c23c4089809e0652041cad7000d01fe0278ae880fb2b14003407b882a001a03cc411000d01de200800680eb013c35c4073809e1ac2038c04f0d6d01be027861680d7013c2ee4069809e1cba033c413000d018e027873a804f0d140134061809e1aca02fc04f0231015e027868280ab1ccc3b281430e41014e00e80950dad014620c8006809f028c003404d80221d92025c02b01ed00e61fc83fb0dd1008e0148350803f007c4af401b803600e4011895c8037259400d8a6e808305040de402d822202cc0e380dc804f0d0c16140218d620f2c2f040178702001a008c29d000f02e4035800705f2054448180210b2e009a003c00700f60e8c0084007800e005c1d080118116014a003c27b05ea136c0008011000e095c0128041062a29f2008c01104f60a8426d82f500e6015c0168a7e809305040af4007959e001a022c08500ee01f414c404180d20114185804c8037098c00d403d8092006a01cc26d003500ce132801a8063012c00d402d86e2006a014c3770035008e130801a803f099c00d401d85d2006a00ac26b0035004e16e801a801b0fec189400b80fa02a2002c44d0429000e1b385a680030004201800316fa10cc10f8317155e01f401c4001800213041fb84030aee2a540868201168e0ed40028011155e0c5c140807f07360cb40b08181051e002c1c080748017090c012841f00aa006c1c9800b0026003434687cd0d121a3c08b868680271a7c35282c70d3900360d985090916139c1fe86e701fe195a005c6a70d221ae404484488003100c0004003878a0012000c00300260014008807b06ca0002001c003002606a408c80050702006c00883650aca002c2ed85d90baa06cc2b180150c7a0034317400b800a0e042b281a90232006c008801d05de007c0cf800a803f00141c0801b002206a42b2801d05de046400f802304d2002a011c64f000a0e0400d82ef017e1a7200fc2ef02320d940d980150015007608c83650d1a1a8c0d98015003a231c2ab8762802b09a42ab849e802706a400280170702006c2b281190abe004c00a88cb003b0b740054015802e0bbc0054013802e1904318800d85aa002e5018413142d001611c80250006001414e8015003e06a41dd8073002e06ac093833304020f0402f804100c6018411282b107fa038424b400584720094001821d080600140058539082a105c00482cb013206bc04180970026007436c8023005202cc00685690d4500a62ed85d502d2181a006c59d001a06cc41940239086191403388e8803b107c00e851700461c9c2ea876f0e960e8c0194023883e00a40118797106a034c3084023836613dc24084d300461ea42ce860880470e8c29880230c9100a635188ef0b461f0200ec01d028200a435186d7036602740e4860480530e7c20f802308fe176a011c41f00661ac41cb8552803b0e7c20f85d5003a06cc04e871f0b3a1c9200ec6a300661cea009c403047214e402a8025083e0874346850b0ab22abc3d2815704022a24397400f8d62034c3c1400b800a08e4012841f000601cc00b807b001601c401e800f00b5001611c80130006100c11c821d024a00140288ab50309001600181ab08060eec00283c1043a15642a0802d037606c40828109082a0bdc12e8239024a06a40688427013e008c11c8003029a00740188276804700a424f85d501e202844c8898f019626340478023009d00a6271819f0abe03240738268800b100c10e8559035606a420b80d100f22d2403787a504020012009c07b002e1614000c00100b5003e1b58028800b001400980bd001e03545aa81550ba90286495892d124e))) (q (q (ReplayFast.packedGroup 5 0x1a3a001c01f000600a42ec8031000a002c3c187fb001214c2005c00500061764018802b0cce00a401180098a3602b2002c6910006015c01480050402080c343802b02ca1a4c2898680800b001c14580568007001420d800300ae1764346800f01a61e2c3c28007043500161a080030012005c000822f0f1e20ac1d1832f06d6241c02c40038bb21a3400b83eb00ae044403b801f083600e40028693073e023400d86e90f9e001c0408002800b00e43468687002e002c02b8111010606ac1d38005081e086c3e7401f80021a5a00dc3eb0085005600f852a802700a4025400d805e0f3c1e88b50800f2c6404b800d000e014400880490012006c00981ad1282002400a8a3480272c6404b800d00a2001c00d80110012004c016803701b200cc4d08035146500de58c800d012e001c0288011002600b400d800900922502016c1d900a9001e58c8017001a025c58c8067000e00440d68009146e006e02381b90075001e0068b1900ce00440248009005a001c0188945003604d409e813f0fa5006e02480110012019c0188945037200ec04c81d8800f2c64024800d06ca00dc0dc803b0036001a01dc0790476022c12a401b807a00dc006801116320124033836507560eb41fc803b003602a40528009146e293c050808f0242033c21f82270492154201dc03b012e0e9c006801100122c6403383ab075a109c1008429146e29f4047820703e613740908a4f025a0e6c18e81fe806f00b400680110012025c58c80670e32011c3968743028628da016c00d0022002458c809700ce109c0f48047005a080c0478a36805b011c02480890037019c027400d812e2c6400b8045074e0eb41d583a91632025c016801b0092003400b8067006e00c44b08061012a0044346875702821b9a01bc3a71632025c01683ad07560ea432b801b8092003400b816b00f2019c0098045013200ec018803d045a293c00d83f107c600da00dc049002e05ec033805d14ae019400d403783d2109c0438085014e054c0f18a6903c2080c4dd8069016601ca016c3a71632025c024800d002e05ac0bd807900ce0ea41d583ad084e00b40098045013200ec018803d006e0f8c0268087010a054c527805d14ae05b403f806303c629a404980c7040e27ac04d8461042101361d383ad07562c6404b800d005a005c0338049008a026401d8031007a004c0bd83a9045a06ac527800500ba13ac00d8a56806f005c0228013009205ac033844b0732068452783f10037004400d80370a8228dc07480b70241011612c84bb0089012600b8468805b0e9c58c8097001a005c0248011009a0184403803100a6231c01688988093) (ReplayFast.packedGroup 3 0x1437d86d90e1600fc3734007802217a4002c0050012001c1fc80770bc2009436b802107720b2c03e80528013001400086e0800b000c004800101f6001c1fc8003001202cc002814106d601ac00a85bf0122270c02d8af9004a03d42f1400980060014004800106d6050449e832f0026072c24184ab001618cc15682bd05960272005c4d707f2002a004c003000a01dc00481410396120c2558b570049002e003836280130b2c03e801c800b000c2ea80b300ee0004332800500fa0b2c00680270baa01f416580010cca001c1fc832f038e135c1b14005800e0fe419780190056007411587ef0951000e32680030022)) (q (ReplayFast.packedGroup 2 0x600280010e21002600280090c4a1ba431f805107f60c3c11f851f0962162a004c011000a1c1400286db00560024165806700be001436d80030a1a02e40518103004e2672004c07700f60d9400286db0056000c28680b900be028c07b8999003a1752003c075000b001c0028070800f001c00880010006) (ReplayFast.packedGroup 1 0xa000400486e90db6001c00888e70db6000c020876c800f0c3c00180af000d002600286e9000218fc31282cd0011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15500 : (runProg 6 (evenMask 217) (s15500,get4 s15500 0) p15500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h35 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have good : Claims4 f s15500 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5381 u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1553,Z7421,Z1553,Z1553⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u71 Z329 71),(R Z5678 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u102 Z1900 102),(R Z7829 u35 35),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3568,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z740 71),Z6115,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2308,Z3862,(R (R (R Z5040 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 Z1105 88),(R Z7043 u28 28),(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R u120 Z2709 120),(R (R Z4162 u84 84) u112 112),(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5401 u90 90) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1603,(R Z7496 u104 104),Z1603,Z1603⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R Z5760 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z2022 71),Z3689,(R (R (R Z4971 u14 14) u78 78) u109 109)⟩,⟨⟨(R u1 Z814 1),Z6760,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2461,Z3885,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u71 Z1174 71),(R Z7088 u35 35),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2781 62),Z4418,(R (R Z5269 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5564 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1704 65),Z7561,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3331,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨Z497,(R (R (R Z5789 u107 107) u109 109) u112 112),Z497,Z497⟩,(R Z2161 u46 46),Z3758,(R (R (R Z4992 u14 14) u78 78) u106 106)⟩,⟨⟨Z879,(R Z6799 u35 35),Z879,Z879⟩,Z2560,(R Z4046 u76 76),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u121 Z1280 121),(R Z7157 u35 35),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2866,(R Z4614 u107 107),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5630 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1830,(R Z7764 u28 28),Z1830,Z1830⟩,Z3443,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z620 u14 14),(R Z5833 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,Z2253,Z3806,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩,⟨⟨Z1023,(R Z6865 u35 35),Z1023,Z1023⟩,(R (R Z2612 u118 118) u122 122),(R (R (R Z4091 u14 14) u78 78) u109 109),(R (R Z5156 u84 84) u106 106)⟩,⟨⟨(R u91 Z1392 91),(R Z7253 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2961 121),(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106),(R Z5351 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1574 u27 27),(R Z7451 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z3093 u28 28) u64 64),(R Z4780 u76 76)⟩,⟨⟨(R u71 Z333 71),(R Z5687 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u102 Z1957 102),Z3591,(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107)⟩,⟨⟨(R u71 Z748 71),Z6731,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2401,Z3868,(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R u7 Z1145 7),Z7050,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2723,(R (R Z4278 u90 90) u107 107),(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5410 u90 90) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z7524 u28 28) u35 35),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z3231,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R Z5766 u106 106) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z2053 u38 38) u56 56),Z3712,(R (R Z4975 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),Z6779,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2477 u46 46) u64 64),(R (R (R Z3975 u14 14) u76 76) u78 78),(R Z5071 u84 84)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z7105,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,Z2836,Z4464,(R Z5273 u106 106)⟩⟩,⟨⟨⟨Z159,(R Z5593 u115 115),Z159,Z159⟩,⟨Z1741,(R Z7593 u28 28),Z1741,Z1741⟩,Z3351,(R (R Z4894 u76 76) u115 115)⟩,⟨⟨Z547,(R (R (R Z5797 u107 107) u112 112) u115 115),Z547,Z547⟩,(R Z2214 u35 35),Z3763,(R (R Z4996 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6808 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2581,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z5121 u84 84)⟩,⟨⟨(R Z1312 u28 28),(R Z7192 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u57 Z2938 57),(R Z4650 u112 112),Z5302⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5637 u112 112),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1835,(R Z7778 u35 35),Z1835,Z1835⟩,Z3500,(R (R Z4923 u14 14) u78 78)⟩,⟨⟨Z705,(R Z5839 u112 112),Z705,Z705⟩,Z2257,Z3825,(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115)⟩,⟨⟨Z1054,(R Z6876 u104 104),Z1054,Z1054⟩,Z2669,(R (R Z4100 u14 14) u78 78),(R (R Z5164 u84 84) u107 107)⟩,⟨⟨Z1447,Z7287,Z1447,Z1447⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4745 u14 14) u76 76) u78 78),(R (R Z5356 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5391 u90 90) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1583,Z7464,Z1583,Z1583⟩,Z3106,(R Z4822 u76 76)⟩,⟨⟨(R u7 Z343 7),Z5696,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1977,Z3611,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩,⟨⟨Z777,(R Z6743 u104 104),Z777,Z777⟩,Z2409,Z3876,(R (R (R Z5050 u14 14) u78 78) u115 115)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z7070,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2745,(R Z4308 u90 90),Z5223⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5513 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1689 65),Z7536,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3257,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z450,(R (R Z5772 u106 106) u112 112),Z450,Z450⟩,(R u57 Z2095 57),Z3719,(R (R (R Z4981 u14 14) u78 78) u106 106)⟩,⟨⟨(R u65 Z853 65),Z6784,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u57 Z2512 57),(R Z4002 u76 76),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨Z1235,(R Z7136 u28 28),Z1235,Z1235⟩,(R Z2849 u56 56),(R (R Z4554 u106 106) u107 107),(R (R Z5278 u107 107) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5618 u107 107) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u102 Z1757 102),(R Z7625 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z3382,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩,⟨⟨Z553,(R Z5816 u107 107),Z553,Z553⟩,Z2245,Z3778,(R (R Z5001 u14 14) u78 78)⟩,⟨⟨(R Z938 u27 27),(R (R Z6841 u28 28) u35 35),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2586,(R (R Z4070 u14 14) u78 78),(R Z5132 u84 84)⟩,⟨⟨(R u91 Z1373 91),Z7199,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2944 57),(R Z4670 u112 112),(R (R Z5332 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5666 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1860,(R Z7808 u104 104),Z1860,Z1860⟩,Z3512,(R (R (R Z4928 u14 14) u78 78) u107 107)⟩,⟨⟨(R u7 Z714 7),(R (R Z5845 u112 112) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2261,Z3837,(R (R (R Z5030 u14 14) u78 78) u109 109)⟩,⟨⟨Z1067,Z6881,Z1067,Z1067⟩,Z2676,(R (R Z4114 u14 14) u78 78),(R (R Z5178 u84 84) u115 115)⟩,⟨⟨Z1484,Z7402,Z1484,Z1484⟩,Z3018,(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z5362 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5396 u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1592 91),(R Z7471 u35 35),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z5755 u106 106) u107 107),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,(R u71 Z2016 71),Z3615,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z6749,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3880,(R Z5059 u84 84)⟩,⟨⟨(R u71 Z1167 71),Z7078,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2767 u118 118) u125 125),(R Z4394 u112 112),Z5241⟩⟩,⟨⟨⟨Z88,Z5531,Z88,Z88⟩,⟨(R u65 Z1698 65),(R Z7549 u35 35),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4879 u76 76) u109 109)⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R Z5778 u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,Z2151,Z3737,(R (R (R Z4986 u14 14) u78 78) u115 115)⟩,⟨⟨Z866,Z6790,Z866,Z866⟩,(R u121 Z2542 121),(R Z4026 u76 76),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7153 u35 35) u104 104),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u120 Z2855 120),(R Z4586 u106 106),(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5625 u109 109) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R (R Z7749 u28 28) u35 35) u104 104),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z3388,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩,⟨⟨Z561,(R (R Z5822 u109 109) u112 112),Z561,Z561⟩,Z2249,Z3789,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩,⟨⟨Z980,Z6852,Z980,Z980⟩,Z2602,(R (R (R Z4086 u14 14) u78 78) u107 107),(R (R (R Z5148 u84 84) u106 106) u107 107)⟩,⟨⟨(R u91 Z1388 91),Z7212,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2948 57),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R (R Z5344 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5671 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1869 u104 104),(R (R Z7824 u35 35) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3531,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z5855 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),Z3858,(R (R (R Z5035 u14 14) u78 78) u109 109)⟩,⟨⟨Z1075,Z6958,Z1075,Z1075⟩,Z2686,(R Z4136 u84 84),(R (R Z5185 u84 84) u115 115)⟩,⟨⟨(R (R Z1496 u94 94) u125 125),Z7410,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z3029 57),(R (R Z4762 u76 76) u84 84),(R (R Z5376 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1557,(R (R Z7446 u28 28) u35 35),Z1557,Z1557⟩,(R u121 (R u91 Z3057 91) 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u71 Z330 71),(R (R Z5682 u109 109) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u102 Z1903 102),(R Z7831 u35 35),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3569,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6155,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2316 u46 46),Z3863,(R (R (R Z5041 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 Z1114 88),(R Z7046 u35 35),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R (R Z2716 u84 84) u115 115),(R Z4186 u84 84),(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5402 u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1606,Z7497,Z1606,Z1606⟩,(R u62 Z3181 62),(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z2023 71),Z3707,(R (R (R Z4972 u14 14) u78 78) u112 112)⟩,⟨⟨(R u1 Z823 1),Z6761,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2463,Z3886,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R u71 Z1175 71),Z7093,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2790 62),(R Z4434 u107 107),(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5573,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1712,Z7562,Z1712,Z1712⟩,Z3333,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R Z514 u27 27),(R (R Z5792 u107 107) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z2162 u46 46),Z3759,(R (R (R Z4993 u14 14) u78 78) u107 107)⟩,⟨⟨Z882,(R Z6801 u104 104),Z882,Z882⟩,Z2572,(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z5109 u84 84)⟩,⟨⟨Z1296,(R Z7163 u104 104),Z1296,Z1296⟩,(R Z2877 u115 115),(R Z4616 u107 107),(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5631 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1831,(R Z7765 u28 28),Z1831,Z1831⟩,Z3446,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z621 u14 14),(R Z5834 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,Z2254,Z3811,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109)⟩,⟨⟨Z1032,(R Z6866 u35 35),Z1032,Z1032⟩,(R Z2634 u35 35),(R (R (R Z4094 u14 14) u78 78) u112 112),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩,⟨⟨(R u91 Z1393 91),(R Z7274 u35 35),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2962 121),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R (R Z5353 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5388 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1579 u27 27),Z7459,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨(R u7 Z335 7),(R (R Z5688 u112 112) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u110 (R u102 Z1959 102) 110),Z3593,(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109)⟩,⟨⟨(R u71 Z749 71),Z6733,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2402,Z3873,(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z7051,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2740,(R (R Z4286 u90 90) u112 112),(R (R Z5203 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5411 u90 90) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1637 88),(R Z7527 u28 28),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R Z3232 u64 64),(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u65 Z428 65),(R (R Z5768 u106 106) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z2054 u38 38) u56 56),Z3713,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),Z6780,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2479 u64 64),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z5072 u84 84)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),(R Z7128 u28 28),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,Z2842,Z4466,(R Z5275 u106 106)⟩⟩,⟨⟨⟨Z161,Z5596,Z161,Z161⟩,⟨(R u102 Z1744 102),(R Z7595 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z3353,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨Z548,(R (R Z5798 u107 107) u112 112),Z548,Z548⟩,Z2242,Z3764,(R (R (R Z4997 u14 14) u78 78) u115 115)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6813 u104 104),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2582,(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z5123 u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z7195 u35 35),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u57 Z2939 57),(R (R Z4654 u112 112) u115 115),Z5308⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5645 u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1836,(R (R Z7798 u35 35) u104 104),Z1836,Z1836⟩,Z3501,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z5841 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2258,Z3830,(R (R (R Z5027 u14 14) u78 78) u107 107)⟩,⟨⟨Z1056,Z6878,Z1056,Z1056⟩,Z2670,(R (R (R Z4102 u14 14) u78 78) u115 115),(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z1461,(R Z7379 u35 35),Z1461,Z1461⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115),(R Z5357 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5392 u90 90) u109 109) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1586 91),Z7465,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3117,(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R u71 Z361 71),(R Z5700 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1986 7),Z3612,(R (R (R Z4948 u14 14) u78 78) u90 90)⟩,⟨⟨Z778,Z6744,Z778,Z778⟩,Z2413,Z3877,(R (R Z5052 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R Z7072 u28 28),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2758,(R Z4310 u90 90),(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5515,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z1692 65),(R Z7539 u35 35),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z456,(R (R Z5773 u106 106) u112 112),Z456,Z456⟩,(R u57 Z2099 57),Z3722,(R (R (R Z4982 u14 14) u78 78) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z6786 u35 35),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2518 57),(R (R Z4014 u76 76) u107 107),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u57 Z1242 57),Z7143,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2850 u56 56),(R (R Z4562 u106 106) u112 112),(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5620 u107 107) u115 115),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1762 u106 106),Z7627,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3384,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩,⟨⟨Z555,(R (R Z5817 u109 109) u112 112),Z555,Z555⟩,Z2246,Z3780,(R (R (R (R Z5012 u14 14) u78 78) u106 106) u107 107)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6844 u28 28),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2589,(R (R (R Z4082 u14 14) u78 78) u106 106),(R (R Z5133 u84 84) u115 115)⟩,⟨⟨(R u91 Z1374 91),Z7200,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 Z2945 57),Z4730,(R Z5334 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5667 u106 106) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1865 u104 104),(R Z7809 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3519,(R (R (R Z4929 u14 14) u78 78) u109 109)⟩,⟨⟨(R u7 Z719 7),(R Z5848 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2262,Z3840,(R (R (R (R Z5031 u14 14) u78 78) u109 109) u115 115)⟩,⟨⟨Z1070,(R Z6894 u35 35),Z1070,Z1070⟩,Z2680,(R (R Z4117 u14 14) u78 78),(R Z5179 u84 84)⟩,⟨⟨Z1487,(R Z7404 u35 35),Z1487,Z1487⟩,(R u57 Z3019 57),(R (R Z4751 u76 76) u84 84),(R (R (R Z5373 u90 90) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5397 u90 90) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1595,(R Z7472 u35 35),Z1595,Z1595⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z387,(R (R (R Z5756 u106 106) u107 107) u115 115),Z387,Z387⟩,(R u71 Z2018 71),Z3616,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z6754 u28 28),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,(R (R Z2452 u107 107) u112 112),Z3881,(R Z5060 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z7079,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2769 u118 118) u125 125),(R Z4404 u115 115),(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5542 u106 106) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1700 65),(R Z7557 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3318,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5781 u106 106) u115 115),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z2157 u46 46),Z3738,(R (R Z4987 u14 14) u78 78)⟩,⟨⟨Z873,Z6791,Z873,Z873⟩,(R u121 Z2550 121),(R (R Z4030 u76 76) u115 115),(R Z5102 u84 84)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z7154 u35 35),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u120 Z2859 120),(R (R Z4590 u107 107) u109 109),(R Z5288 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5626 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z7750 u28 28) u35 35),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3422,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩,⟨⟨Z564,(R Z5824 u109 109),Z564,Z564⟩,Z2250,Z3801,(R (R (R (R Z5016 u14 14) u78 78) u106 106) u115 115)⟩,⟨⟨Z986,Z6854,Z986,Z986⟩,(R (R Z2607 u118 118) u122 122),(R (R (R Z4087 u14 14) u78 78) u107 107),(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨(R u91 Z1389 91),Z7214,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2955 121),(R (R (R Z4737 u14 14) u76 76) u78 78),(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5673 u107 107) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1870 u104 104),(R (R Z7825 u35 35) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3563,(R (R Z4933 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),Z5858,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2292 u76 76) u106 106) u107 107),Z3859,(R (R (R Z5036 u14 14) u78 78) u112 112)⟩,⟨⟨Z1076,Z7012,Z1076,Z1076⟩,(R u120 Z2703 120),(R Z4138 u84 84),(R (R Z5186 u84 84) u115 115)⟩,⟨⟨(R (R Z1497 u94 94) u125 125),(R Z7416 u35 35),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z3030 57),(R (R (R Z4763 u76 76) u84 84) u115 115),(R (R (R Z5377 u90 90) u106 106) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1562,(R Z7449 u28 28),Z1562,Z1562⟩,Z3071,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z5683 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1923 u109 109),Z7850,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3570,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z745 71),Z6367,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2318 u46 46),Z3864,(R (R (R Z5042 u14 14) u78 78) u115 115)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z7048 u104 104),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2719,(R Z4226 u112 112),(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5406 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z7498,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z4863 u76 76) u106 106) u115 115)⟩,⟨⟨(R u65 Z421 65),(R (R Z5762 u106 106) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z2024 u104 104),Z3708,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6762,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2472,(R Z3895 u76 76),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),Z7094,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,(R (R Z2795 u38 38) u56 56),(R Z4442 u112 112),(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5589 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1714,Z7564,Z1714,Z1714⟩,Z3337,(R Z4890 u76 76)⟩,⟨⟨(R u91 Z531 91),(R (R Z5794 u107 107) u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,(R Z2210 u35 35),Z3760,(R (R (R Z4994 u14 14) u78 78) u109 109)⟩,⟨⟨Z897,Z6802,Z897,Z897⟩,Z2573,(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z5113 u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z7164 u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u120 (R u88 Z2911 88) 120),(R Z4618 u107 107),(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5633 u112 112) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1833,Z7772,Z1833,Z1833⟩,Z3447,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5837 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z2255,Z3823,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112)⟩,⟨⟨Z1046,(R Z6867 u35 35),Z1046,Z1046⟩,Z2666,(R (R (R Z4096 u14 14) u78 78) u112 112),(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R u91 Z1427 91),(R Z7275 u35 35),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2963 121),(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109),(R (R Z5354 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5389 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1580 91),(R Z7461 u35 35),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u7 Z336 7),(R Z5691 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u110 (R u102 Z1968 102) 110),Z3596,(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z6738 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2404,Z3874,(R (R (R Z5047 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z1148 7),Z7068,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2741,(R Z4291 u90 90),(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5413 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1640 88),(R Z7529 u28 28),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R Z3233 u64 64),(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5769 u106 106) u112 112) u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z2086 57),Z3715,(R (R Z4978 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6781,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2507,(R (R Z3978 u76 76) u84 84),(R (R Z5074 u84 84) u90 90)⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),(R Z7133 u28 28),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,Z2843,(R Z4478 u107 107),(R Z5276 u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z5609 u106 106) u109 109),Z162,Z162⟩,⟨(R u102 Z1750 102),Z7608,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z3372,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨Z550,(R (R Z5800 u107 107) u112 112),Z550,Z550⟩,Z2243,Z3775,(R (R Z4998 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6814,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2584,(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R u91 Z1368 91),(R Z7197 u104 104),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u57 Z2941 57),(R Z4658 u112 112),Z5309⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5663 u106 106) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1837,(R Z7799 u35 35),Z1837,Z1837⟩,Z3505,(R (R Z4925 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5842 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2259,Z3833,(R (R (R Z5028 u14 14) u78 78) u107 107)⟩,⟨⟨Z1058,Z6879,Z1058,Z1058⟩,Z2674,(R (R Z4105 u14 14) u78 78),(R (R (R Z5173 u84 84) u112 112) u115 115)⟩,⟨⟨(R Z1469 u30 30),Z7398,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4747 u14 14) u76 76) u78 78),(R (R Z5358 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5393 u90 90) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1590 91),(R (R Z7469 u35 35) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z3118 u122 122) u128 128),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5701 u115 115),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R u7 Z1987 7),Z3613,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z6745,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3878,(R (R Z5053 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R Z7075 u35 35),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2761,Z4376,Z5229⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z1694 65),(R (R Z7547 u35 35) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨Z460,(R (R Z5774 u106 106) u115 115),Z460,Z460⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z3733,(R (R (R Z4983 u14 14) u78 78) u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z6788 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2538 121),(R (R Z4018 u76 76) u109 109),(R (R (R Z5083 u84 84) u90 90) u115 115)⟩,⟨⟨(R u57 Z1244 57),(R Z7145 u35 35),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u120 Z2853 120),(R Z4567 u106 106),(R Z5284 u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5623 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1813 u107 107),Z7630,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3385,(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨Z557,(R (R Z5819 u109 109) u112 112),Z557,Z557⟩,Z2247,Z3782,(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109)⟩,⟨⟨Z973,(R Z6846 u28 28),Z973,Z973⟩,Z2590,(R (R (R Z4083 u14 14) u78 78) u106 106),(R Z5136 u84 84)⟩,⟨⟨(R u91 Z1379 91),Z7202,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2946 57),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R (R Z5335 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5668 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1866 u104 104),Z7812,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3522,(R (R (R Z4930 u14 14) u78 78) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z5849 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2289 u106 106) u107 107) u112 112),Z3841,(R (R (R Z5032 u14 14) u78 78) u109 109)⟩,⟨⟨Z1072,(R Z6925 u35 35),Z1072,Z1072⟩,Z2681,(R (R Z4118 u14 14) u78 78),(R Z5181 u84 84)⟩,⟨⟨Z1490,Z7407,Z1490,Z1490⟩,(R u57 Z3020 57),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z5374 u90 90) u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5398 u90 90) u112 112) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1597 91),(R Z7481 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4842 u76 76) u112 112)⟩,⟨⟨(R u1 Z389 1),(R (R Z5757 u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z2019 71),Z3619,(R (R (R Z4969 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z6757 u35 35),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R (R Z2453 u107 107) u109 109),Z3882,(R Z5061 u84 84)⟩,⟨⟨(R u71 Z1171 71),Z7080,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2770 u118 118) u125 125),Z4408,(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5560 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1701 65),(R Z7558 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3319,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5782 u106 106) u115 115),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R Z2159 u46 46),Z3739,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨Z875,Z6793,Z875,Z875⟩,(R u121 Z2551 121),(R Z4034 u76 76),(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R Z7155 u35 35),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u120 Z2860 120),(R (R Z4594 u107 107) u112 112),(R Z5291 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5627 u109 109) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1818,(R (R Z7751 u28 28) u35 35),Z1818,Z1818⟩,Z3427,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z572 u28 28),(R Z5826 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,Z2251,Z3803,(R (R (R Z5017 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z6856 u35 35),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,(R (R Z2608 u118 118) u122 122),(R (R (R Z4088 u14 14) u78 78) u107 107),(R (R (R Z5152 u84 84) u106 106) u115 115)⟩,⟨⟨(R u91 Z1390 91),Z7223,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2956 121),(R (R (R Z4738 u14 14) u76 76) u78 78),(R (R Z5347 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5675 u107 107) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1871,(R Z7827 u35 35),Z1871,Z1871⟩,Z3564,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨(R u71 Z733 71),Z5859,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3860,(R (R (R (R Z5037 u14 14) u78 78) u112 112) u115 115)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z7038,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,(R u120 Z2704 120),(R (R Z4150 u84 84) u106 106),(R Z5194 u90 90)⟩,⟨⟨(R (R Z1498 u94 94) u125 125),(R Z7418 u104 104),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z3032 57),(R (R Z4768 u76 76) u90 90),(R (R Z5378 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5384 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1563,(R Z7450 u28 28),Z1563,Z1563⟩,(R Z3092 u64 64),(R Z4778 u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z5685 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u110 (R u102 Z1955 102) 110),Z3589,(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106)⟩,⟨⟨(R u71 Z746 71),Z6395,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2320 u46 46),Z3866,(R (R Z5043 u14 14) u78 78)⟩,⟨⟨(R u7 Z1141 7),Z7049,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2722,(R (R Z4277 u90 90) u107 107),(R (R Z5200 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5407 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7522 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3211,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u65 Z422 65),(R (R Z5764 u106 106) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,Z2035,Z3710,(R (R (R Z4974 u14 14) u78 78) u115 115)⟩,⟨⟨(R u65 Z843 65),Z6764,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2475 u46 46) u64 64),(R (R (R Z3974 u14 14) u76 76) u78 78),(R Z5069 u84 84)⟩,⟨⟨(R u120 (R u88 Z1217 88) 120),(R Z7100 u35 35),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,Z2825,(R Z4450 u115 115),(R (R Z5272 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5591 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1726,(R (R Z7590 u28 28) u35 35),Z1726,Z1726⟩,Z3341,(R Z4893 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5796 u107 107) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z2212,Z3762,(R (R (R Z4995 u14 14) u78 78) u112 112)⟩,⟨⟨Z909,Z6803,Z909,Z909⟩,Z2576,(R (R Z4053 u14 14) u78 78),(R Z5115 u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z7167,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z4646 u109 109),Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5636 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1834,(R (R Z7777 u35 35) u104 104),Z1834,Z1834⟩,Z3498,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5838 u112 112) u115 115),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2256,Z3824,(R (R (R Z5023 u14 14) u78 78) u107 107)⟩,⟨⟨Z1051,(R Z6874 u104 104),Z1051,Z1051⟩,Z2668,(R (R Z4099 u14 14) u78 78),(R (R (R Z5160 u84 84) u107 107) u115 115)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7276 u35 35),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112),(R (R Z5355 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1581,(R Z7463 u104 104),Z1581,Z1581⟩,Z3105,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u7 Z341 7),(R Z5693 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3609,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨Z768,(R Z6741 u35 35),Z768,Z768⟩,Z2407,Z3875,(R (R (R Z5049 u14 14) u78 78) u115 115)⟩,⟨⟨(R u7 Z1149 7),Z7069,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2744,(R Z4306 u90 90),(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5414 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1649 88),(R Z7534 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z3234 u64 64),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z440,(R (R Z5770 u106 106) u112 112),Z440,Z440⟩,(R u57 Z2089 57),Z3716,(R (R Z4979 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z6783 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 Z2509 57),(R (R Z3986 u76 76) u90 90),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),(R Z7134 u28 28),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,(R Z2848 u56 56),(R Z4486 u112 112),(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨Z164,(R (R Z5617 u107 107) u109 109),Z164,Z164⟩,⟨Z1754,(R Z7614 u35 35),Z1754,Z1754⟩,Z3375,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨Z551,(R Z5813 u107 107),Z551,Z551⟩,Z2244,Z3776,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6815,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2585,(R (R Z4068 u14 14) u78 78),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R u91 Z1372 91),Z7198,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2943 57),(R Z4666 u112 112),(R (R Z5331 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5665 u106 106) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1838,(R Z7801 u35 35),Z1838,Z1838⟩,Z3509,(R (R (R Z4927 u14 14) u78 78) u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z5843 u112 112) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2260,Z3835,(R (R (R (R Z5029 u14 14) u78 78) u109 109) u112 112)⟩,⟨⟨Z1064,Z6880,Z1064,Z1064⟩,Z2675,(R (R Z4107 u14 14) u78 78),(R (R Z5174 u84 84) u112 112)⟩,⟨⟨(R Z1470 u30 30),(R Z7401 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4749 u14 14) u76 76) u78 78),(R Z5361 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5395 u90 90) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1591 91),(R Z7470 u35 35),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z3119 u122 122) u128 128),(R Z4832 u76 76)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,(R u7 Z1997 7),Z3614,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z6746,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3879,(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),(R Z7077 u104 104),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,(R (R Z2766 u118 118) u125 125),(R Z4386 u107 107),Z5231⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5524 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z1695 65),(R Z7548 u35 35),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5777 u106 106),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z2140,Z3735,(R (R Z4985 u14 14) u78 78)⟩,⟨⟨Z864,Z6789,Z864,Z864⟩,(R u121 Z2541 121),(R (R Z4022 u76 76) u112 112),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u57 Z1245 57),(R Z7152 u35 35),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u120 Z2854 120),(R Z4582 u106 106),(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5624 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7669 u35 35),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z3386,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107)⟩,⟨⟨Z559,(R (R Z5821 u109 109) u112 112),Z559,Z559⟩,Z2248,Z3786,(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112)⟩,⟨⟨Z974,(R Z6849 u35 35),Z974,Z974⟩,Z2596,(R (R (R Z4084 u14 14) u78 78) u106 106),(R Z5137 u84 84)⟩,⟨⟨(R u91 Z1386 91),Z7211,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u57 Z2947 57),(R (R (R Z4734 u14 14) u76 76) u78 78),(R Z5336 u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5670 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1867 u104 104),(R (R Z7823 u35 35) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3525,(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z5852 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),Z3854,(R (R (R Z5034 u14 14) u78 78) u109 109)⟩,⟨⟨Z1073,(R Z6939 u35 35),Z1073,Z1073⟩,Z2682,(R (R Z4126 u84 84) u90 90),(R Z5182 u84 84)⟩,⟨⟨(R (R Z1495 u94 94) u125 125),Z7409,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z3021 57),(R (R Z4756 u76 76) u84 84),(R (R (R Z5375 u90 90) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5399 u90 90) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1598 91),(R Z7491 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4844 u76 76) u115 115)⟩,⟨⟨(R u1 Z392 1),(R (R Z5759 u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z2021 71),Z3620,(R (R (R Z4970 u14 14) u78 78) u107 107)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z6759 u104 104),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,Z2459,Z3883,(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R u71 Z1172 71),Z7086,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2777 62),Z4416,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5561 u109 109) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1703 65),(R Z7559 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3326,(R (R (R Z4884 u76 76) u112 112) u115 115)⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R Z5788 u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,Z2160,Z3756,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨Z877,(R Z6796 u28 28),Z877,Z877⟩,(R Z2556 u115 115),(R Z4042 u76 76),(R (R Z5106 u84 84) u107 107)⟩,⟨⟨(R u121 Z1279 121),(R Z7156 u35 35),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2865,(R Z4598 u107 107),(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5628 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1829,(R Z7763 u28 28),Z1829,Z1829⟩,Z3433,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩,⟨⟨Z599,(R Z5827 u109 109),Z599,Z599⟩,Z2252,Z3805,(R (R (R Z5019 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z6864 u35 35) u104 104),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4090 u14 14) u78 78) u109 109),(R (R Z5153 u84 84) u106 106)⟩,⟨⟨(R u91 Z1391 91),(R (R Z7250 u28 28) u35 35),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2957 121),(R (R (R Z4739 u14 14) u76 76) u78 78),(R Z5348 u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5676 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u102 Z1898 102),(R Z7828 u35 35),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3566,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R u71 Z739 71),Z5871,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3861,(R (R (R Z5038 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 Z1103 88),Z7040,(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2706,(R (R Z4154 u84 84) u107 107),(R Z5195 u90 90)⟩,⟨⟨(R Z1499 u125 125),Z7419,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z3045 121),(R Z4772 u76 76),(R (R Z5380 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15500 ok15500)
