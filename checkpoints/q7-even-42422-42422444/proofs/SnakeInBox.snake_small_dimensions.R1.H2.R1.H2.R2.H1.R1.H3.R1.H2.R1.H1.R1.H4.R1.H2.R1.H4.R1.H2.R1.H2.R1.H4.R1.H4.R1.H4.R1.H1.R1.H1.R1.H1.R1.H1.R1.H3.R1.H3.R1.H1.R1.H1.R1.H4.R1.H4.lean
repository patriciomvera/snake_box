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
private def s16278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351171489832) (lf 90117) (lf 90117)) (node (lf 1107989974287171734) (lf 882806691161735176) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 13503584176538181550126) (lf 9060532276)) (node (node (lf 1433739) (lf 136347495596084) (lf 1433739) (lf 1433739)) (node (lf 1468229558850879554) (lf 828750302432985110) (lf 1468229558850879554) (lf 1468229558850879554)) (lf 140203773386943) (lf 835608)) (node (node (lf 2080595991) (lf 109958008569928) (lf 2080595991) (lf 2080595991)) (node (lf 6376054867) (lf 972878685722574886) (lf 6376054867) (lf 6376054867)) (lf 3178833) (lf 109962706092076)) (node (node (lf 1400875) (lf 1117018059967332448) (lf 1400875) (lf 1400875)) (lf 15369789635) (lf 3506559) (lf 17046683734))) (node (node (node (lf 1597587) (lf 837764094731173932) (lf 1597587) (lf 1597587)) (node (lf 1564735) (lf 8781623031379431981064) (lf 1564735) (lf 1564735)) (lf 1007667) (lf 105562176700480)) (node (node (lf 1187977) (lf 136347495694388) (lf 1187977) (lf 1187977)) (node (lf 48933703852041) (lf 972878684648833046) (lf 48933703852041) (lf 48933703852041)) (lf 3178765) (lf 5637570584)) (node (node (lf 53330676293649) (lf 1117002666804559944) (lf 53330676293649) (lf 53330676293649)) (node (lf 53332287332425) (lf 1071975470918910040) (lf 53332287332425) (lf 53332287332425)) (lf 3318163) (lf 786484)) (node (node (lf 11611234445) (lf 720658412006014998) (lf 11611234445) (lf 11611234445)) (lf 128108474179749) (lf 128651921014808) (lf 15704342630))) (node (node (node (lf 1122439) (lf 94564443177004) (lf 1122439) (lf 1122439)) (node (lf 17114325151) (lf 675621313334919188) (lf 17114325151) (lf 17114325151)) (lf 2023543) (lf 136348502523988)) (node (node (lf 10000416900) (lf 1026922976333479994) (lf 10000416900) (lf 10000416900)) (node (lf 1663117) (lf 7969741125347505913888) (lf 1663117) (lf 1663117)) (lf 3309863) (lf 6040502296)) (node (node (lf 11476983971) (lf 128649974775892) (lf 11476983971) (lf 11476983971)) (lf 52232909905947) (lf 3441003) (lf 109964048269376)) (node (node (lf 12819226791) (lf 7231799291609604079624) (lf 12819226791) (lf 12819226791)) (lf 57731273269289) (lf 1106010) (lf 5771788328))) (node (node (node (lf 1269899) (lf 105559156588596) (lf 1269899) (lf 1269899)) (node (lf 46734143692867) (lf 8560036929110215540756) (lf 46734143692867) (lf 46734143692867)) (lf 136905775456441) (lf 1144039659006836836)) (node (node (lf 18143619751945) (lf 1144019866924793920) (lf 18143619751945) (lf 18143619751945)) (node (lf 1513254010252492816) (lf 747687703466000420) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211583) (lf 426024)) (node (node (lf 125355869642914) (lf 139646433230934) (lf 125355869642914) (lf 125355869642914)) (lf 14966964382) (lf 3473785) (lf 136352864600136)) (node (node (lf 12550824083) (lf 8560009900915381501960) (lf 12550824083) (lf 12550824083)) (lf 109412288176132714901618730) (lf 9060483112) (lf 1117002666804314152)))) (node (node (node (node (lf 1106053) (lf 136347495743528) (lf 1106053) (lf 1106053)) (node (lf 1531963) (lf 1044936277747367944) (lf 1531963) (lf 1531963)) (lf 17114718415) (lf 139647037456436)) (node (node (lf 1695879) (lf 6845808692) (lf 1695879) (lf 1695879)) (node (lf 7047028805) (lf 8191075027137100775446) (lf 7047028805) (lf 7047028805)) (lf 140203706269886) (lf 94560953106456)) (node (node (lf 6375858207) (lf 109957605933128) (lf 6375858207) (lf 6375858207)) (node (lf 103367511432038939215151126) (lf 1044926379995037734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424597) (lf 11543511084)) (node (node (lf 102816082665643) (lf 1117021358502264928) (lf 102816082665643) (lf 102816082665643)) (lf 59930430971973) (lf 196619) (lf 15704342618))) (node (node (node (lf 2483101701) (lf 9150485875051465343020) (lf 2483101701) (lf 2483101701)) (node (lf 69823350956063) (lf 675616915288408076) (lf 69823350956063) (lf 69823350956063)) (lf 111830139851395718072385586) (lf 105562445234240)) (node (node (lf 10134659219) (lf 136347495743540) (lf 10134659219) (lf 10134659219)) (node (lf 127557845983428) (lf 972859988790345750) (lf 127557845983428) (lf 127557845983428)) (lf 3244303) (lf 105558753935384)) (node (node (lf 105563922088080) (lf 6443155540) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933972287513) (lf 972885277557784644) (lf 48933972287513) (lf 48933972287513)) (lf 3490145) (lf 16643981364)) (node (node (lf 4228243499) (lf 5534689829625983565832) (lf 4228243499) (lf 4228243499)) (lf 127558718357668) (lf 1138728) (lf 139653681234026))) (node (node (node (lf 40134926082057) (lf 1026915279752134700) (lf 40134926082057) (lf 40134926082057)) (node (lf 175926223028256) (lf 6051252713483388846100) (lf 175926223028256) (lf 175926223028256)) (lf 8523800679) (lf 125353386082390)) (node (node (lf 1220740) (lf 8634103149472806371386) (lf 1220740) (lf 1220740)) (node (lf 663631) (lf 972878685319921696) (lf 663631) (lf 663631)) (lf 3260715) (lf 6443188248)) (node (node (lf 15235113123) (lf 1117018059967332436) (lf 15235113123) (lf 15235113123)) (lf 12765696389844702937114) (lf 3309935) (lf 125357211287616)) (node (node (lf 1581229) (lf 8559964864919107715080) (lf 1581229) (lf 1581229)) (lf 66527500509225) (lf 15301640203) (lf 139646432870440))) (node (node (node (lf 774698310208405636) (lf 109956800512052) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11953868501719538221060) (lf 999900282278887444) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 136905708208312) (lf 1144050653854679160)) (node (node (lf 10330573015638421454868) (lf 1053947873035239488) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5704933395) (lf 101166076264484) (lf 5704933395) (lf 5704933395)) (lf 3350935) (lf 688168)) (node (node (lf 56627600613411) (lf 125351037239386) (lf 56627600613411) (lf 56627600613411)) (lf 53332690018337) (lf 3219847) (lf 786516)) (node (node (lf 11363716796102272647188) (lf 7010501413119470108680) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 130857656139946) (lf 139647037456424) (lf 6845792296)))) (node (node (node (node (lf 1597573) (lf 94563771777068) (lf 1597573) (lf 1597573)) (node (lf 105015911276715) (lf 8560145008904202862600) (lf 105015911276715) (lf 105015911276715)) (lf 1144045712696787118) (lf 102263641866298)) (node (node (lf 7600842271574581133446) (lf 125351037190196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5436416009) (lf 738672807629848598) (lf 5436416009) (lf 5436416009)) (lf 3293443) (lf 6845431832)) (node (node (lf 14966595743) (lf 109958008619080) (lf 14966595743) (lf 14966595743)) (node (lf 66526426882133) (lf 8560262121186212380714) (lf 66526426882133) (lf 66526426882133)) (lf 3359063) (lf 136350985551916)) (node (node (lf 129205167022243) (lf 1117018059967348836) (lf 129205167022243) (lf 129205167022243)) (lf 107598678076773038304280644) (lf 102263641554968) (lf 835680))) (node (node (node (lf 10000343173) (lf 1026915279752036396) (lf 10000343173) (lf 10000343173)) (node (lf 106115691405487) (lf 8191048000041778364428) (lf 106115691405487) (lf 106115691405487)) (lf 1859795) (lf 109960223178824)) (node (node (lf 10403111059) (lf 864793389076840506) (lf 10403111059) (lf 10403111059)) (node (lf 1663051) (lf 8560262112390119358490) (lf 1663051) (lf 1663051)) (lf 3408153) (lf 109957605818392)) (node (node (lf 2885984291) (lf 136347495612500) (lf 2885984291) (lf 2885984291)) (node (lf 66526963769369) (lf 8560262135479863541828) (lf 66526963769369) (lf 66526963769369)) (lf 3391845) (lf 12482936890)) (node (node (lf 7449600047) (lf 666607517010395144) (lf 7449600047) (lf 7449600047)) (lf 7449927719) (lf 12483387450) (lf 94563771711528))) (node (node (node (lf 900799099506311300) (lf 9150611975841031946284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 614467) (lf 720657309608706068) (lf 614467) (lf 614467)) (lf 2040055) (lf 139647037456474)) (node (node (lf 10671546515) (lf 9150485886046581620800) (lf 10671546515) (lf 10671546515)) (node (lf 778319) (lf 882793493264105504) (lf 778319) (lf 778319)) (lf 3391797) (lf 6845890584)) (node (node (lf 29140078370853) (lf 1144050653250650196) (lf 29140078370853) (lf 29140078370853)) (lf 69825498701915) (lf 3391859) (lf 139650862661696)) (node (node (lf 1466419) (lf 6051252706886319079432) (lf 1466419) (lf 1466419)) (lf 16712016073) (lf 17046757502) (lf 102260621656104))) (node (node (node (lf 647179) (lf 109958008471604) (lf 647179) (lf 647179)) (node (lf 125907571875973) (lf 972858889278717972) (lf 125907571875973) (lf 125907571875973)) (lf 1007675) (lf 12482723864)) (node (node (lf 10404224882845061103626) (lf 1144019866924875840) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933972254741) (lf 8191210142822503530532) (lf 48933972254741) (lf 48933972254741)) (lf 3506497) (lf 15301640232)) (node (node (lf 1324114368627269666) (lf 1053967664244621402) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1585320401457315872) (lf 3441021) (lf 16643981396)) (node (node (lf 12819308695) (lf 6272640657369000624136) (lf 12819308695) (lf 12819308695)) (lf 7315742765) (lf 105562444922932) (lf 125351037157416)))) (node (node (node (node (lf 1204363) (lf 94564845518892) (lf 1204363) (lf 1204363)) (node (lf 104466155454618) (lf 972852292208951304) (lf 104466155454618) (lf 104466155454618)) (lf 974947) (lf 1116994971498381370)) (node (node (lf 5436088337) (lf 139646433181748) (lf 5436088337) (lf 5436088337)) (node (lf 48933703852101) (lf 747680006884605974) (lf 48933703852101) (lf 48933703852101)) (lf 3514795) (lf 94563771711512)) (node (node (lf 12819095703) (lf 109958008668232) (lf 12819095703) (lf 12819095703)) (node (lf 53332287348761) (lf 122058139484240) (lf 53332287348761) (lf 53332287348761)) (lf 3440987) (lf 13422362676)) (node (node (lf 1417261) (lf 9372063010803357253738) (lf 1417261) (lf 1417261)) (lf 107598678076773038304034852) (lf 9060433944) (lf 15301656676))) (node (node (node (lf 13221601413) (lf 1144008871808499756) (lf 13221601413) (lf 13221601413)) (node (lf 12819325087) (lf 8560262104693537964044) (lf 12819325087) (lf 12819325087)) (lf 991349) (lf 9060401236)) (node (node (lf 29138736029715) (lf 9150485882748046737466) (lf 29138736029715) (lf 29138736029715)) (node (lf 15772278987) (lf 7969732118148251156512) (lf 15772278987) (lf 15772278987)) (lf 3162407) (lf 6443139096)) (node (node (lf 11208532131) (lf 128649974726740) (lf 11208532131) (lf 11208532131)) (node (lf 2031833) (lf 1071975465952673872) (lf 2031833) (lf 2031833)) (lf 3408231) (lf 125356808634426)) (node (node (lf 1958063) (lf 8781316786604770230280) (lf 1958063) (lf 1958063)) (lf 57731273498697) (lf 1138772) (lf 1116987273641295912))) (node (node (node (lf 221195) (lf 102260353220660) (lf 221195) (lf 221195)) (node (lf 15235326147) (lf 7010501419716539875348) (lf 15235326147) (lf 15235326147)) (lf 1693419988264583272) (lf 136348502524000)) (node (node (lf 48929945346069) (lf 105559559422016) (lf 48929945346069) (lf 48929945346069)) (node (lf 16040845519) (lf 1044923081460154400) (lf 16040845519) (lf 16040845519)) (lf 3522869) (lf 1144039658134208536)) (node (node (lf 55528894275589) (lf 125351037239382) (lf 55528894275589) (lf 55528894275589)) (lf 69825364451415) (lf 3375481) (lf 13422559304)) (node (node (lf 1532083) (lf 7010483398720960593928) (lf 1532083) (lf 1532083)) (lf 61030211084331) (lf 105562444922920) (lf 109956800512040))) (node (node (node (lf 1302673) (lf 6040485940) (lf 1302673) (lf 1302673)) (node (lf 6912811075) (lf 8560262109091584475156) (lf 6912811075) (lf 6912811075)) (lf 69826438225983) (lf 704536)) (node (node (lf 2214846491) (lf 1144019866924924992) (lf 2214846491) (lf 2214846491)) (node (lf 12544308434414017740820) (lf 8191327236412815376420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211591) (lf 17046683688)) (node (node (lf 57727112241161) (lf 1144042956669141082) (lf 57727112241161) (lf 57727112241161)) (lf 6913040483) (lf 3359103) (lf 15301640278)) (node (node (lf 855785096216887446) (lf 747672310303211528) (lf 855785096216887446) (lf 855785096216887446)) (lf 69826438324327) (lf 9060401204) (lf 136347495645224))))) (node (node (node (node (node (lf 548869) (lf 1053967664244621352) (lf 548869) (lf 548869)) (node (lf 1107989973884518550) (lf 101164197216264) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 17114718443) (lf 9328967732)) (node (node (lf 1695883) (lf 6040502324) (lf 1695883) (lf 1695883)) (node (lf 1646665) (lf 7010483406417541988374) (lf 1646665) (lf 1646665)) (lf 140204243271902) (lf 15704342552)) (node (node (lf 4228112411) (lf 1053952271081701448) (lf 4228112411) (lf 4228112411)) (node (lf 5839151127) (lf 1044936279760633894) (lf 5839151127) (lf 5839151127)) (lf 3244369) (lf 11543412780)) (node (node (lf 58827831877675) (lf 1144039658134208608) (lf 58827831877675) (lf 58827831877675)) (lf 15369789603) (lf 3539327) (lf 786522))) (node (node (node (lf 1597603) (lf 8633913990591875072044) (lf 1597603) (lf 1597603)) (node (lf 35738356244527) (lf 8560289124092278980616) (lf 35738356244527) (lf 35738356244527)) (lf 811091) (lf 105562176749632)) (node (node (lf 1319057) (lf 139646433230900) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 999900282413105174) (lf 57730333745161) (lf 57730333745161)) (lf 3195149) (lf 5771788312)) (node (node (lf 105563922088080) (lf 1144024264971436104) (lf 105563922088080) (lf 105563922088080)) (node (lf 66526963769429) (lf 882809985938522174) (lf 66526963769429) (lf 66526963769429)) (lf 3375457) (lf 15301640244)) (node (node (lf 11611185293) (lf 855774097408770084) (lf 11611185293) (lf 11611185293)) (lf 127558718603460) (lf 136348502523928) (lf 16643981414))) (node (node (node (lf 1237127) (lf 1026915279752085548) (lf 1237127) (lf 1237127)) (node (lf 9371810785588751483038) (lf 7969669061156398088212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523817079) (lf 139647037456468)) (node (node (lf 1220754) (lf 102261427224634) (lf 1220754) (lf 1220754)) (node (lf 1613965) (lf 8191102054232423186464) (lf 1613965) (lf 1613965)) (lf 3408169) (lf 6443155480)) (node (node (lf 12013854883) (lf 136347495694420) (lf 12013854883) (lf 12013854883)) (lf 52232909840411) (lf 3457387) (lf 12885590080)) (node (node (lf 16040583343) (lf 675614716265152520) (lf 16040583343) (lf 16040583343)) (lf 66527500738633) (lf 737291) (lf 6442876968))) (node (node (node (lf 1400971) (lf 105559961894964) (lf 1400971) (lf 1400971)) (node (lf 55531042021443) (lf 855785094202769428) (lf 55531042021443) (lf 55531042021443)) (lf 136904835801273) (lf 136348502524006)) (node (node (lf 48930482233365) (lf 105559559454784) (lf 48930482233365) (lf 48930482233365)) (node (lf 1513262256791076880) (lf 7969741127546529169444) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3244351) (lf 12482723880)) (node (node (lf 125355399856260) (lf 1053967664244621398) (lf 125355399856260) (lf 125355399856260)) (lf 17047478430) (lf 3506553) (lf 139651399532616)) (node (node (lf 29140480991253) (lf 6125057697579801018376) (lf 29140480991253) (lf 29140480991253)) (lf 131407411962027) (lf 9060532264) (lf 1144024264971190312)))) (node (node (node (node (lf 1138821) (lf 139646433280040) (lf 1138821) (lf 1138821)) (node (lf 34638576050203) (lf 1071957875511640072) (lf 34638576050203) (lf 34638576050203)) (lf 17114718383) (lf 864793392096739386)) (node (node (lf 1433759) (lf 136347495612468) (lf 1433759) (lf 1433759)) (node (lf 4899512329) (lf 8560009908611962896406) (lf 4899512329) (lf 4899512329)) (lf 3162371) (lf 3489988632)) (node (node (lf 10805829787) (lf 109958008586312) (lf 10805829787) (lf 10805829787)) (node (lf 1777753) (lf 8191327237512327004198) (lf 1777753) (lf 1777753)) (lf 3473749) (lf 125355869110316)) (node (node (lf 102815948431523) (lf 1144042956669141088) (lf 102815948431523) (lf 102815948431523)) (lf 59930430971941) (lf 1138712) (lf 16643981402))) (node (node (node (lf 1409392645) (lf 94563772039212) (lf 1409392645) (lf 1409392645)) (node (lf 11732417495893935505438) (lf 5903651734897633214476) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 2023651) (lf 1116998269764829248)) (node (node (lf 10403094675) (lf 139646433280052) (lf 10403094675) (lf 10403094675)) (node (lf 118760746287240) (lf 999881586957221910) (lf 118760746287240) (lf 118760746287240)) (lf 3293455) (lf 105559156588568)) (node (node (lf 105563922088080) (lf 125351037157460) (lf 105563922088080) (lf 105563922088080)) (node (lf 66526426865689) (lf 999906875724660804) (lf 66526426865689) (lf 66526426865689)) (lf 3514795) (lf 17046683700)) (node (node (lf 7449468971) (lf 5903624711100845686792) (lf 7449468971) (lf 7449468971)) (lf 7449944167) (lf 1105972) (lf 139654620758136))) (node (node (node (lf 9740061028098951421956) (lf 1053936877919010860) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 21475368992) (lf 6125039689778361270292) (lf 21475368992) (lf 21475368992)) (lf 8523800663) (lf 136348502523990)) (node (node (lf 1237015) (lf 900825484362317888) (lf 1237015) (lf 1237015)) (node (lf 7449747535) (lf 999900283084193824) (lf 7449747535) (lf 7449747535)) (lf 3326251) (lf 125351037190168)) (node (node (lf 1351717) (lf 1144039658134208596) (lf 1351717) (lf 1351717)) (lf 12765696388194831515674) (lf 3342703) (lf 12885737536)) (node (node (lf 1417361) (lf 5903651732698609958920) (lf 1417361) (lf 1417361)) (lf 16712016101) (lf 1106022) (lf 864793387331960872))) (node (node (node (lf 139275) (lf 109957203165236) (lf 139275) (lf 139275)) (node (lf 125907571876035) (lf 1071957876316946452) (lf 125907571876035) (lf 125907571876035)) (lf 1040507) (lf 327704)) (node (node (lf 10330573015638421454856) (lf 1116998268757950528) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 6107619411) (lf 972878685588357156) (lf 6107619411) (lf 6107619411)) (lf 3375425) (lf 704552)) (node (node (lf 1324083581899038754) (lf 128649974775898) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 53332689952801) (lf 3375485) (lf 15301640276)) (node (node (lf 1387172460461588500) (lf 738665111048454152) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 130857655943338) (lf 139647305891880) (lf 128649974677544)))) (node (node (node (node (lf 1204359) (lf 94564040212524) (lf 1204359) (lf 1204359)) (node (lf 105015911211163) (lf 882780299124572168) (lf 105015911211163) (lf 105015911211163)) (lf 1958121) (lf 1026922978950807610)) (node (node (lf 1140957193) (lf 6845841460) (lf 1140957193) (lf 1140957193)) (node (lf 7047159881) (lf 7969732112650693017622) (lf 7047159881) (lf 7047159881)) (lf 3318163) (lf 94561490010136)) (node (node (lf 10671579287) (lf 1053952271081750600) (lf 10671579287) (lf 10671579287)) (node (lf 48934106603545) (lf 107764488208452) (lf 48934106603545) (lf 48934106603545)) (lf 3490135) (lf 139649520484396)) (node (node (lf 6862972516324592599178) (lf 9150639028225121796196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 107598678076773038304280612) (lf 105562176487448) (lf 15704342624))) (node (node (node (lf 11074084997) (lf 94564845781036) (lf 11074084997) (lf 11074084997)) (node (lf 140200686117051) (lf 8781388846397831544844) (lf 140200686117051) (lf 140200686117051)) (lf 1859763) (lf 109960223260744)) (node (node (lf 14161207443) (lf 8412580091001303466042) (lf 14161207443) (lf 14161207443)) (node (lf 12175256455500754599946) (lf 6125057710773940551712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3424537) (lf 1026930672914726936)) (node (node (lf 2886000675) (lf 139646433149012) (lf 2886000675) (lf 2886000675)) (node (lf 66526426767385) (lf 8560262138778398425162) (lf 66526426767385) (lf 66526426767385)) (lf 3424613) (lf 12482953274)) (node (node (lf 1433771) (lf 7969660047360073564168) (lf 1433771) (lf 1433771)) (lf 108203214782563847118798886) (lf 12886007872) (lf 94564040146984))) (node (node (node (lf 109960827576454) (lf 9371972904725949218860) (lf 109960827576454) (lf 109960827576454)) (node (lf 811075) (lf 7969714097152671875092) (lf 811075) (lf 811075)) (lf 2089207) (lf 125353386082400)) (node (node (lf 86871553228934) (lf 9371846814931498893376) (lf 86871553228934) (lf 86871553228934)) (node (lf 7449862223) (lf 7969876233336327274528) (lf 7449862223) (lf 7449862223)) (lf 3424565) (lf 139646433230872)) (node (node (lf 55528357437477) (lf 6443188310) (lf 55528357437477) (lf 55528357437477)) (lf 69825498701911) (lf 3424627) (lf 13422461000)) (node (node (lf 3959857203) (lf 6125039683181291503624) (lf 3959857203) (lf 3959857203)) (lf 136355080077512) (lf 9060122664) (lf 1116994970222805032))) (node (node (node (lf 9961593105864873607178) (lf 1117002666804314164) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 15369543813) (lf 999880487445594132) (lf 15369543813) (lf 15369543813)) (lf 1007725) (lf 12885426200)) (node (node (lf 10404368998033136959498) (lf 8634103152771341254720) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12544308436063486623812) (lf 972867685371740196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522881) (lf 835624)) (node (node (lf 95668720124038) (lf 1117018059967332442) (lf 95668720124038) (lf 95668720124038)) (lf 12986944728738332016672) (lf 3473789) (lf 17046683732)) (node (node (lf 16577454265) (lf 828753600028393480) (lf 16577454265) (lf 16577454265)) (lf 7315693613) (lf 109960223064116) (lf 6845808680)))) (node (node (node (node (lf 1335435) (lf 1116987273641361452) (lf 1335435) (lf 1335435)) (node (lf 104466155389082) (lf 1044909887320621064) (lf 104466155389082) (lf 104466155389082)) (lf 974931) (lf 1144016568994218042)) (node (node (lf 9731940489) (lf 125351037239348) (lf 9731940489) (lf 9731940489)) (node (lf 57730333745221) (lf 7969741119849947774998) (lf 57730333745221) (lf 57730333745221)) (lf 3383707) (lf 94564442800152)) (node (node (lf 14966579351) (lf 1117002666804510792) (lf 14966579351) (lf 14966579351)) (node (lf 66526426882121) (lf 127555697705040) (lf 66526426882121) (lf 66526426882121)) (lf 3473755) (lf 688180)) (node (node (lf 24741897609229) (lf 738671711003901972) (lf 24741897609229) (lf 24741897609229)) (lf 128108474425541) (lf 9060483096) (lf 128658162139236))) (node (node (node (lf 11074183301) (lf 94564443144236) (lf 11074183301) (lf 11074183301)) (node (lf 17114325179) (lf 5903633724897170210836) (lf 17114325179) (lf 17114325179)) (lf 958565) (lf 9060483156)) (node (node (lf 46732801122323) (lf 9371846811632964010042) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053955576127045770) (lf 8560027928508030550048) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3211559) (lf 6845792280)) (node (node (lf 11476967587) (lf 136347495645268) (lf 11476967587) (lf 11476967587)) (node (lf 16644776136) (lf 8560289168072744091736) (lf 16644776136) (lf 16644776136)) (lf 3457383) (lf 12483084346)) (node (node (lf 11745452199) (lf 5903633718300100444168) (lf 11745452199) (lf 11745452199)) (lf 57731273498665) (lf 1106006) (lf 1144008871808172072))) (node (node (node (lf 352267) (lf 102260621656116) (lf 352267) (lf 352267)) (node (lf 14161633475) (lf 738671708118220820) (lf 14161633475) (lf 14161633475)) (lf 1693419988264583256) (lf 139647037456480)) (node (node (lf 18143619768329) (lf 1026926274868330560) (lf 18143619768329) (lf 18143619768329)) (node (lf 130856783569098) (lf 8191327234213792120864) (lf 130856783569098) (lf 130856783569098)) (lf 3359035) (lf 128649974824984)) (node (node (lf 125905692565667) (lf 6845890646) (lf 125905692565667) (lf 125905692565667)) (lf 69825364418591) (lf 3408249) (lf 125357748158536)) (node (node (lf 1466531) (lf 720650712538939400) (lf 1466531) (lf 1466531)) (lf 109412288176133265261609034) (lf 109960223064104) (lf 109956934729768))) (node (node (node (lf 1433745) (lf 125351037141044) (lf 1433745) (lf 1433745)) (node (lf 6912925769) (lf 693636811356061718) (lf 6912925769) (lf 6912925769)) (lf 14093884496544902529118) (lf 737304)) (node (node (lf 2214846487) (lf 109956934828104) (lf 2214846487) (lf 2214846487)) (node (lf 12544308436063486509076) (lf 8560262117887677497380) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3293511) (lf 11543150636)) (node (node (lf 57727112224777) (lf 1144050653250650202) (lf 57727112224777) (lf 57727112224777)) (lf 7181475939) (lf 3383707) (lf 835670)) (node (node (lf 1107989974287270054) (lf 7969741112153366380552) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 69826438291535) (lf 9060483124) (lf 125351037239336))))) (node (node (node (node (node (lf 548875) (lf 1117018059967332392) (lf 548875) (lf 548875)) (node (lf 16711688377) (lf 972878683709308936) (lf 16711688377) (lf 16711688377)) (lf 16040943823) (lf 136348502523956)) (node (node (lf 1302663) (lf 6443155508) (lf 1302663) (lf 1302663)) (node (lf 5436416069) (lf 720658409120333846) (lf 5436416069) (lf 5436416069)) (lf 140204243271870) (lf 16643981336)) (node (node (lf 6375596059) (lf 1117002666804412488) (lf 6375596059) (lf 6375596059)) (node (lf 7986733143) (lf 7969876236634862157862) (lf 7986733143) (lf 7986733143)) (lf 3375445) (lf 11543429164)) (node (node (lf 90067113590792198824411146) (lf 128649974825056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1053967672365564066) (lf 9060532235) (lf 15301640282))) (node (node (node (lf 7158066364012550996100) (lf 900814489111822380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 69823350956091) (lf 5682263784414951669772) (lf 69823350956091) (lf 69823350956091)) (lf 811059) (lf 1026926277485690944)) (node (node (lf 1543675923) (lf 1117018059967332404) (lf 1543675923) (lf 1543675923)) (node (lf 119310502109321) (lf 882787995705966614) (lf 119310502109321) (lf 119310502109321)) (lf 3162383) (lf 125351036878872)) (node (node (lf 10805821584) (lf 9150639012831959007304) (lf 10805821584) (lf 10805821584)) (node (lf 53332287332377) (lf 7969876249829001691198) (lf 53332287332377) (lf 53332287332377)) (lf 3408225) (lf 835636)) (node (node (lf 95119165653132) (lf 1044925281758674980) (lf 95119165653132) (lf 95119165653132)) (lf 127558718603428) (lf 139647037456408) (lf 17046683750))) (node (node (node (lf 1368199) (lf 1053936877918961708) (lf 1368199) (lf 1368199)) (node (lf 1581121) (lf 8191029990041315360788) (lf 1581121) (lf 1581121)) (lf 8121147495) (lf 9060434006)) (node (node (lf 10000416900) (lf 1116994970223067194) (lf 10000416900) (lf 10000416900)) (node (lf 13557596300) (lf 8560036935707285307424) (lf 13557596300) (lf 13557596300)) (lf 3457321) (lf 125351037157400)) (node (node (lf 15235080355) (lf 139646433230932) (lf 15235080355) (lf 15235080355)) (lf 12765696389844703002698) (lf 3195245) (lf 12885606464)) (node (node (lf 1433773) (lf 7969669054559328321544) (lf 1433773) (lf 1433773)) (lf 66527500738601) (lf 1106016) (lf 6845530152))) (node (node (node (lf 1663115) (lf 1053947873035026484) (lf 1663115) (lf 1663115)) (node (lf 55531042054213) (lf 101165002522644) (lf 55531042054213) (lf 55531042054213)) (lf 136905708339416) (lf 136348770959462)) (node (node (lf 48929945329673) (lf 1026926274868363328) (lf 48929945329673) (lf 48929945329673)) (node (lf 5839167571) (lf 8191102056431446442020) (lf 5839167571) (lf 5839167571)) (lf 3309887) (lf 12885426216)) (node (node (lf 125355869642884) (lf 1144042956669141078) (lf 125355869642884) (lf 125355869642884)) (lf 139652943691934) (lf 3539321) (lf 704596)) (node (node (lf 1387172460461703204) (lf 6272631650169745866760) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407411765419) (lf 9328967720) (lf 5772050472)))) (node (node (node (node (lf 1204357) (lf 900814488306352172) (lf 1204357) (lf 1204357)) (node (lf 11585104751532957909034) (lf 855758701360300040) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 140203773485263) (lf 900822189384204346)) (node (node (lf 1695903) (lf 139646433148980) (lf 1695903) (lf 1695903)) (node (lf 5973352521) (lf 8781370837496880168982) (lf 5973352521) (lf 5973352521)) (lf 3187075) (lf 109955994943512)) (node (node (lf 10805829783) (lf 1053952271081717832) (lf 10805829783) (lf 10805829783)) (node (lf 53332287348821) (lf 8560262118987189125158) (lf 53332287348821) (lf 53332287348821)) (lf 3490133) (lf 11543560236)) (node (node (lf 129205167038635) (lf 1144050653250650208) (lf 129205167038635) (lf 129205167038635)) (lf 57731139018789) (lf 9060024344) (lf 17046683738))) (node (node (node (lf 4630683653) (lf 94564040474668) (lf 4630683653) (lf 4630683653)) (node (lf 11732696719070832476190) (lf 7231817308207136849932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 2023635) (lf 1116998270033264704)) (node (node (lf 12013707411) (lf 1117021358502264884) (lf 12013707411) (lf 12013707411)) (node (lf 127556839309448) (lf 1044917583902015510) (lf 127556839309448) (lf 127556839309448)) (lf 3162391) (lf 109956800512024)) (node (node (lf 12886220944) (lf 6845808724) (lf 12886220944) (lf 12886220944)) (node (lf 66526963769417) (lf 1044942872669454404) (lf 66526963769417) (lf 66526963769417)) (lf 3539297) (lf 105565599039546)) (node (node (lf 4228243495) (lf 6124985639985762959368) (lf 4228243495) (lf 4228243495)) (lf 7047274535) (lf 425995) (lf 900814488306286632))) (node (node (node (lf 9740205152083120300036) (lf 1116987273641721900) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12953575609) (lf 6272613642368306118676) (lf 12953575609) (lf 12953575609)) (lf 7986798679) (lf 136348770959446)) (node (node (lf 47830433718291) (lf 900825485033406528) (lf 47830433718291) (lf 47830433718291)) (node (lf 647243) (lf 1044936279357980704) (lf 647243) (lf 647243)) (lf 3457325) (lf 128649974726680)) (node (node (lf 29139809902627) (lf 136347495743572) (lf 29139809902627) (lf 29139809902627)) (lf 1826911) (lf 3482023) (lf 128655746220096)) (node (node (lf 1581201) (lf 6051225685288554807304) (lf 1581201) (lf 1581201)) (lf 15638241481) (lf 15704342539) (lf 102260219002920))) (node (node (node (lf 385041) (lf 109957605818420) (lf 385041) (lf 385041)) (node (lf 15369543875) (lf 8560145015501272629268) (lf 15369543875) (lf 15369543875)) (lf 1007723) (lf 11543085080)) (node (node (lf 10330573015638421438472) (lf 105559962157120) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161559698) (lf 1044936279626416164) (lf 14161559698) (lf 14161559698)) (lf 3408193) (lf 737320)) (node (node (lf 1324114368224616482) (lf 136347495694426) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 53332287299617) (lf 3391869) (lf 835668)) (node (node (lf 12416606375) (lf 7969732104954111623176) (lf 12416606375) (lf 12416606375)) (lf 129207784521898) (lf 94567060471852) (lf 139646433132584)))) (node (node (node (node (lf 1335431) (lf 94564442865708) (lf 1335431) (lf 1335431)) (node (lf 102816351084699) (lf 7969876220142187741192) (lf 102816351084699) (lf 102816351084699)) (lf 1949928) (lf 102263910350906)) (node (node (lf 2214731789) (lf 128649974726708) (lf 2214731789) (lf 2214731789)) (node (lf 5973286921) (lf 8191093041535610290198) (lf 5973286921) (lf 5973286921)) (lf 3416479) (lf 900814488306286616)) (node (node (lf 12819095707) (lf 1117002666804461640) (lf 12819095707) (lf 12819095707)) (node (lf 53332287348809) (lf 111063023091786) (lf 53332287348809) (lf 53332287348809)) (lf 3359067) (lf 12482723892)) (node (node (lf 8633859947400709554314) (lf 9371999957110039068772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 107598678058756990325784612) (lf 109960223064088) (lf 16643981408))) (node (node (node (lf 13221568645) (lf 1053936877918912556) (lf 13221568645) (lf 13221568645)) (node (lf 17114341567) (lf 101164465651724) (lf 17114341567) (lf 17114341567)) (lf 1728691) (lf 109960491696200)) (node (node (lf 14161240211) (lf 8633941019886220738618) (lf 14161240211) (lf 14161240211)) (node (lf 12175328513094792527882) (lf 828752502127362080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3277083) (lf 109958008471576)) (node (node (lf 3422871587) (lf 6443188308) (lf 3422871587) (lf 3422871587)) (node (lf 16644776136) (lf 999917870841004112) (lf 16644776136) (lf 16644776136)) (lf 3457381) (lf 12482986042)) (node (node (lf 1433767) (lf 8191020976244990836744) (lf 1433767) (lf 1433767)) (lf 1908841) (lf 1106004) (lf 94564442800168))) (node (node (node (lf 109960827576452) (lf 9150638997438796218412) (lf 109960827576452) (lf 109960827576452)) (node (lf 13624713411) (lf 8191075026037589147668) (lf 13624713411) (lf 13624713411)) (lf 2039929) (lf 9060532320)) (node (node (lf 18143619768341) (lf 105559156752448) (lf 18143619768341) (lf 18143619768341)) (node (lf 14966972619) (lf 8191237162221244547104) (lf 14966972619) (lf 14966972619)) (lf 3473717) (lf 125351171489816)) (node (node (lf 55528894308389) (lf 128649974726742) (lf 55528894308389) (lf 55528894308389)) (lf 69825498701903) (lf 3539315) (lf 13422477384)) (node (node (lf 3557187619) (lf 6272613635771236352008) (lf 3557187619) (lf 3557187619)) (lf 1925227) (lf 102263909990440) (lf 900825483422728232))) (node (node (node (lf 1187979) (lf 1144024264971190324) (lf 1187979) (lf 1187979)) (node (lf 1026930679425286276) (lf 1044916484390387732) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 208915397509228) (lf 13422362648)) (node (node (lf 86871821664394) (lf 9371972915721065496640) (lf 86871821664394) (lf 86871821664394)) (node (lf 12544308436063486623764) (lf 999889283538616356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3547567) (lf 15704342568)) (node (node (lf 22542605918217) (lf 1144039658134208602) (lf 22542605918217) (lf 22542605918217)) (lf 1585320401054597152) (lf 3506557) (lf 737366)) (node (node (lf 12819259543) (lf 7010510420318724866056) (lf 12819259543) (lf 12819259543)) (lf 1639370194860933164) (lf 109960491499572) (lf 136347495612456)))) (node (node (node (node (lf 1597579) (lf 1144008871808237612) (lf 1597579) (lf 1597579)) (node (lf 102816283967642) (lf 8191327221019652587528) (lf 102816283967642) (lf 102816283967642)) (lf 974899) (lf 900825487650652224)) (node (node (lf 1187981) (lf 6845890612) (lf 1187981) (lf 1187981)) (node (lf 48933166948361) (lf 8191102048734865047574) (lf 48933166948361) (lf 48933166948361)) (lf 3178761) (lf 1026915279751708696)) (node (node (lf 14966841503) (lf 1026930673049174088) (lf 14966841503) (lf 14966841503)) (node (lf 48934106505241) (lf 999917876880851032) (lf 48934106505241) (lf 48934106505241)) (lf 3490139) (lf 704564)) (node (node (lf 1351139264859291684) (lf 81372115501076) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 128108474425509) (lf 125353386082328) (lf 136354743648356))) (node (node (node (lf 13221666949) (lf 1026915279752052780) (lf 13221666949) (lf 13221666949)) (node (lf 140200551866527) (lf 6124994653782087483412) (lf 140200551866527) (lf 140200551866527)) (lf 958549) (lf 125351037141003)) (node (node (lf 29138736029701) (lf 102260353433658) (lf 29138736029701) (lf 29138736029701)) (node (lf 1663173) (lf 8781388857392947822624) (lf 1663173) (lf 1663173)) (lf 3227943) (lf 128649974677528)) (node (node (lf 12013838499) (lf 125351037239380) (lf 12013838499) (lf 12013838499)) (node (lf 16644776136) (lf 8781650096957661364312) (lf 16644776136) (lf 16644776136)) (lf 3359083) (lf 128655343566906)) (node (node (lf 12819226795) (lf 6124994647185017716744) (lf 12819226795) (lf 12819226795)) (lf 66527500755017) (lf 704523) (lf 105557411659816))) (node (node (node (lf 614411) (lf 102261426962484) (lf 614411) (lf 614411)) (node (lf 15235375299) (lf 8560027921910960783380) (lf 15235375299) (lf 15235375299)) (lf 1693419988130267224) (lf 125353654534244)) (node (node (lf 48930482233367) (lf 105559962075200) (lf 48930482233367) (lf 48930482233367)) (node (lf 53331750412361) (lf 8560262115688654241824) (lf 53331750412361) (lf 53331750412361)) (lf 3391803) (lf 139646433280024)) (node (node (lf 125905692565637) (lf 128649974775894) (lf 125905692565637) (lf 125905692565637)) (lf 105785658223678075989245982) (lf 3424633) (lf 13422608456)) (node (node (lf 1466515) (lf 7969714090555602108424) (lf 1466515) (lf 1466515)) (lf 109412288176133265261609002) (lf 9060384808) (lf 1026930672914726952))) (node (node (node (lf 1695889) (lf 6845792308) (lf 1695889) (lf 1695889)) (node (lf 6912925763) (lf 6051252714582900473878) (lf 6912925763) (lf 6912925763)) (lf 14093884496544902529086) (lf 786456)) (node (node (lf 4228128799) (lf 109957605916744) (lf 4228128799) (lf 4228128799)) (node (lf 6376071255) (lf 8560289139485441769508) (lf 6376071255) (lf 6376071255)) (lf 3195211) (lf 102266124582956)) (node (node (lf 10920940888539839889416) (lf 125351171489888) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7181492323) (lf 3408255) (lf 15704342614)) (node (node (lf 1107989974287270038) (lf 8191102041038283653128) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 13503516619794991923246) (lf 6442876939) (lf 6845890600))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 1144039658134208552) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 16644571321) (lf 999900281473581064) (lf 16644571321) (lf 16644571321)) (lf 16040943791) (lf 136348770959412)) (node (node (lf 1433735) (lf 125351037157428) (lf 1433735) (lf 1433735)) (node (lf 5973286981) (lf 7969714098252183502870) (lf 5973286981) (lf 5973286981)) (lf 140204243140798) (lf 17046683672)) (node (node (lf 4228112407) (lf 1144024264971288648) (lf 4228112407) (lf 4228112407)) (node (lf 6376054807) (lf 972868784883367974) (lf 6376054807) (lf 6376054807)) (lf 3391829) (lf 11543461932)) (node (node (lf 90068884478223274941366282) (lf 136347495743584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1876069) (lf 1105944) (lf 835674))) (node (node (node (lf 1409359877) (lf 900814489514475564) (lf 1409359877) (lf 1409359877)) (node (lf 69823350956079) (lf 5903633720499123699724) (lf 69823350956079) (lf 69823350956079)) (lf 679987) (lf 105562176798784)) (node (node (lf 1812111379) (lf 1144039658134208564) (lf 1812111379) (lf 1812111379)) (node (lf 128106595131529) (lf 909809593470238742) (lf 128106595131529) (lf 128106595131529)) (lf 3211535) (lf 1053944574500093976)) (node (node (lf 12886220958) (lf 9372062992111659581512) (lf 12886220958) (lf 12886220958)) (node (lf 66526426865737) (lf 972881979022901310) (lf 66526426865737) (lf 66526426865737)) (lf 3440993) (lf 15704342580)) (node (node (lf 3154468903) (lf 6124949611188743929864) (lf 3154468903) (lf 3154468903)) (lf 125909249589412) (lf 1105960) (lf 136355146301546))) (node (node (node (lf 1122313) (lf 1144008871808548908) (lf 1122313) (lf 1122313)) (node (lf 21475369022) (lf 8559964871516177481748) (lf 21475369022) (lf 21475369022)) (lf 8121147479) (lf 9060483158)) (node (node (lf 10000416900) (lf 1026922976467779642) (lf 10000416900) (lf 10000416900)) (node (lf 1695823) (lf 101165807829024) (lf 1695823) (lf 1695823)) (lf 3195179) (lf 139646433148952)) (node (node (lf 12013887651) (lf 125351171489876) (lf 12013887651) (lf 12013887651)) (lf 12765696389844703002650) (lf 3285391) (lf 12885639232)) (node (node (lf 1581231) (lf 8191029983444245594120) (lf 1581231) (lf 1581231)) (lf 57731139051561) (lf 1138784) (lf 136347495333928))) (node (node (node (lf 1206973497100812292) (lf 1144019866924613684) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 55531042021381) (lf 972878684514615316) (lf 55531042021381) (lf 55531042021381)) (lf 136905708339384) (lf 139647305891942)) (node (node (lf 48930482233353) (lf 105559962107968) (lf 48930482233353) (lf 48930482233353)) (node (lf 6107603027) (lf 855785095276511268) (lf 6107603027) (lf 6107603027)) (lf 3326271) (lf 13422362664)) (node (node (lf 1368103) (lf 1144050653250650198) (lf 1368103) (lf 1368103)) (lf 53332690018385) (lf 3187075) (lf 737364)) (node (node (lf 1387172460461703188) (lf 828752500516749320) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 130857656139978) (lf 136348770959400) (lf 6443139112)))) (node (node (node (node (lf 1335429) (lf 94563637559340) (lf 1335429) (lf 1335429)) (node (lf 11585104751532957909018) (lf 7969849198544423469064) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 140203773485231) (lf 102263641784378)) (node (node (lf 1695919) (lf 6443188276) (lf 1695919) (lf 1695919)) (node (lf 7047094345) (lf 6125057705276382412822) (lf 7047094345) (lf 7047094345)) (lf 3195139) (lf 125351036780568)) (node (node (lf 12819112095) (lf 1117002666804428872) (lf 12819112095) (lf 12819112095)) (node (lf 48934106603593) (lf 8560289140584953397286) (lf 48934106603593) (lf 48934106603593)) (lf 3539285) (lf 128654404042796)) (node (node (lf 129205167055019) (lf 1053967664244637796) (lf 129205167055019) (lf 129205167055019)) (lf 59930162274341) (lf 9060122648) (lf 15301640288))) (node (node (node (lf 9463472261) (lf 94564443127852) (lf 9463472261) (lf 9463472261)) (node (lf 12953575611) (lf 693631313797922828) (lf 12953575611) (lf 12953575611)) (lf 2023603) (lf 1144019867529101376)) (node (node (lf 14161191059) (lf 1144042956669141044) (lf 14161191059) (lf 14161191059)) (node (lf 127557845983368) (lf 8191327228716233981974) (lf 127557845983368) (lf 127557845983368)) (lf 3277079) (lf 109956934729752)) (node (node (lf 2617548835) (lf 128649974693972) (lf 2617548835) (lf 2617548835)) (node (lf 53332287234073) (lf 8191327254005001420868) (lf 53332287234073) (lf 53332287234073)) (lf 3375461) (lf 109963645616186)) (node (node (lf 7449468967) (lf 828743704423596040) (lf 7449468967) (lf 7449468967)) (lf 7449927779) (lf 1138740) (lf 94563637493800))) (node (node (node (lf 79174032212100) (lf 1144008871808598060) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953526433) (lf 828750302298767380) (lf 12953526433) (lf 12953526433)) (lf 17114800375) (lf 139647037456470)) (node (node (lf 1252017190694215698) (lf 900825485436059712) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449731147) (lf 8560145022098342395936) (lf 7449731147) (lf 7449731147)) (lf 3375413) (lf 139646433181720)) (node (node (lf 55528894275619) (lf 139646433280084) (lf 55528894275619) (lf 55528894275619)) (lf 53332690034775) (lf 3359091) (lf 136352327729216)) (node (node (lf 105564794618000) (lf 6125012661583527231496) (lf 105564794618000) (lf 105564794618000)) (lf 136904835899593) (lf 16644104312) (lf 102260353220648))) (node (node (node (lf 385035) (lf 1026930672914726964) (lf 385035) (lf 385035)) (node (lf 15369576645) (lf 882786896194338836) (lf 15369576645) (lf 15369576645)) (lf 1007707) (lf 426008)) (node (node (lf 1269787) (lf 1116998268757999680) (lf 1269787) (lf 1269787)) (node (lf 48933972369429) (lf 855774094523088932) (lf 48933972369429) (lf 48933972369429)) (lf 3440961) (lf 786472)) (node (node (lf 1324114368627277863) (lf 139646433230938) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 1585320401457315920) (lf 3416479) (lf 15704342612)) (node (node (lf 12819308711) (lf 8191093033839028895752) (lf 12819308711) (lf 12819308711)) (lf 7315742821) (lf 105562176487476) (lf 6443155496)))) (node (node (node (node (lf 1597575) (lf 1026915279751774252) (lf 1597575) (lf 1597575)) (node (lf 104466155454634) (lf 8560172030501967134728) (lf 104466155454634) (lf 104466155454634)) (lf 1007735) (lf 1116994971229945914)) (node (node (lf 5435957257) (lf 136347495645236) (lf 5435957257) (lf 5435957257)) (node (lf 7047028745) (lf 8781388851895389683734) (lf 7047028745) (lf 7047028745)) (lf 3449251) (lf 94563637493784)) (node (node (lf 14966579355) (lf 1026930672914923592) (lf 14966579355) (lf 14966579355)) (node (lf 66526963769431) (lf 118759604551760) (lf 66526963769431) (lf 66526963769431)) (lf 3391835) (lf 12885426228)) (node (node (lf 8633913991695749628042) (lf 1144050653250650214) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 107598678076771388835266596) (lf 9060401176) (lf 17046683744))) (node (node (node (lf 11074117765) (lf 1116987273641623596) (lf 11074117765) (lf 11074117765)) (node (lf 12819325103) (lf 7969876222341210996748) (lf 12819325103) (lf 12819325103)) (lf 135255098540210) (lf 1117002668079775816)) (node (node (lf 1220629) (lf 900822186095870010) (lf 1220629) (lf 1220629)) (node (lf 13893198019) (lf 7010501426313609642016) (lf 13893198019) (lf 13893198019)) (lf 3293467) (lf 5772050456)) (node (node (lf 6644097059) (lf 125351037190228) (lf 6644097059) (lf 6644097059)) (node (lf 1777864) (lf 1044953867785797712) (lf 1777864) (lf 1777864)) (lf 3506533) (lf 12483035194)) (node (node (lf 1564847) (lf 8559955857719852957704) (lf 1564847) (lf 1564847)) (lf 66527500755045) (lf 688139) (lf 1053936877918584872))) (node (node (node (lf 106507) (lf 9371999926323713490988) (lf 106507) (lf 106507)) (node (lf 14161584323) (lf 8560009907512451268628) (lf 14161584323) (lf 14161584323)) (lf 13872496543863466164312) (lf 128651921014880)) (node (node (lf 13745439023113) (lf 105559156768832) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040714443) (lf 972865486348484640) (lf 16040714443) (lf 16040714443)) (lf 3506485) (lf 1053967664244621336)) (node (node (lf 55528894341157) (lf 136347495645270) (lf 55528894341157) (lf 55528894341157)) (lf 69825498701855) (lf 3252619) (lf 13422510152)) (node (node (lf 3557187603) (lf 828750301493461000) (lf 3557187603) (lf 3557187603)) (lf 61030211084363) (lf 105562176487464) (lf 1053947873035026472))) (node (node (node (lf 1187975) (lf 5772050484) (lf 1187975) (lf 1187975)) (node (lf 5839069251) (lf 8191327227616722354196) (lf 5839069251) (lf 5839069251)) (lf 2089087) (lf 688152)) (node (node (lf 102265185853578) (lf 1116998268758048832) (lf 102265185853578) (lf 102265185853578)) (node (lf 102762974708232082422267924) (lf 1044925280483409956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3227973) (lf 16643981352)) (node (node (lf 57727112241189) (lf 1117021358502264922) (lf 57727112241189) (lf 57727112241189)) (lf 1859683) (lf 3539325) (lf 786518)) (node (node (lf 16577454231) (lf 7453232278088559411208) (lf 16577454231) (lf 16577454231)) (lf 1957999) (lf 9060384820) (lf 139646433148968)))) (node (node (node (node (lf 1335443) (lf 7379535393577343860780) (lf 1335443) (lf 1335443)) (node (lf 855786745484361882) (lf 8560262102494514708488) (lf 855786745484361882) (lf 855786745484361882)) (lf 1007699) (lf 105562176667712)) (node (node (lf 10805715081) (lf 128649974775860) (lf 10805715081) (lf 10805715081)) (node (lf 57730333810761) (lf 101165136740374) (lf 57730333810761) (lf 57730333810761)) (lf 3211529) (lf 1053936877918584856)) (node (node (lf 53330676293657) (lf 9150611991234194735176) (lf 53330676293657) (lf 53330676293657)) (node (lf 66526426882073) (lf 1044953873154637912) (lf 66526426882073) (lf 66526426882073)) (lf 3211615) (lf 737332)) (node (node (lf 11611234469) (lf 972858891627593748) (lf 11611234469) (lf 11611234469)) (lf 125909316706469) (lf 9060532248) (lf 139653278580836))) (node (node (node (lf 13221798021) (lf 1144008871808516140) (lf 13221798021) (lf 13221798021)) (node (lf 17114325167) (lf 828744804740546580) (lf 17114325167) (lf 17114325167)) (lf 958517) (lf 9060532308)) (node (node (lf 46732801155093) (lf 1053944574500323386) (lf 46732801155093) (lf 46732801155093)) (node (lf 13624713357) (lf 747685504442744864) (lf 13624713357) (lf 13624713357)) (lf 3260711) (lf 136347495596056)) (node (node (lf 15235063971) (lf 6845890644) (lf 15235063971) (lf 15235063971)) (lf 16644776136) (lf 3391851) (lf 139650460008506)) (node (node (lf 16040452267) (lf 828744803935240200) (lf 16040452267) (lf 16040452267)) (lf 66527500754985) (lf 1138774) (lf 109955995041832))) (node (node (node (lf 1155211) (lf 1053944574500094004) (lf 1155211) (lf 1155211)) (node (lf 1613893) (lf 8781388850795878055956) (lf 1613893) (lf 1613893)) (lf 136905775456473) (lf 1117018061242564708)) (node (node (lf 48929945346057) (lf 1116998268757917760) (lf 48929945346057) (lf 48929945346057)) (node (lf 53331750363153) (lf 828753601907441700) (lf 53331750363153) (lf 53331750363153)) (lf 3440955) (lf 11543085096)) (node (node (lf 94569074278532) (lf 136347495694422) (lf 94569074278532) (lf 94569074278532)) (lf 17047478478) (lf 3449251) (lf 128656283091016)) (node (node (lf 12550824099) (lf 8191075019440519381000) (lf 12550824099) (lf 12550824099)) (lf 109412288167125515646877738) (lf 9060401192) (lf 109958008471592))) (node (node (node (lf 1302667) (lf 128649974677556) (lf 1302667) (lf 1302667)) (node (lf 1468220762757857346) (lf 6125039690877872898070) (lf 1468220762757857346) (lf 1468220762757857346)) (lf 14093884496544902398014) (lf 15301640216)) (node (node (lf 6375612447) (lf 1026930672914825288) (lf 6375612447) (lf 6375612447)) (node (lf 5973401623) (lf 101166210482214) (lf 5973401623) (lf 5973401623)) (lf 3293515) (lf 105564659515436)) (node (node (lf 1333122667058069512) (lf 1053967664244621408) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 15772459235) (lf 3441023) (lf 16643981398)) (node (node (lf 1107986675349635222) (lf 8781397851398063046664) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 13503584176538449985582) (lf 125351036878859) (lf 128649974775848))))))
set_option maxRecDepth 524288 in
private def p16278 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d7e5db8b8a8a0314045a9c519168b15745c5434b85ce0d2a59fc00d02bd12b625684a09197004c07a42a7814200d4153457b88a6120a2bbc5490a320d122bac409090515ce097804b175205aa2b8c37f074515be20183ea894b0b2c252456983b208720e1c11d038507de202809083eb07dc0fa84368387070c5af456783a60832257c4ed048d05c625781708abf01345d48bdc89c30e8413a448d88ea13cc124425984b2095c21b404f8152013c069420185060cf20fcc48d09c106160fc842f0401016e02d8184893311ac24c4555876a2db22a9c8cb167d153607d8be28a9711ac5d243e188da0f821efc46d07bd0f7623683dc87b711b41ed434988de0d221a2c46f06890e5621d8394872f10ec1cb40f180b203c20c3c05b030d03ce02c80f2856b017415a42b380ba0aca033c05700cd07a621f81e883cf10fc0f341eb887e07aa17bc43d05ed0bee21e82fa85f310f417c42f5887a0bd20f2c43f03c9116621c845888f711ac23d420d88e208321a5c46f06950d1e2378346841f11c4107445d88721172179c43d05e511f6235847c873310ec1cc439188760e421c9c43b072515262af85528967157c25945338abe14ca295c56f0aa913d62b38bd68917159c24544f389ea13ca26cc4f509b114a629585288a3b14ac28e450d8a5614322a1c54d0a8514ee2a6853a8a6b153429a448f8af6123a29ec57b0a7913a6274854a8a4314842a443f58ad20fd2003c569000d11d62bb84748adb15d423a45558ada11d22a7c57308e915162b8847488531554214448f8a9e10a21fac54507e9001e24780068917122c0034557887e2d4a280c46f178511fe235847e89c7018c5bc419780c6065a0c9c06303250656031819480a7010402940d38086034a028c04100a113360308b4481eb018407a44c980660d8a260c4d50a9a133225ecbbb10bd0b8e28082e2896b132425a422d835a040c1058ba7045a12f42ab84e28923001c24884c097c7029406a80ce82e701140b94be1808200cc02844bf805e010425f4b7180662dc202ac03500a92f7e27a84f3049525564bc896b06a625525eec1a7174d13f62b484fc97b7072c0484123849e048a5cfc1c308210aee03282ba895706fc208407380e612ac2908549080112960398b9f094913ee16b8410894f01cc2538569091e13ea5ecc47904592f5e252807297ab082c1164bd38236080a2a8c56f0aa210a25e8c2210405012e0ba802900952eb60038073175a123a5e7c04301a604640fd41b9837210425e6c0430236034a272c10300b2139227bc55709ed139611580f109ca148425b4bcb8276057a5e4c4a700e52f1e0dc8414978b2efc1254185841606125e1c2eb069e0d1a5d9c4391765151e112824689bb15bc26e44c98a8e13225b7c04100622dba5e0c1c902bd027604e81a3039d01a602f809d034601a25dfc55d09dd2ef63938bbb8d0602fc3b744918a4212425dcc459176f11d42ad856f0ad92ed626a84c58a9a1312027c079010a013a22dc43905ce0cac22d45278a4e0dc25d9c44308b12ec62be85178ade145a2aec55f0ab9144e289852b0b01141e2b7850696cb10fc0e981e688ff112c1a9847e96a7074c0f24495892a11d22bcc57b0af22e8a27dc251000d136e2ab84bc898f15ec26d44b9887e07945d08458894715a425144a9885211d45a9854e892710a45b2852e891b15a42634003897213042468493093a13ec0014281895201ca001c0030099013e018804e8007000c14044ad8ace12b25d4cba909712ebe2b384b8975b15a42534bab80f2073a25fc09b009d01a601b8068895f12bc2a384be9753159c24e4b658af6153a29fc06516c905962be81618ade14fa007c161001e059207bc06101ed0a961528362974f04cc0b54ba5888611f45c7cb4b08ad2d36008802302bd126e23e8579093615ae2b584748933110c5a64145971e136a0a1c143028a10da22dc2f50a1a116c24c85629747110c5c94b839706136a5d0c55b09a315bc26844978aba125c2778246973f123428082e0973b11441028468973704fc0124b99823e09225cbc3d108292e56283856f0a492e4e235847e89a7134c124849709dd2e462bc8b8f8af6133a5c6c1e716cf11d45b384d2971710e422d45538aa610a2284c55f0a112e262278484970f141428ac57b0a292e1628a8b838af615625c0c3d108c914462bd851096ff086410d81df03292df62af84d2838f07340e3809096f7007c010838496f305240df819496ef0dbc293c55d0abe149a5bac43d061e0b941794b73827a04ec10e4b7180822dbe050804e96db2db41478a1896db0a341498a1a96d701e403e836096d311d42998b678abe15c209fc13d027e10da5b2c2d505752d8e231833e96c310540dc8b5f85b202425aec0af05d92d6e53b82ff14892d66020804e825b01dc0428128824f04b403c812696af022c09443638082028402842a780820a9c028435f86c602341af4b4188ea091c2b6856f09d912562b8849709a615b424a855b16812d5623a851516a715ec2b54b51887211641c9855b0a6315bc2984b4f833a11d4266854d0ae52d3622c847d169715645a4c57b0af12d1e21c8447063e116a5a2c0b501e92d0e21c8b4188b610740f248cd88de0d3c17583449197232c18b831b1199232e465832d11b12cfe46f88ef062a234222bc43908ad) (q (ReplayFast.packedGroup 6 0x48c2d580970bbe02142eb80770b0e04ac04480450086178c5448a8b14fe0d940bc82c9075a000c0b781af035a2a342408a828bc701140218013001203840628a47147a05e463345ab8b0e010c02080130012178c06285aa8bc702142eb80770b0e04ac54d804113c201144e983ad002600242f1863f018a180405f8c5e9537175c2c380450082004c00480d5018a26dc4d683ad18d5177e2eb85870bbe048a313c04300820a3c4e445df8c4e2a6c55585de9537021403b812b00922a4c08f8abf04f61952549c041051e2782313c61f04f6189a547c44f08cd0e661f983988c931924500461d8086010463645d78ba630ec00a45ab8b5626a22e9c451040a119a00acb9d0029093605f82fa802b187412685d708a2174c232801507a2165200ac08500ee04ac0048015153605d462c8a928c3b09342eb808500ee010450e8adb08ca2e7409589dd07a21872126c5d70246277c63a8adb0b3a1194547824d08262e22547c291050631840428077025601044ee8abf04f631aa4efc041052228722edc2e505e5174e02085d30bb519261e582748baf010463985d387a20aba2c6cc3103c90dce02083b11441048e4ef812306e62a3c2c6459d811202141b2458d95b6010450c858d001200542ce817508ca3164579459d97fa16721b9c9df15b6048c5fe8aa3010a01dc09589df15b6048c0208009002a058c3248a8f15262864022804302ea17842eb85d318ce0dcc54385250a5a035c26884f303ce09240e88bd09527010c0208a9313da036c55c4a8f95b62e046394649801200540b18a9b151e192418c85e10bf605543294a9b808a010c02089fb1536036c5604aa3840a2a8a2cec58f0b1a0114004801502c616740aa8ae2951f01140218041151d1926004801502c6011402180410b2e177c2fc864902aa2a3e4f180df151d31ce6398c770c8e0cbc3184c7786320c743194c738b36165418a859695b702240428c7293bf048c4ef8b34955709ec2f149df80862aac17f89de938f010c0208a1d05fe271a4efcaa30c8e2b6c102861f0b2e021403b8041023e04ac4ef4adb95460814323861f15b6165c04280770086047c0958a8895b7048c30f8647010a01dc0958597023e037c56d4aa38246010463a8a07024631d40218b1d15460a5417f863108a22e0263ac089010a11a4639c44f06c931c650280dd137d31b651f8c6d135e010c0208c6f81aa26fa636c043147e01044eb4a3f98da036c0708a3e98db293c06b8a8098d7189c08f86549813270c06a89b09633004c00480c4936b035c54f45a7808601044e389b513bd048e2c385a70112021403b8365163230240918c6a981302140448365002600240628043008230244e389b581aa26d2604c043181203845224c6b808601044ef8c091511319e2f0811f0bad2c6604285a701120d9458c8c6698d3021403b81249813021403b80130012035c06d82050256031452a4b1988c62c62291cc090a45319e228846698cb091c2c1c4f30b0518763198595023e187262bc0db01c2290255fc647023e187a2d3cc5708c608142d38abf0b66318e2c3811f0b892afe042807702562afa62fc0450082295c525817913552b8660f8b6495b30114021823b03b2080a55fc0450082276c55f817915b127ae570817913d5315e227846707a2021403b8c570256317c630c59f0b2a09ec2cb4c5f8086010454f8a0301b62b1a62ec1751435316e004801502c531661e5816298af011402182350309315605f8c0498a7065c0ec82188137044c069402f805e026a152c03505493146046807d025513fe2298484856b0ad41fe852109fd2f6608481b117b1313e12e84368137026c02844cb830e132c27483fc989b153c2a183da8a37150c28d4c4b8a7a133a624c0d3040516d6391867f017e1daa2d5c5ab017e16d21c8c55b0a620e42623c44508ad00c60188362988b0994621c37b0721106e20d841d184531062298235090d30fe221845684e30d441a2426b84d609c40124b67887e2d9a1ccc153073130f61e884669827304c1b84c3b87a20cda61cc26f074530de1fb8221090930d60f38c3389b215945c54c318a6a13525b3cb670aad30be2ad84d10aad30b61bd839298570c94614c2e705e9309e2c585af017e16e2612c2e506260bd2611c2f51843079c60fc4d90a1d3076005801b02bd306e02f806303493066005801b02c5305e03280630add2f8e2a4857e83772f8c2a24141837605040b94139836a04e20a3c147029210da09cc13902e5122e097848a8147028c12781ce95ab305c1b3836d15a9305e597836b15a5064e0d9819f0276064a5a1c4ed09de13442ae8b428af315e42ac439786f60e5a5d8cbb1068d305601d80c4836f06dc0e74c138a5215b2608c007093d303e5be84ee981b08bc605c1d9042d30265a4847a980f0de41c94c0585ca0c3417a42fd85fa0bd2601c371180314a42c040c9878a115a061c0c9001a030a5ffc22108fd2ff61e5846497f714cc2a04bf98a1a15b25fbc35106e12fd61e683a297e7153c2a183de97e3063410e4bef86fe0f9a5f6c22104312fae1c1802497d311ec5f3c3f708290d261a8834897cb016402e834b05ce14645f1c50905e92f762218b8a97b7047c1ba4bd787060e040124bc3838a2f6a5d4c22104912e9e0c683e8974b2edc22b4b79831a085a5b6c4030909) (ReplayFast.packedGroup 6 0x12ae5dd862716621e4a1b4c18b0312314a167c2bb0042095412e825b056203bc10a80f50216067c1d389410193032421f83a7030210dc51483691452110421f80210022031c0c08453146a1e3c16784ab08290b3e16783b50f0a1e741a58b8508ad28a63b784410f4e1e6c37a83c515d103260108011018e095412e825b056210dc220871f0e361c8439487230dc20d2c1678b850191250615d825d04b6240e22884368c4f10fc5dd8941120628a22ebc43f14f61e4c2e28a350c4e175c3624a7b94f61a0433a8b3784f619e2598c2cf14512cae1a88788962b1c6c3908a7b0cdd2bfe008816295d31e243d3834b15c72e1422c4adb91022b06560872695b328d444d43df97f60f7a2a0c54115a12b562bc8b8a95a30df41fc83e0958328d43914a6b810e0092486c321061a2432534c3cd04de0ab2531ca6314d611e45344abf8aba2eca2a0c5490a81220621c843d11012ab60858090955714ac2ad8bb28b8b1714358830f0d852aa605f867c954f0eb42784aa588d614ac2ad8c3e8be7009c2f94aa385f62a6e60f81ea953321ec43f892f887628d21b4c46d06d21daa481c90308da0da4495831511fd240e4818315125d1afe35f86270ced2a4e08f866e9523113c2434a8d8156031a487c32106460c3448746af86420c3435746bf8b8a1afc18b86b694f70c94313485f90f621fc42f843b06d128d6236836987de0da2514ca5314e20dac53b436d85ea109c0f3436986f62fca1b3cbb708b90b3e18582cf06ce0db456a82f114a90b3e1678b2b06d22b4242fc47108da217a510c321064621ca505c46b08da22ba167c2f114e60da452842b5859e0ad2039c3b700e506a60d48bd4940f0fbc622405b8352016a24cc4390931270e0158a20872f0fbc1cb409b8162026a271c11709990f8e1f184e293830b640df8090937f10bc10b49b983b207ea4dac0bf18491b6611a84fe8c930eec0a983f3180d18fe29884c28c73007c00681628c4f28fc50245d78db216d4365835914ed171651f89bf147e03744eb45558c9215522cec64914360a3450f457b825e06b40b544f188862e3c23d44e18af6090a24fc49f09c21bec0aa870a89c305440a98722893f1b7c37881570dc1122e215843102860e460da817281f70c4c18c831f128501ce222837907221162025c04b0c760c5c31c404b86460c443234027808601cc013804b052a0a44554404b808601044e2828d1385009e021804100e6012c141802701f6270c5b1862681f70a44042807700860494542402780e61674278802705220a5c2e280fb05060114021849f15322ab45148a7b057a138402b8a21014e2a9c2458a908b8b0b0c24f44f180e6010c02085c51385127e02189c105160a44552407380e6012c551849e89470b9c179449f893e167425180d7008a010427885d7075a27e22ebc63f017e1802278c0411435128e1418c60894311ec5a58b8a893f167425080d5093d1286148828300e6012c6348b631525122e250825109150bfe0af83a680e7167403980d70b0d04b600185a280e7167403980d905fd01ce039812d0082277450c849f951a166a096c04b049e04b21b9c52909e101ce020859d01aa31a44ee4067885a10d4101404b8b3a0104025806700e6035c06c8a0480e7019c0218041137e0a5455040678b3a012c020804300ce26fc14889b480cf167405b804b0c3a0a0c04280770b760c1c09585d70679012e020804b008626fc4dc804b0082280c147804513e6010c5038073000619640c282210bbe196c2408a0b07621952025c04b01260a442c282c31469012e14b8291008a019c2c28aff1636012c1b98ae880cf0a5c1488b1b093e2a6c555859d0522128c01382bf00ce28d2555c59d0522010c54f80a5008a2bfc24e802705062c5402e8251091613845744a9b85160a4458945c58b8a2a361b580729443025403349c1808601044e08285138526e61838596935b26b41d889b88b3b004c00480c5151a28842ce8a9b052e29d4551c28316c52a6e02089b0951b28842ce828300820a441478b63136d2a0e26c81ea9443288458c8a64944301041488b19135d277e2238b8a919711645d081e68b3b2c642ce8295052229c22cec0410b39198e1458297052a2cc2324c29505220a5c59b457382ea15ca2efc579176513d6227846485c713d417145dd88a62b622d5cc3316c904de20e81e6826b04dc09a848e85ff0bfc2cb459d93660a344d8459589a207aa2c2c28b1625138600b800909c10dce1d08c5a8403110c23d4073800601cc020828f05220a341008a1e85bf08945d141af87e22eda039c28300060cd403940fb810a232a039c291051e0a3416e82df0006277c2ce8041008a27ec02189c508ee114c0d7848106e61614331807308ba03ec29341af88261212039c045008227ec5108373035e01ca17bc4d103c9048e0aa8556802b021403b812b0c39000e09180150006118c17b82830082005c0048291050a192217bc00307a2165400a800308c6175c04280770026002409580c50c3905be26884ed0495000e001858702de16ac06b80db010a175c03b812b002a0c2c020801300120cdc156825f0bbe0bdc0628c5f0bb90bde17282f70bc7141c29283708bbf004c00480c518be17820b7c5ab0b0e000c06b80db0bbe005418580410c62191c156863904be0dc45ca82fa8007))) (q (q (ReplayFast.packedGroup 6 0xe3227dcbc709f50bee61082fa8f7705543dd485f86a611ea40bc3ef07e2205a3f3c3a9074a09cc5f542e190620b8441946bf986207aa31ec3c50fcd17fe2358443019112ae23583f10a9e12ac1da8aa50f450bce294850d05ca0d4c17945fd8796114419b84648bc70c4419389088baf0f6c39245cd86f60fbc1da83930f2214bc29e83da8a1302fc33a438d87de15145be855d0a1207ac0f38427083a0be41c6845887bf0f7c43345c9889e120a10ac445042917163d287970646311a281c25b189d13de5418474899b153c255c54307b511861e5841484ab0c4419189588023008c00882548837023c03e81ce87b70df41fc83da85ff0764117821884ab097412a82fe86db106c1b643df87f2218a171c3b508290b861fc8004859f088412342b7888621ba134c155180d08561db84588427135c26c850d08ea107c17c418b8476042e2298486819310fc5af401786a6178c60240018002032400081c902160b040d2815d1816056c0e5801700ca2f0c0c58129056e105401283cb079a0e740f084c9043a133454680b1086e07cc19a8b1504261afc49f88fd04f624a2109c33514f62aa42e28a668317019416b8bc28217000416081a50c72042c09d808d022a0aec5b98afe827703d42b4410b842e086c0ef885f02c504264df848681930764038c239042d0166236837b07de015e5b48392800b11b41bd83ef18990006000813b02120ac40c085cd000a015c21f8a350c79015e21e8a350b91001649785fe800307240008213042a001415e82cf011a03d4058819f074e05042158202800b03240e48001821201ac002800100e2016402b82c1057a28bc5188a2d050a0b8428184f704d2030c0938a2514560dac55485fc8193227442f8a8d0392042c10982150212060415882bd0192008405a80b105760b5c2448415076a062c1ef8ada83170ed415883d116f6014421b82e308be11842eb84ab125e18f2064c1c90216217c10a80170316042402c806501ea0094046819f1282097412d82bd0562032244ec079113922a62ad8517119920061e483bd1001227e600836e8217042c094889d81ea01f401082ba90bf003400880f5011a0aea1b9c4df08862d120a4c3730495005e00b81488aa32f145c54541862e24aa22dc0bf08b506f601080110189052604482ba821304240de8148892711b41be84450aa21aba0a2c1450acd06f621f8181056204ec2498a350ed604ec0de84930562060421f8a350f0a0b9c3cf873903a61e64236837d08921502249c76f027606f43c4818109261e6c3d387a90e7a217c1db87a090bf07243a684e1844a2ecc5c1856689270b9c237843f09c20ed41e886f50ebe1e6c3d4873d0f42055413281d306f21124249839489c3217c20a41bd90be12240de819700460aec04681c909c1217e16b81bf11390526084885f027706cc0cb814902760af41d3485f83020ac442f843d158122760cb802305752256221832316a60e12445cabf0afd22065c8847c90ff026c0fe486f86462d7a1b6cb8b0ab61344283836c90db11ac55546af8ab61162313c99912ee11ac28d41378a5615142ad8b7d026e11622bac56b0a2a0d142a9c35912b9152e5fc82f88a372d541c243e18a360e12190c0bf0d0d084619286ae8213060415881c9059e023415b82d705820af420a819f076a0424108832107be0e9c1e6837708660cd42a585530aea1e5c1f08943126a23f449f892907f20d6418d84f087c323845d9855b0aca141c0b084f315a20f84123895b123211e41878b75050a2cd22bac5750c4e21a648788f9062e0cb447d46278c4e30fc2ad851702c22b443c388cd0ef5189e3d1859d8ec209ec3bf45758ee6243c45445538aa6167447788f111c623642ba88ec8b3b222c2ce8c3f0ab6145c0b08ad111ce233446e459d91a223dc13d88de8a97189c110821901ea02ac1038bbb14c61ea21efc43f07be28d43b5843f146a1e3c3cf8785058e1e721efc76f0f261ea43c482e704e214642ae8bb30f4d0c861da832107be0e9c1e684330856122c2a5887d10d209ec43b454b8a96223c4518885114221b444e830f0aeb0d64574454b8a96088410c80f50162080a1efc88115322b6451a8891114e0b1c452438585ce09c2190c87f112a227c45688af058f0b9c138844315c50846229857482130ed4046807d02520b5c163818b03020ac41e883cb070a05042ce82e3087e042451a876b030210fc51a832108be118c10889b885e70bcc142836e86430c8448b895912d225f4469898286431d6c190879f0ef20d4c59a8285165d04263b7833702110846108843703fe02cc176410983021e4c084821108a210dc5ae84aa82132434084875f04ca258c13d898e85c72a6421e872710de0f7c3914109964a2cbc5828a3715a62ca408481ad012a0dac171459d889e15d21efc3ef06f60f7c50345558aaa1672482c2e706962e1c179486f946a21ba47cc905129a09ec49848e1923625b44af898711a70c3c1ac83f9167922a6454845d0ab6145c3c088cd0f1922a64cb892704f6259a445c8e111f209ec46948898442177a2a5ca210e56152c439888b04f622a22a5c44308ae152c2ad83f90a2e2224466889295d30fe427846278f52189c4b5898912ba0d642ef4a29817e19ca313c7a71656177a1b4c3510bbd0b3e03282bb002e0b3c5e1823906d1) (ReplayFast.packedGroup 6 0xc52367c6cf069e1b1a057c03d018902b605680af086d02ce0598202802f02fc00b489983ba07ea0a2c557044a0512445c5e1077e1952415cc2f1765175e10385d6869311645d983488d33222c10046978d2e0c4419586988d2f20ac18f86968a2b055c28a434788960d1c23d45838b0611f241dc44b06b20bac5d8847a883b10741c9451386b220ea002c35900090d1e2898308800b156c2ac8517169200141a3488d88862b52280c3170a0121561f983ef10a921be22582eb06b22ec45c948579522215c1b047bb82ae1eea434cc0317251eee3dd881c8a47148c1b846c186a20d4c360437b86f60f72078c46d01e11a2e0a9868a8b1b16346164867981e079a42bcb8905b22a42281c2d506c10b5e16b8503057520e608f8ba8906f0d345d48a90905f2dc4156405988760162356c0bf1841057e1d1803f02bd0c5618a88fb06321ab2358c82f12120c4c3584501888e1402419c0d506e120b6295857d105920c608f8bdf08e920be18783290d850c5618a832f0d6d20b6225835317d11fee05f8c2118551fa60f782168047007c01182ec837f08cc0df47ab817e30aa204c40908291e861a684868efb047c125463d96ee2e2a28ec46d0a39189e31383bd077e1f62313c90107921fa22f1c8690c7a178c313463d9252250c18d88fc8c4f246c187895e8bff02fc53345d781a606122e6c5cd11320d3c44645cd86a60d4444145c586620c5c351436788720d9a10dc2190436018c0ef457f80c2018c10d45758aea0c7c19989088aeb1ac418d86c283bf077c0f08024837f086c10c8063085e06fa2b6c43f171906ce1108486832b06cc0ca41bf84662dfc10d81bf09090f8e10b83e3086d15ae11984868a83110c61a453d98ca11f2297c22f03b23122293c15103c914861ac820089e30d4c18b84f0827f04fc0af451d88d611bc4bc451b83b208ec10c451983b208ec10b436f86a60dba00bc30d002d14565d984fb96a2156c21282f6883b10742c644cd8ebe1e8413d877c80e70fcc03944b78f360fcc38744ab85d60d12254c3530ef506e60dc8414892f055c0aa87b4892b0d44177448982ae05543dc441186b20d444af440188722e921f0c52717150f6e2218348872f1c34380827b0e090d2622287a485e30cb4198867485c31de413d8798858f05443fd425d8e4a042613d871c80430fbc1f8870a80230d4428c857f069200165d180ef17d90006008876f000a0004178800100220b1c12e81090562008420a83b5087e0e5c1ed83f105c10976000800508360aec12d825d04610f6e21f846d072e133421f894710ce20ca1cbc43f1296219c41c423183b2240a010c2d705760084208808b046206fc07a821a870b0fc42954005831600120b2c49708b1001600882c7000a0ac41c2893b12a2250c4a68351000205941f88836870b10fc1c2843f08da00441588001072e0fc42ff856b0a7a0f6c1c6c38d127d0e5e4178833105a0d44177857d0a2e2334415438588da00444a2800110720fc4295855b129e11141cb845904de0ef4483400580220b1c002838485c72ddc61f400587de10fc23682b1000a24ec4a1856d0a3a2334498421f83b2087a002c76705620fbc21f846d000a15142ae82e3128a18f45d942e3887e15142ae83f707c20b8c5d943e1887e15b428e88cd12650e5e2a2855d16be1164185832d076a0aa4483438d862e24b21c2c011058e11b44a58949127a0e141f8800110610e16221854101910b1e008871a82cb0f6c0b282ee82130004084401183160042084c2330912042416b840b11a20aea15bc8a908ad03c65b48c4280230044078800105e103c607882b100021ea4235843d0f261e24387879b070a0fcc5aa41af817e0bd2008c0f1056200040d7801105760b5c20a87930f121ea43d383b5058d06be158838d056e0e5c42a899313120fcc0d7439785ce11ac21e889512fe212c1f98574856f11ac21e884512e225dc4b583f3056d0e364ca843d12f222bc42b8999131611bc1f98157064612521a5c4d911b106be21e88950c4d03c60788001035e0bc600882bb05ae11820d7c2b106960fbc1c681af05e213ec20a42f186f60fbc21e83b5093e17341c9852f115a0bc20d7c43d035e0ed45f38004871b1c84395871f07c2175a1a5c46d087a1e3c3cf878510de1c2a178c70710ce1e120d7c79f10ce1c4a078c43d056203c4000801105760b5c20a83b5079a06bc17887110f2a243c25542f1879a10f417888950e121d6419384aa85e310f43c18707064612aa0d7c46d087a1c4c3d581af0b890bbe1fc844908f509560a98b5081e3000415880f106960bbc236843d04aa22741f7856b0a2a0e143ca425585ce11b421e8443112a09541f7837b071a15142ff84a905e214cc1cb425590920fc412a85fe85df1e2c236843d088610041f7837b071a15142ff82ef0a661524178839783c60e5a200c84312d20fc419185fe86970d2c40b846d087a100428d88a088032254390434b902e11b421e888f056e225a078c2b10e5623743d582e708da10f4104879f07de0014497838d0a8a15ac0d580bb0aba14541a2834b05a6041407884b70a42085420048dd88da10f44b7897b12ea211c19183ef02ae125246cc41d03c9234e0c081a491a3008c0ca48ad8a2a0e1244ec46d087a2604428897310df0fc428d486782ae01621c6c46d087a)) (q (ReplayFast.packedGroup 6 0x1044dd89a1018a00542c380090026011421f8319004e012c5cc84ef09d612cc09a80e9017a02e4035804d093a2ebc0b5816d00de09f40b0406b887e010c4d08135008226ec043806d00d6024c0b58a27097602740038a7d04a6078c247404b802a03340d94013808617bc08f83071502004c1254045808a010c1838a7e802717cc18c804109da13bc283855d168e181423185f70c82176a004cc41018a0c6404280770086010400980090256030446f4003802a0314001804b0b46163c18b89df188217742ad85650b26164426884f30a22155c19c8045138e2c2c2b98223048d012e0018015018a012c0528c410bba18ac0678617023e02dc0b740a58096031418c8447018a021403b8c410bba04ac09680b70b560c24305404b818a0c640018605088e310418485ee802b172c066804b002a02940628089010a0d942e8830b13be15645a4844708720114021846b06a611fc2508221040607441d8804500862a741d78303091d029600a804b061603342fc80a5016e04943278443010a011400985ab0a5e183a092c64f018a0c2c02280430c3e165c2a08bdd03a2159410184f310710296044808506ca18440428077024a165a00ac5bb018a0054302860906a6000a00acb19014a012c044808506ca031403b80150b360496092812d8086169c0968a5501b62912096c0d701c22a22067c0c5010a01dc021812b0c56169c08f8a5501ae2a2200ac085018a01dc0018353019e04ac3178015023e118c2f48c5f017e190a067c08500ee081430e40a582e20312025c089010a0d9406680c50086010458c804b014a033c09681718b4617b4001412d86322462067c4690c9502960218041014a165c1988918814b010c0208317123217b458e404b963202240428365018a011402181a908d604b421c844300962f742ac8b4908820d4c23f89c716162abc5ad81ad0606188c052810701ae033c09a81708883012c58c808500ee010c0208597024a237a025c04b025b03140d4844109ca0d4c18c812c89cb009c06686311702192a220c1a9163202240428365019a11043258027170218c2220c0c500860d4c00189c7155e2d6c06b85a283532c64304864f018a021403b80430082169418c88df0256081433489df0ab6141c62a8642819b1144066804b019a06a432540cd88a2173c06684410c3e033422084e5018a0d4c229862e8883318c22085508a23159427981218242092a272c4e5010a033422a80450026223411085d689cb0334062844108a618bc2d28309823e1542066c441018a178430085fb08a618cc066864f0ca216941758b470a02156c2ac856301de1344288852906120dc406a82ff16ca186a066c6330bf6180406285e10b76166444684a10362091422085c1168e158c29485590a22156c26882eb0a020dc418480cd01aa2d9427245998b32167c220842b171612842ad83f707f2145c2d088cd0c770ac41f34633809617822fdc0c508a617ea300c453018a17e430483530bc20c5c30080c50bf218241a98045008602240428365153a01044fe858f01b631a456146018c02188e1d88aa68c3b049430e4611818a17ee44e835306a219122f6c5a506a6165a2f0c4510b9d166e33483530c950f8619183e08923035c06a89e084ab11c40e9848e81d7025c04c80ea82c3304402640c58bc2011402180130012058432c8003004e18cc1e886470bf6166c31d80c5017e0c1c51e80430082291c0bc89a882c31954445849104aa17b43118413088a11642b284f30ab605840138633079a194c493865b0c221abc0b2461189320884112861103b2085c0c0818d06f6195a357c2210d5e184411284ff0cb51abe2ee81d90cb6085c1fc818d0cad17b60e482558caa009c3198491079a194c1bc8445111617b41f9825489231954222888b09221aba493c2cf09fd12463238455125a1244493492d804e18cc02082ac924f141c12f85db0c75248e2ad891b8a0e176a320c25f0559124602581a98c820c3432c412f825e12442bd4103820606a21bdc3ef06f500ce0198b9a82df05bc5b246ad936a074c356486790ce22ba48cca67140a035c55045798af230fa48bc3f91641198e3318a150512287a487c1f3086d24364b2898b069e25e2269c1d3044a134a485c08114d524261c1815b074901ee03d8b56920f06941d381c507060dfc0cb490395f6287c0ba8b0c920306940e28196910308944408556833b060c0ce48cf877e233a47dc3bf121523e651f89d718de26ba1eec183115a312c1ee420f83a6083a47bc06100c608723f1c2250fc523c608e821891df081c58f420f844a083a476c0750102073a405c3c9077a202a106c18304190d8e01a8362909f0dfc1d2884f115300fc1d1408b81162eaa0dbc8a9036d057e2098bee827b10cc09e815e91cf007c59f48e388722a9246fc8df14a626cc06d8a4291c30ffc27484e691bf23744e280e1150d237606a80d713b923665e781fe882310444ab835312d9134e26981e491a307040b948af844a09223f1c247181e155a2bac923077e1f8a178c2f10ae922b60a88556915301ec03c8242909f0dfc1f68bcb0749211e0ed88a8892710e4249483f909e211c1a7883e9153077401244a188861282432cb0115d605d450243df87be219244ec65b0ca20d3c32746c3877a1efa18ac6c10d920d6436142118422) (ReplayFast.packedGroup 6 0xee440441718426079c21084270a9505be0b781708a5f018455640fb8b9a14bc44740e781f6039a2a3cc15015e0e9a2a0c063138113ee1bc815509f514be45183591109148e1e880e888af30bc22b451f979a080a28ac5150dee0edc379451587760f143d145118f761f240a98155103912ee423890e84d70f3425d890904d501160c6804489fb215442883f1132513ee1dd839489170eec24544f58e9e1e5408f868489df100c24144b388ca0c2c25944e588de11c442d40f1887603c207bc11701ed04de21c81368997132c43883c90f89002629284ed023e2e64004837089970efc36140dd81ba26a225dc4bb07450946128877289772f5c0ae83a889672b846144125824a1a12256ca5709222a2a220c1d307b30554245418787b2061a1b9c127095a11041f783730cfd1106061872708822eec5294373818616d4529811f0e91083e1b9820e81ff03fc5ee44ad8f1e0fbc3c941c1840e0702253c4410f2512763a0811f0eb107a660f81e8892f0894446430f882225ea179c30f05e50e360ee838c833b112c42f40f387e20672020c3c501e500ce020803289170fbc2c64213887a084a06cc0d911b90f0e1e1880088ff10e421f889685ef0bdc14a828d050e284a220c683023e1d32216c173027304e41c183a48853114c28d81d9047621fa0fdc43910d903fe5df88ae81fb03fc07e857881a7114c0fd80d303fd109621d843d11fd10761378bf48423084435888fd0d720c7449441fd8d7e301a0e0c1fd03fe07040a141bb887a06ea20cc439177105ae21f854f08ea14d426c816a87270fcc0ab853109a205ae0b58392880f0cb45ee4401862e277a1f6c22508fd0ebe05f874285c70de4226842885bb0cb416e835505c509d613783a8837b0edc22284b8807b00f40de827485770aec162405d88061b6202dc05d00b50eb603a807f02510eae042812715910db61a88522857f0fb415f81a4844710444c6421f82aa0db40f5417b864610020bcc15503a612e20bbc3ab02ee088c0bc836b13d505e6572817913dd05de10f817b02ee27f41b589f887570eac55d8afd06d62bda1d5c3ab075a05d4562836b161d0eb64f0836b14450eae62e8b08871b0bfc606822f0162050410141f7880e07da1b6cc3107290cc605f872081f703ec1b6832b066224a2096c12d07190db607d895f01f60c944984365822e140a1aec42d086a07f206fc45110fd029605280de800b0bac0024343831a0fb2199c433085607ea184c5e314cd0c1e1838a728287050c0b9430586fe0e9a0a3c147032d0c0e02080a101210c060d584ca819f0b5406742f785ee28541488b2885ef0a141458a18859b0ccc19686b881cf19dc33e83230d09037e56489d701be2a02072c0df01ca039c51d42c78cda1c0c05f86fa856719bc0aa866a84fb096c5768b0302ea282212dc25b02f205dc4f3425b95be05ec4f942538d021db405f872484a30c84395424b827a003a10dc21b0cd5090e10f8223956605e44e8421f82f605dc4e9421b8dde047c372420b8142014a0fcc4f30a8d00562d78015184e162c2dc832b06d9066e0e987fa8263019402f826f0589040e0e98866802b00542d481030b5e05ec2ab84d70a1a162c2e385bf18aa16e2081c10d0b61016e16684a6802b016c040810d020616bc61385c70b7200542df41038c2a17541e08a690c1904065da855680b7016c040c07500162d6202dc06300c2088c02d823b043d016e111820b04360eac1d684770102017c0058063003601841da8a8f02e6058c4f189f1139e269c4ff8131033604044fa810303f2016a080c47703e212044de810113f9082e0058063003601841da865d0cca18542e986290bca058c30181550aae27344f284d1041612ba111c08100fe0ed408682230cca199c30a85d3048618a411280810016006c0b985e502c627d40bb89e8844704341da83ad04960eec2f3808100fe006c2e9824302e617ac2ea822313e9092e040807f0036197c33086130ba6090c312822502e627d2086c06300c215a2080c061139e040403289f704a20b34183834306ba043428f42238016006c0b1806300c2089431285f10bb205544e6820b13c9086e32f83bb0bcd08061128583115d078e0a0848b07d106ce15c83e683530bdc212839482e31f0c44d8153102905be24b82c7109105b60aa86f682d710940f2407787e601da0b0c18d181903c61f780f0826b02345b0412d86460cac36841258ee202fc394410d89fa0aca07cc3150d9e1b4a079c155105503a6201841481a7090406940cf84b60aea03bc15700ed033608b88f0818b110c1f9851481830d4410040bd900a1f1c0ab87b8817305440a988a4814b31c407380db1541027e3c88681023e1d2a04ec09f021a04aa049c7630eb20d443ab4089813e04aa043c745023e19e2042c7510f2e047c343407780ee106420e407789f61162037cbe3172501b627a830b0a56304c276883680d70c444918bdc8087010c10d80b10049013605380f901e5012e4e184ad0a9901161bf83e8804f100c1f44003800616ea00acb650027307c602400984421e82001c003010a02241b04003802a31042c380c50006047c2d9400380060024062834f0c4100260018307000601dc042812b008a00542c380090086010454089bb002605e410384631515004e0018077010a04ac0218301060a)))) (q (q (q (ReplayFast.packedGroup 6 0x7820cac41d06fe065215bc317056d0d0e5f88433068509c6186835305ca06741a3857d0b02141c2948833184908f611e812281cb10fc27b40e38ab6156428b8b4904e1037608781111521036646f80e501ba036407189ba81bb039406e89aa81af29444ed80d7150901ce35a86b300e61a52234c45108d1126603484988b3705044688216844701a411144e386a2138a2c6c909004a05742c643bf87060efa16bc2d70905164e0618a79161a0944311825280670f341de841d0272239c218842b006629a2281c45308062db42418bef0482140a2b9c125018615ca2c7c1730046050a2c5c26d04e6163a2c2c43d087e21ea2bfc1f7082915de0aa8153101915d60aa805886bb1c9c0aa872702ae1eda0c2c45106ba06121a7c34f0d12055434945739882088c53b40df83b208bc06f82fe8aa3165c1b08c408a3f0fcc28f454b8b4a067229fc1d916f1147e0ab8056869f055c34541b3869e06ca187c3f3061d142621d83f302ae2d3a1e9c45507a5128e0aa86f484e30304251827089c70d4c3ba44cb856209c2238c23b08e104de0fd8251026e105c21088ca83bb02fc2c540d183ba034211ac46f0aed02ce11a80b2896f0b1c1f985b4895b03ec16f400396d6000a1f1c1d907c5128e1fb863a89230f8c2088428890f0b941094471880613fa22dcc0d05fe050404d8184885b22645e68184857f063415f43e387c60862208c1410fd1103e19384a281a3114c068440d8482168a068c24101a2080a1a7c40f081a024216ac2d50eca0bac3b3430f82a6015a16ac2e705ca1dd20e0c3cd03810aa662b8c0885470cfc2f188de853f0ce415440db81b610b44db429d94222b3c0708a6c80af10ec02b429b85aa0faa111c41104460c3c1a7896681b712b407080db148d0a6614c866305460a6c14f8a128533198c22d829d0532286a22dca1705422cb2216c4911391108e1c183a68817102c2c28a0288170a441428a0083ff23440ff42f988460be21e2c3f106cd0efe0ad83a6800314fc00043af94520ebc35443bd879a09d20bdc3f102f50dee284871884ab08e42714213887e09520d5c37b0425061e0d58186826b01f409a4139870204e206fc20501bd01be235806e82f30f140bc41b5836a10b2021c57f00850e7e2388b66826b020c09a431b894e0fbc178c7490cfe047c3c742ed95261c82154c0e7163d046608d8119090d0706204827504de0c6c20e4021804212da07ac11701e904e613683a28167114c28f8c4080d315cc034826f038215cc15484cb027202ca034c573055201a40e040b3802a0aa42b982f10296114c22a83b500d20e7c01f826d0b1e10dc059822109920cd42aa859308b502ce22982ed003e0e4405940698aa20ed41d18381081201a209cc55108a6165c11a8c41002a0ed41de803f04da07242c7813911ce147a1dec3b507460c6e1c08068838315cc1da82750996115419a857305520c6c1da82f10c4e0e942d781c101520efc10385fe83831154154857307060e44219843103810c6e1da8015074a0e0c1c8843308a6165c11a8c410406147c06881c68383114c2a581c080d301a415d423f847e102c27f42af86720aba188c37f08390bc631382f10b360c4447d42f187920ef418d87f285530bc42b98455076a09bc19c82a888b7233c3ea413d886604f2178c2f10b4e115422d82070b6115c65028a6701c22b221dfc571077e0f2435a45718d1a0ef4348445b8aea0ed42b985a705e2116c1b184150aaa0fdc04984a088b70bc41d483a30ae213241c1866317822f742ad846b08720574295845b07e21d7a09cc139178116c609380c314ce2b2412983bf043516be00a83b50b1b0ea4136858c827b04f41d24575901615d22d4cb7b015907e60fc85648ae70f0c37883bf0f310f0e22a851486bb0d740a1437b878615cc1e1837b0fb9169e22a833c8aa7154c4aa45a5923615f22d1c23f012108de11b82390121168654f80db1405167e0ec887f0431166e3ed83110fb1166640b87268657110c1a8863c863f0cac350831f10ed0cae188832b0d45165e62082d90db1164e5a18246893711ac24d459188d611b44ca4541844221a222dc443101a1a54412845b104d14ce0a588d289f703243b144e383b2045c10c43e38136080a1c6c3f310610dee1df891c8307060c1bd41e183c21efa171c52b001107860ab87ac81930b8c064823308a607646068c41071a050428f40f589c603d40f083e2847b30c427d40c981920b8c212875b047a161c2b485450a661c6437381550eba0eec603423d889e100c1b28b6d0b9208f420d83608007000c2a0452f800614ba135c00304d512ee00184ba83ef000c0fb4135800604d22c7c003108d077e00181de8b1b000c3f3456f80062f0a0e1c0030385071e00181c68123000c048402580060092064c2e30eb61d542f18761088e03241f983ef0ebe1c041b2c403174e0634219842b0ade08741b28482819315a406487188b172a6c4da458787de1d7a171c753084a1cbc3ab875b05ce15a438c86e703a6048c3ae84d905c61d522c1c123186219220f4c2e7017e07a40d74573878a0edc3ef402786fe009a2b4c46f0ead15461da80e88a9f0b940dd454d95f228740ba8b0a8a9708d4101424384862aec4f0817515890f061bc821e8427084c1e08991078e24821e0c3c10776247a109c7e1100a) (ReplayFast.packedGroup 6 0x85621980b3816623b201dc03b027d00163aa8763000a1d5a102c4c906c60e9a0f3c3e70ab601a421c852b03f611bc3c6413b8696105c21084b880e3076402c875f031a01c409d41c186261292097c313025d06fe1898bac800f0c4c00341bd86262f220cbc3130501062e47c868482b720340ad882b103d051e4858172814b0294342806907fa2c7a08bc20511e9045608a8117152103d623b806d0eea09ec3c34023828e008c0cb406d8f1a06f403680f50192148c4b98523112e1fe40aa805d11d6114c23888c50aae1344276819280db1e340de80f5019201b41da83d112ee25cc3fc8575112d01b63c681bd01ea0324036897312ee24ec3d1895707de225c3fc82690a6e14344da868480db07dc03640f782aa122a036c44f01ee01b41f788e5112225a43658009126d01b6227806d01ef06fc393406d88da01b443088d70d562354356818b116101b6029806d0e421da4364825500061cda036c06d023e19ea07ac0f50eae09ac07b88eb0d0a25b444b8009127506fe4b588e91272002436640d1879a2424204839101a103d607a81c9006503d648a886b089e118448886e707ee100c0e48913104e079c45b8233037e03d42b541bd8eae06f40e080690f0a01740e4807710261ecc2ba8844837b0c0422e8069037a218444884e51126114c22282150aca13cc0c9872707de10620dec069037a2304461844508ae116a0dec1d30f0a1bb40aa81bd0f0d0c0622a830088bb1d5c0e0c3110381116e22c855b09a2155c39a445782aa1f4212ac44f00121ab44a941af817e06ba117c339045d004e00981ea831708ec0c5825510ad104608f876884d30eec13443ff883a178a1fdc2070186049c27a841084df0ef413783fe86ab0d541fd869887cf01a41fe845c8627170c2d685b70b1202fc5f283130b790f0e22883b6861315645a483ed0ef50ad628088cd01de0ac41a14275862e0d4c2788579036209d413d827784ee0ad203bc07707860f9c1f983090e3d0f9e2e280770e410aa61f3872081af0aa406b42ed85da1c5a208c125149d0f3e1e7872085b30b643d1430f86f20eec18741fd877607f20cac411032a221a208c1550821111e59c83b1160d10f605f8a9a8853052c1de441182a220f21ffc3cd105d000e229851b047614640c58117000612121fec45501cd0f9e5b2873687cb01a41f284e307ce238c1f8855287cf144c42043e58a3a01a441f83c5121900ce0988032817b099405e43dd817e037a1e7c5570e6d0dee1bc851e86630acc362401187ae004210fc3310ab22d2436082ef0d0103360aa81eb043e033426b41a98a6205540d443478dd202fc3704249868e092215bc0f70bf909d622382b681ef0f3c13a40f581ea03da1a7c1ed08210d2e21c834a866301a45d94305833e085a167c3310ed10a7611b853e84eb0d3c13a426b88561072068c26b01a215ba106c2410add064e1678b6c804f100c0138bef057a064c1824183830630dc10640db81b607c414e4139827216321b5ca6508c629c21a7c3cb04de20ba183c307148107fe10381fe85af0ebc38b40cf819e0b5a199c07f0aa10c2623783668603081c214416182c22cdc12942ff91520e9217cc3f102b90b6645c8925105221cc3f081e786fa079a169c44708ad0b2e224853c8583104c1f442af8f461fd413d87e0854717f4103424f8a22201c4298151114d06461a7819081b3036433a422f81ce299a115c2e701c508161ac88e483ef08140e6c451187906ae1128498832b1f040a9881083231a7435281510d1d063e49586c5064a2562096c7a304a604b4533417585b212045cf40a9815202ba076c4b101d901de034807682e301a42ef40dd81ba04aa0b0c37b0ea5044e52e89b702ea2982083c3550601037e21e8170819b143417c40bd817e2a8a039c353113e0672029c43b0b09012e19f8308806b0bfc606818f0322076447b8161045e091402e8053006a0f940ca80cd039a071c2978113017a127c0618069001e012c0398a5904a212dc0fd404b957a2a5c52f804b058228ca05ec195181a0bfc117803507ca0764066816100a6003c0c8818101be091405c80bd00e6030c0928a5e817b2b9c4d1824f017901ce10483d5020e01ca066c8f7019a071a083c1b105a62f6423c88e080e706c410483d501362a54083822b09ce13a403982cb15e901ce0ec8072832b0ae401a40bd956e2bc4577836b11422134284898080e706c41ff83fd08f2166c1d88ae4806b30340c881d90b3608bc01a842b076e0cca01ac3e7039a01cc25f8b59006a0b12039c405181a063c17f852f0826076447b81f7022e026c029816101be02f412f80c301ce0ce4157857301b2155403940bd981a06440ec859b00a6017406f80e706720abc2b982990356024c2c9405382c20dfc02983e70826213a029c1cd02c2303405e8191032a014c06182bd05fe026c06f824f067e0a8c17b8674817b08bc22d40b9817a0f7405c848910350f7640280b910a10d2e23a834b083108d6175835904690afe1bf82bf0609005e08f8016801302fc1928009035f134428381ae83cf0fc41ee41af83ce109c0d743b783b210441f14165844a0edc0b24347844214fa062c0690189057603481fa81e7054407984c11159056e43a8557117504ee0c6813a804b05740ad8024807f11441034039807e00e448041e18aee)) (q (ReplayFast.packedGroup 6 0x15fa038c225091900163ae8005012901be110849a800b026c0e4800500de1d02002c09b000a07243a040058dce01c438c8005056e1d6c0aa8755048a19d4093849d15720c643ac4071800a0adc3ad83bb0e32055400282450cea049c24e8abb08c62ad2037c005056e1b9c3ad83bb06f2112404d8091000a0adc3ad814b0c72109438c80710e5e1d4c3ab8093044a074c173806e81371b9c04d875b014a20342b4830e814b1b9c00282b70ad21d6c1dd837b0e01026e15b8004812b1d8c048c005056e0322002c761000a024421c856907ce156c295875f07e21c02048c0910eb60014006875f03921d8400e87630e5e1d04017875c812300143b084390ad20f9c2ae85870a89001600287610122025404d875b01921c043b0806907aa1c643ac8741014a1cbc29f80931111029622183e70ab22d242ad84d100d2155c16f84e1035605940a781068137001427d409583921d8400280c90eb6024401a83e70ab6134403481e102b5024603b875a800b001438c876107ce156c26886e70a4e109c281837f0ec21d8c3ab80e30eb1001638c87010ec20f9c2ad84d106fe00041d2814b0aae1cbc000837f0ec20f9c2ad84d1074a052c0f281d10a060012047c1f7066d007600e808f012211b403a84a30e4d024600e808f07ce156c268843908a614ac1f787270dea055409181e50e7a074411d8490803b023c04884550036000400f801d081208340854091811e0f9c2ac876b0f361e641be84450e461e14173821300061ce2047c3e70aca13cc281805f011e114c0c98748811f0f9c2ad84d100ee023c04886f30e1a048c1b2873a8123023c229844507ce1594279805f16da11c411082470dca05e4396408f80be114c390840316da10542418221076a0d34392844508b2159427982470e860bb41f0407588e611b403c872680db0c9c1664065867623ba031c3f10a4e1c9a02fc09100bd018604681b280bf017423b805f050601b4237843907ce07242ad80210a55017e0e483d308aa01a42d385e3001e127c57d405b8e7a0fc437e40518e4e0fc437d404380d20b1c1e28bbc805711ac4164025889a121a00ec01f001a000448481c90016006400e8075075a051c098805100560cd400a806500be006403180610bc602bc012402b80020ea40a5802b066a0a62015c0150c1a1d5431b85f50c6a0c5c1694025961a28e45888ab116762b745998a79012a00ac0d38133020a029c02d401f86be007c000813506c1007e00089090722012c1af801f000210bc20a8175121207140b981c901a20a8c216401f80020d7c204807f06c10036006800306bd00360218001001a0e8c0e481d9011e007c12b8259046207d40f98335040a026a00fc23903b2043400082ff074a072401280a5043a02d405880ab046212ec0e5801f00d20ff419c8b1e814b00040cf83a48137049c052408f83b2000400683050749010e20e800d8866023c10b8189070210ac218814311ee0004484800d0086080a006c00d0271023e00181c9016e023403e812b011e10ac2198431000224240a182b7040e07fc46c809b001a08745ac819f04fa086c5658223159902de0018001037100be1fc81aa804f0fb438e40018002067c0138001073a0b02013c00107420e74017802707ce156c268814b076a02dc0e881e50e4e1c9416a8492816f114c21b81a3019e0b12025c453038d009e01783db039200040a583e70ab6134401383cf0ab22d2428b83b501a6079c025855703ca07ac22d8427097a0d4406083d70689012e1f3855916921c9c07d80d905de0f7c184885c804f00bc1f3855b09a200040a583cd0796072400181d903960ff45f08027066a0d7c02580fb03d602dc103857101f1012e1038b1c805f0f2c3d183cd0b39007e5f081290315000600f80030392007c0e5804b074e10cc01382bf0702000421583bf07220f2c1e683b507c60884162802f0186081c1fd833f0bc60eac2b883150bbd012e08080c300950406001801e8097007c60d827304da077c153839b079607240e582bf079a009c10383fb07fe0cfc1d5804b177a2b242b8867705da087c554402780f6314429781290472086200fc3cd02020f2c2f1833d004e108c08881c908260e0c00f8547040e0eac117812d122e2ef2080c101120e04044808111857a057a080c2c3077e0f34013802f07960e4419a82f70dce024c2f1835f0a99009e1e683cb067a0f2c1e685e308a608fc0e480270202163c01181a505860bdc373820710c90406153802f120d036603486990e420d4443081ab10b5034e1f3855b09a21cac2ab873e816704040be40918392006a03cc0690275019e2378544807710fc17140378ada109c0dd401b856e08cc11f8037003600ec069805500fa114c20983610905006e00d801902e602ca01bc45301a601e41d08435027e00dc5a6803b00ce015403e8503057501e6219813d00cf0ccc4764055847e02442cb841a8077034c2298033047e01fc03c82410216044408d858f0406019c2198055036a0e8401d82f701b106d6219813d8b160e9a02acbe100aa0e9a069c453036a04f406981c784822f4c08540d3842a102411f83030066000c20a83f7036a178c28180d311ce155437382d900d2240a069c033038e06d410380d3053e092c034825b055d071e20481c7042b06d400c8c1d042a0e92119c0330669) (ReplayFast.packedGroup 6 0x293452580d71492025c014855e80ff090c17684a7013e03dc178400b88a608fc2c781cb0392119c06e807f1832020442b8221001500b6034801d0a2a0036006805880330eec016400b80160064063801501b6309c089866a8137274c4ea89cb045a276204cc52307a2113c15b85a9015e0ab203cc1570aae13542678543098e074c0c140758392019a036c1cb013501ae26e84d10aae14cc2b3402f82d60e7c1dd802e801b00340644069801a1e72033c00d07f50196006859c80c700343d1405f801a02e202dc00d024901460068606809b00343264045801a18b2021c00d0e2101060068618805f00343e9402d801a1f1a013c00d0efd0096006877080430ee4002401d801a1e9a008c00d003613f2006c00d003a0dfc20e801d0022000400881c9008a00141e4806d08aa019200ec01d0022072404c8021018202643cf402181321e7c00680110a7e08841f3856509e602640b88247022e236a008c09900221c8c008872104de0014006837f00d2140c1a483d500661cac13a822b10ed004602280110042054404c85b5008207aa010c01101321c2a008c00d0a0600441bf826f00660014022815107ce156c2b084c50a0e01a40108773081e0a2c0bf4021808a054403c83e70ab613440f28427001a038c01087768023004402f83e70ac609bc00287130e121c0c1798704802301a4006850306921594279800d07aa0264389870d0dfe1c240fd83550242034c1fa8227045206f2006c00d00220f9c2ad84d1008a0094013815100ea07ac0e4826f000a01b40214027803a00340e483e70ab22d240678032804b003400881c907ce156c2b1801d08721c9c01282f9101e1c84137800505e62042012c72714160e1440e400d803a0034012872b0e2a0f9c01287210ab22d240138716804b007400683e70ab22d2401287370e7e1cf405583530e650096008801d008a019c006802d00020f9c2ad84d10aae052c1d283770ab200bc3d28773004a1e02017c01d0022019c00683e70ab613442ab814b077a00140368045005a00041d4825f074a0ddc0a681990ab201a42218213005e1d0c0358744805f0f9c2ad84d116ca03fc24b820f035613841a0804d096a061a016c3e70ab6134402d88ad0e1e1bfc389802f0e1900360338011003a0114052800d07ce159427985591692156c28384d100d209bc0028033064e103c614802d04c2014405d80cf07e2018c3a687a90f260754090824705ba089c11481be819f1c3c3898709092a1c32052c011001a019c38183f10edd00862ac8b490ab6145c05280ce8023004400e802107fa02642c8806906cd004600e80990f3e0264008879a8183030406c87488183026439c40a586b212ac1eb8520802302643c78069176615645a4855d01320574052873903b200cc00880c0814b2ecc2ac8b49013207243a483ed0ef1011606880a50036011437c40a581fa03d43778033014a01141b287f6808b034407d80f50dde00340198351008a0fdc34c84a1076a0cb407c40fd81ea003406840fb80661ba4377835101a2110c2358323112a128415883f717de01a437a817b0dbd03e61bf8c39000903d604c86f101ea1b8437180f9088602dc2d540f9803a1be207ac6ef06461b843e68069003a1bbc19187ed065a0014214882a81a30264378409b821a0a7404d82b9080a0b6a04cc0d101ea072400e809901a203e41d7825101f6034c11082250a7e029a07dcaa90ed103e60618455040e08ba053c0a70ce103d606881c908aa007404c8069040e04dc09380c3070e0fbc18d8bbd149d03660fc83e6813303e407a80d1003a00cc39083e70ac614a42ac8b4900d21cac06980c1044206c429f80330e42030406c831f17ee0cac07e8099038103e60e480d081eb1c9c1f7806787ce1574019843900cd036606c84ad10ba09ec42c40d990c609ec3a240d380d20da401940cf8ab22d242ad85170a420d6406781b1174503461f3855b00d200cc23780d107e60e4c18f836681a300cc1f3855b0a0e1a5c1638c290e05033e13d8277095503260b68728818b0adc4be40bd85d6067441d857d01de145c2658342816f0d1c33540b585ee0aac0024007800e13e2058c43b071902ae39f82ef0e75029e39880bf0e2902962008b850569026e086853f031a0a740e1829a8127102c0024077865e001201ac265000900ce38f8035056e1e1437681550f0600cc33d811f01ea1e342358093020603940f5873507de0fcc268878900ee1c1a049c0930cf501de2768248806b00d4019c0330e8d00d63c1878b006a026c052873500660c043c683e70ab22d243c280770e0e14fc5ff8774814b026c281878d06fe107400284070ac61d9c1798774813700d423f83e70ab6026c39a800d00361474295878907e21c1a04dc0350e6a00cc180851d07ce156c23f852b0f0a0fbc3c4404189b215941f340358f1601a400e834903f21e32019c7830392023c3c583e70ab22d2402f878d00660ff41f2878905de1e1a019c0350066023c3c5805f0f1a026c0528843104201043d940a5811e1e2c02f878d018a1e1204dc81300ee2242019c035011e1e2c02f878d088601a413786ed0066116c0a883968067023c3c5805f07ce158c3c68883006621e204ac1af0a49023e0478b9c812702fc3b3403383920bcc01980048123055405e408d82a605fa03ec08d00fa))) (q (q (ReplayFast.packedGroup 6 0x2b436b86bd006a2ef41e040ad8082082c39380c3177626b204dc02510061c9c33587eb006a00bc04d83dc812b047c192809506e1023e020808e81570fdc04b40a980fe11ea004c34f001102960f78008814307b4004403f807e002204ec087012500e6156803880ab01540618061004a02940cc80a1093e0272052c199001e127c524409d80c20664007899b149202741f980e480cf0094033405584a602dc000802504a216d4235830e8073002405a803f00aa00e2051c009016a00fc156409186ae0d6c3f74009810e002419b80908117000c03d405d8116014c02e408b941a012c593405d809a283a028c051164e0174592405180a600b4591404980962bca01cc04900720142024ca1300922cb200ac0c3002900c60188af7007e2bca021c08b0085006604580188143022c176409f8116027a004cc3d0011027604582f08137022c1b94099811606da04bcb970011024e5c0800881131194004408788a20022042c08b11e501ce045874a80cf022c3a44045811619ca01fc46300110056004804507a2000400a808b024e0214528401581160024033804500620224172803f17020c2c17a850f0a0e1364292836f05520f0c0458009056e019c0228031007e2e04185808905ca0bd4283852506de01cc0e5850f09b20aa453a801503e208dc0338135060d01ce007816f14b501a61c5806880cf0114018800100ce1be4039808b00121d143f2866b007e2e043f7830b012a2f6a033c009056e000453a899d00ce021c185876912c22564039815500d200da043c00914ea0adc538818f07761dea033c08b024e022c0438a50808b00240228a7506d6019c02582a71361019e004804514ea0dac0168a6e808b0ed40338045007229c41528a6e81131da404580890086022c3a1814906e902260048451061619dc5c0807680e71c6c004808b0e4200c433783250112118c049874517ce01ca049c66f064a2f6c29684f30ef90226045866f064a013c08f812715ad01ee045874480c3022c093404f81161c5a018c009039a00c201ec7c10fe2055c3d8403180622c5c025802d14060d8c58940318062299402781608063018401e8031012500f6057807b00790186018806080f7002422f839b0159013e045804f024e2b1a031c02f00ee1da2027c063009e280c07085a114ca02a40494063839a0022027c07b009e018c0618a64809f022c03d8ac7009e2994167811f05ad01ee045800900f6022404e810f030902462348008811f00bc507408b811e0022041c0250fe1020601a80cc80ff1124225877a80fb00ec1cc405580aa013402e8a1680a3014450d407982aa077203ac11f00d702fc0d780ec80d30e24551405b8da212a436e40438e86104433b402787a20022012c2b70013030c02d80090672039c4cf80250a9e009a00ec1d7025d0026004806907e6010a004c009003a0fc4021c07500850026188800880c301840248055140501860308a0880cf26c40248a7480cb05540bf4063953e03545634061809a2c6a02fc28304fd001613c800480bb0a140024055851e0012029c28d000901461458004809b0a44002404b852a0012024c29700090116149800480830124002403b878e001201cc289000900be1948004805b0a1c002402985420012011c31d0009007e22582348037020c03e4011821a0a72006c30d0a95002e1db859e80130194031400384f60012000c00108a6002c27f848304820d845b5808300a90006001805d08e2114c2778b6d023a088460b8403001200045b58361057201841f5837703020684162800d07a2019a006c25f006611bc029800505aa003400d80110211006e13d87328023074c2b384df0a9211343bc823d0dd5003639d87250e9601ac257400b88260022001c003001600240008069076a0032001c003001600241e8800500020ed400886710cde19ac22086d504f61b12008c00907a2001412e800907a20014000801100361ccc00f827b118d007e371800907a2001419780910e61006e1da81d3003609ec17083d90dd5006e0e982e107b21bca008c3b50e421cdc0e9801104f625641ec87ee80231ff422080c48017002400e83d10999002607480330006002415b801b003e07242048063003a072c085837d04421034022804100a2013412382eb089a084c275400981d200cc001823f08a6002c00885d308ca119c007830b0146073c04580a1004600a43b5802d005e02fc00484b30e6d00be338866b01e61a72004c7fb0012074c459402d91921b5c0cd897e805311bc014835d005a1edc33587ff0fae0fcc01d402d88de00bc0168823116a02c4353402d83a6155c26a8535005a20d43fd869e805b0fcc324802d0db500be39b89850b06212a014c02902aa00bc39b876903a601e40f4869a805f0fbc237802d16ce19c2016c46f00761d0c21e87aa80530fbc237866b0052074c03c87af0ff61ed2014c73700761f2a011c45301d2174c029803308de08fc39085990b1e2dac42b817704422d043de40198e8602c44074011801603a4019846f0006018c00e80690022017c017801900b1002e074802d0006114c074823f0046002c25f8b710349002e00181cb08a61024005840d047e163c2b7804b03b6074408a811908ca0cdc14180e90046072406e8477013200a4074800302c600e4156402980fe086c33580b70136) (ReplayFast.packedGroup 5 0x59c0d784b1017e2a8c17d857b03a2136c1018197019603aa002c0bf000611241bc8021006a00bc126850b0a0a14d429d8b49072a0ecc0ac800505f6007423e400f8dc2003c0128722801f00ac007803b0cde0104008801b101e21f400c864880370044007866f008200d437d803b00fa006631f808c80231c94007804f0076004411082250e3600d407887270a7e1c52008c0030596013a007c00f08d60044027866f0e42006405888191022000c138400f870e004400780270002093c40e88ab07e60de41dd89a500ad00463378721004e10ec027811f010e00ac235807f00221c9c1f7807100521dec42c800300de002a008c07f0e421c6c013801b009e047c04b81cb07ee0044100827110b100ae000872a805310ec015402380aa0b1a00fc03b0101002601b841f0842308a001cbe7076a007c00480ab004a019400780230cd619bc0c88029015e059c001802d02fa130c0d486c48053003c01f80290091008e055800900962f9c00f8051001202ac012802300620fdc007806503c602ba018c195007900265f38027003e2f9c01f8009004a01940c8800f13da0ed402680308013007c5f3800900ca0094007803f008227b4001819480132f9c032803f00a601741d8800913f501760298be7007e0fdc0268009088d014e02980030f9d014e00f8be708ee082402982250115014e0328099007e017200fc3f717ce0144029808500ca007c013803f0106010403b83b113f602940368a0e80ef01ec03b80250e421f8c0aa877881072f9c04286ea80db089403d405397ce009c001805280cb009c105405387ee2f9c028801f004e014c012808300f6221c020806312b201d4495405387ee2f9c028801f004e0ed40328ba700a501961fb8be700a2007c01383b500ca0fac0c6805380da216402988bc80cb10cc00f8027056201b4032885917e203bc0198063120a21da036c03500da22f2032c3b500a6009c1da87e5008206a4261806480a702fc1e0806d0f9d007e0138025003e19c40ec8bf1031a014c07783eb0d6e084415880330d8a00d4482401f804e19bc3358025011e0fa41f58377003e1b1411e80350d6d007e15881d3087e007c019408f810a0604337802500f60cc40a24085804e000a029c1d90a7e2fc411080ef10de00ca028cbe7004e0fe434183f90dea014c5f380ad07f20142029cbe7015a082c1fc8727007e026c020805302ce02840a08003042e00940208be7076a0fe4047822501660554042408f87f222fa029cbe7007e0ec44fd805313f1014601f8051011e1dba028c03f06c60142056cbe707f20fdc05280ad0de902be1d889e2815b009c1da80250e4e)) (q (ReplayFast.packedGroup 4 0x19fa008c013064a0042009c0030ed900260238003002600243bd876d002a005e012897d0eda003c03c87fc802b0d4c0078095000900260048013800600043d24011823e01ac007400d84a2004a004c003000e1aec3bd86d10156001c006825f0145001e01280030f32000c3b68035000e0c2c01f806100061db400782530186027c06f806914ad001e0438089076a000c3b68035001e094c0618061013e0334529802f0cd500160398003800a000c0334005800a0094000800f00061e3c3b5879f002e1de2002c0250cfe000e002800700061124043867700661da4021836d0616024c0314007800a00043b94005801e001c0008321000611240078007017e00140aa83bb008a008c44080a7155201645dd8033017a19e2003c00f000a0024000815503fa0eec0aa859506f211cc1e0801f03d6098c13384cf09ae143400386c705ca0bd4185809c800f15f4224800308f6004400382e505f9004621f81d705d2123a004c00f000a021c004815503d6135c2868c290065001e2be8539000611ec1d982d102d2001c02f40098616024c0174005801e19ac05f808700021be4002809306160024034866b017e005401380930616000437c800308920de40d780090a7215f41d980a908fa0b24048801104be0e3c01c882f16de2972008c1ad0442) (ReplayFast.packedGroup 2 0x300021dec00b86d08003005400080050026003c00482b3001a1b1a002c007010e00141858092800b0014001809e800b005400482b3000a003c001808708ee134c338807f00b6150400540098012004400240158012004c0078005002a0c9403a4015804a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16278 : (runProg 6 (evenMask 217) (s16278,get4 s16278 0) p16278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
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
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h35 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h110 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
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
  have u99 := (R u35 Z1765 35)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have good : Claims4 f s16278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5178 u84 84) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z1392 91),(R Z6840 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2850 u56 56),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R u71 Z325 71),(R (R Z5380 u90 90) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z7192 u28 28),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,Z3257,(R (R (R (R Z4746 u14 14) u76 76) u78 78) u115 115)⟩,⟨⟨(R u7 Z716 7),(R (R Z5667 u106 106) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u35 Z2200 35),(R Z7593 u28 28),(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3689,(R (R Z4925 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z5841 u112 112),Z1023,Z1023⟩,(R u121 Z2541 121),Z3885,(R (R (R Z5028 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5227 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1553,Z6880,Z1553,Z1553⟩,(R u57 Z2944 57),(R Z4438 u109 109)⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5401 u90 90) u112 112),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1836,(R Z7253 u28 28),Z1836,Z1836⟩,Z3372,(R (R (R Z4789 u76 76) u90 90) u106 106)⟩,⟨⟨Z778,(R Z5700 u115 115),Z778,Z778⟩,⟨Z2253,(R Z7765 u28 28),Z2253,Z2253⟩,Z3756,(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112)⟩,⟨⟨(R u88 Z1105 88),Z6175,(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2602,(R Z4034 u76 76),(R (R (R Z5047 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5285 u109 109) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1598 91),(R Z7048 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3018,(R Z4582 u106 106)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5560 u109 109),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7419,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,Z3505,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z5770 u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2308,Z3805,(R (R Z4979 u14 14) u78 78)⟩,⟨⟨(R u71 Z1172 71),Z6756,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2676,(R (R (R Z4090 u14 14) u78 78) u109 109),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5344 u90 90) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1714,Z7105,Z1714,Z1714⟩,Z3106,Z4692⟩,⟨⟨Z557,(R Z5624 u107 107),Z557,Z557⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7496 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3608,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5801 u107 107) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3862,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),Z6791,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2745,(R (R Z4162 u84 84) u112 112),(R Z5136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5185 u84 84) u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1447,(R Z6846 u28 28),Z1447,Z1447⟩,(R u120 Z2859 120),(R Z4310 u90 90)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u35 Z1821 35),Z7199,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5673 u107 107) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2212,(R Z7625 u104 104),Z2212,Z2212⟩,Z3710,(R (R (R Z4930 u14 14) u78 78) u112 112)⟩,⟨⟨Z1051,(R Z5848 u112 112),Z1051,Z1051⟩,Z2572,(R (R (R Z3975 u14 14) u76 76) u78 78),(R (R (R Z5032 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5256,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1563,(R Z6912 u104 104),Z1563,Z1563⟩,(R u57 Z2948 57),(R Z4452 u115 115)⟩,⟨⟨(R u65 Z415 65),(R (R Z5410 u90 90) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z7283 u104 104),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z3385,(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R (R Z5754 u106 106) u107 107) u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z2257,(R Z7808 u104 104),Z2257,Z2257⟩,Z3762,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6731,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2612 u118 118) u122 122),(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R Z5053 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5292 u112 112),Z161,Z161⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7068,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3029 57),(R Z4598 u107 107)⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),Z5573,(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z7449 u28 28),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,Z3522,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5777 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2319 u46 46),Z3824,(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z6762,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,Z2686,(R (R Z4099 u14 14) u78 78),(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z5353 u90 90) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1734 u38 38),(R Z7134 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z3120 u122 122) u128 128),Z4730⟩,⟨⟨(R Z569 u28 28),(R Z5628 u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u57 Z2093 57),(R (R Z7526 u28 28) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3613,(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨Z921,(R (R Z5817 u109 109) u112 112),Z921,Z921⟩,Z2461,Z3868,(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112)⟩,⟨⟨(R Z1312 u28 28),Z6797,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2767 u118 118) u125 125),(R Z4186 u84 84),(R (R (R Z5152 u84 84) u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5199 u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1484,Z6854,Z1484,Z1484⟩,(R Z2877 u115 115),(R Z4394 u112 112)⟩,⟨⟨(R u71 Z333 71),(R (R Z5391 u90 90) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u35 Z1825 35),(R Z7210 u104 104),(R u35 Z1825 35),(R u35 Z1825 35)⟩,Z3325,(R (R (R Z4763 u76 76) u84 84) u115 115)⟩,⟨⟨(R u71 Z740 71),(R (R Z5682 u109 109) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2245,Z7683,Z2245,Z2245⟩,Z3716,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z1067,(R Z5855 u115 115),Z1067,Z1067⟩,Z2581,(R Z3994 u76 76),(R (R (R (R Z5037 u14 14) u78 78) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5271 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1581,Z6929,Z1581,Z1581⟩,(R u121 Z2961 121),(R Z4478 u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z5513 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1871,Z7393,Z1871,Z1871⟩,Z3433,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z5759 u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2261,Z7813,Z2261,Z2261⟩,Z3776,(R (R (R Z4969 u14 14) u78 78) u106 106)⟩,⟨⟨(R u7 Z1149 7),(R Z6743 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u35 Z2632 35),(R (R Z4068 u14 14) u78 78),(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5301,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z7077 u104 104),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4646 u109 109)⟩,⟨⟨(R u91 Z531 91),Z5596,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z7463 u104 104),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,Z3564,(R (R (R Z4884 u76 76) u112 112) u115 115)⟩,⟨⟨Z875,(R Z5788 u106 106),Z875,Z875⟩,Z2404,Z3835,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨Z1235,Z6779,Z1235,Z1235⟩,(R u120 Z2709 120),(R (R Z4118 u14 14) u78 78),(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5358 u90 90) u115 115),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1754,(R Z7163 u104 104),Z1754,Z1754⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4737 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z620 u14 14),(R Z5637 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z2151,Z7536,Z2151,Z2151⟩,Z3618,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z5824 u109 109),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R (R Z2477 u46 46) u64 64),Z3876,(R (R (R Z5019 u14 14) u78 78) u106 106)⟩,⟨⟨(R u91 Z1373 91),Z6806,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u62 Z2781 62),(R Z4264 u90 90),(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5203 u90 90) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6874 u104 104),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2939 57),Z4416⟩,⟨⟨(R u7 Z343 7),(R (R Z5396 u90 90) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1829,(R Z7222 u104 104),Z1829,Z1829⟩,Z3337,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5688 u112 112) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2249,(R (R Z7760 u28 28) u104 104),Z2249,Z2249⟩,Z3737,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨Z1076,Z5871,Z1076,Z1076⟩,Z2586,(R (R Z4018 u76 76) u109 109),(R (R (R Z5042 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5276 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1591 91),Z7032,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z443,Z5530,Z443,Z443⟩,⟨(R u102 Z1900 102),Z7407,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3498,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5764 u106 106) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),(R Z7845 u104 104),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112),(R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112)⟩,Z3786,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),Z6747,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,Z2669,(R (R (R Z4084 u14 14) u78 78) u106 106),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5331 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1695 65),Z7086,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3093 u28 28) u64 64),(R Z4666 u112 112)⟩,⟨⟨Z550,(R (R Z5618 u107 107) u112 112),Z550,Z550⟩,⟨(R u71 Z2023 71),(R Z7481 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3570,(R Z4893 u76 76)⟩,⟨⟨Z884,(R (R Z5796 u107 107) u112 112),Z884,Z884⟩,Z2413,Z3858,(R (R (R Z4995 u14 14) u78 78) u112 112)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),Z6784,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2723,(R Z4140 u84 84),(R (R Z5128 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u35 Z1768 35),Z7168,(R u35 Z1768 35),(R u35 Z1768 35)⟩,Z3231,(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5646 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2161 u46 46),Z7561,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3644,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨Z980,(R Z5834 u109 109),Z980,Z980⟩,(R u57 Z2509 57),Z3880,(R (R (R Z5023 u14 14) u78 78) u107 107)⟩,⟨⟨(R u91 Z1388 91),(R Z6813 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2836,(R (R Z4278 u90 90) u107 107),(R (R Z5170 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5179 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1393 91),(R (R Z6843 u28 28) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u120 Z2853 120),(R (R Z4296 u90 90) u115 115)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1818,Z7193,Z1818,Z1818⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z4747 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z719 7),(R Z5668 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u35 Z2204 35),(R Z7595 u28 28),(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3691,(R (R (R Z4927 u14 14) u78 78) u106 106)⟩,⟨⟨Z1032,(R Z5842 u112 112),Z1032,Z1032⟩,(R u121 Z2542 121),Z3886,(R (R (R (R Z5029 u14 14) u78 78) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1555,Z6881,Z1555,Z1555⟩,(R u57 Z2945 57),(R Z4442 u112 112)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z5402 u90 90) u112 112),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1838,(R Z7254 u28 28),Z1838,Z1838⟩,Z3373,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5701 u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z2254,(R Z7771 u104 104),Z2254,Z2254⟩,Z3758,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨(R u88 Z1114 88),Z6367,(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R (R Z2607 u118 118) u122 122),(R Z4042 u76 76),(R (R (R Z5049 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5286 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1603,Z7049,Z1603,Z1603⟩,(R u57 Z3019 57),(R Z4586 u106 106)⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R Z5561 u109 109) u115 115),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7420,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z3509,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R Z5772 u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2310,Z3806,(R (R (R Z4981 u14 14) u78 78) u106 106)⟩,⟨⟨(R u71 Z1175 71),(R Z6759 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2680,(R (R (R Z4091 u14 14) u78 78) u109 109),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5347 u90 90) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1720,(R Z7128 u28 28),Z1720,Z1720⟩,Z3117,(R Z4702 u115 115)⟩,⟨⟨Z559,(R (R Z5625 u109 109) u112 112),Z559,Z559⟩,⟨(R (R Z2054 u38 38) u56 56),Z7497,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3609,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5803 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3863,(R (R Z5001 u14 14) u78 78)⟩,⟨⟨Z1296,Z6793,Z1296,Z1296⟩,Z2758,(R (R Z4170 u84 84) u115 115),(R Z5137 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5186 u84 84) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1461,(R Z6847 u28 28),Z1461,Z1461⟩,(R u120 Z2860 120),Z4370⟩,⟨⟨(R u71 Z330 71),(R (R Z5388 u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u35 Z1822 35),Z7200,(R u35 Z1822 35),(R u35 Z1822 35)⟩,Z3317,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5675 u107 107) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2242,Z7627,Z2242,Z2242⟩,Z3712,(R (R Z4931 u14 14) u78 78)⟩,⟨⟨Z1054,(R Z5849 u112 112),Z1054,Z1054⟩,Z2573,(R (R (R Z3976 u14 14) u76 76) u78 78),(R (R (R Z5034 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5268 u106 106) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1574 u27 27),Z6917,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u121 Z2955 121),Z4462⟩,⟨⟨(R u65 Z418 65),(R (R Z5411 u90 90) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z7284 u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z3388,(R (R Z4830 u76 76) u109 109)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5755 u106 106) u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z2258,(R Z7809 u104 104),Z2258,Z2258⟩,Z3763,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z1145 7),Z6733,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u35 Z2619 35),(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z5056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z5294 u112 112),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7069,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3030 57),(R Z4614 u107 107)⟩,⟨⟨Z493,(R Z5589 u107 107),Z493,Z493⟩,⟨(R u7 Z1987 7),(R Z7450 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3525,(R (R Z4877 u76 76) u109 109)⟩,⟨⟨Z864,(R Z5778 u106 106),Z864,Z864⟩,(R Z2320 u46 46),Z3825,(R (R (R Z4986 u14 14) u78 78) u115 115)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),Z6764,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R u120 Z2703 120),(R (R (R Z4102 u14 14) u78 78) u115 115),(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5355 u90 90) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1741,(R Z7136 u28 28),Z1741,Z1741⟩,(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩,⟨⟨(R Z571 u28 28),(R Z5630 u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u57 Z2095 57),(R Z7527 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3614,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107)⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R Z5819 u109 109) u112 112),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z2463,Z3873,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z6801 u104 104),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2769 u118 118) u125 125),(R Z4188 u84 84),(R (R Z5153 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5200 u90 90) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1487,(R Z6858 u104 104),Z1487,Z1487⟩,(R u120 (R u88 Z2911 88) 120),Z4400⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5392 u90 90) u109 109) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u35 Z1826 35),Z7211,(R u35 Z1826 35),(R u35 Z1826 35)⟩,Z3326,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5683 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2246,(R (R Z7743 u28 28) u104 104),Z2246,Z2246⟩,Z3722,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨Z1070,Z5858,Z1070,Z1070⟩,Z2582,(R Z3998 u76 76),(R (R (R Z5038 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5272 u106 106) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1583,Z6958,Z1583,Z1583⟩,(R u121 Z2962 121),(R Z4486 u112 112)⟩,⟨⟨(R u65 Z428 65),Z5515,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1893 u38 38),Z7398,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3434,(R Z4843 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5760 u106 106) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2262,Z7838,Z2262,Z2262⟩,Z3778,(R (R (R Z4970 u14 14) u78 78) u107 107)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z6744,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2635,(R (R Z4070 u14 14) u78 78),(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5302,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u35 (R u1 Z1675 1) 35),Z7078,(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,(R u121 (R u91 Z3057 91) 121),(R Z4650 u112 112)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5597,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u7 Z1997 7),Z7464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3566,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z877,(R (R (R Z5789 u107 107) u109 109) u112 112),Z877,Z877⟩,Z2407,Z3837,(R (R (R Z4992 u14 14) u78 78) u106 106)⟩,⟨⟨(R u57 Z1242 57),Z6780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2716 u84 84) u115 115),(R (R Z4126 u84 84) u90 90),(R Z5113 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5361 u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u102 Z1757 102),(R Z7164 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u62 Z3181 62),(R (R (R Z4738 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z621 u14 14),Z5639,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z2157 u46 46),(R Z7557 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3619,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5826 u109 109),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R Z2479 u64 64),Z3877,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩,⟨⟨(R u91 Z1374 91),(R Z6808 u28 28),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u62 Z2790 62),(R Z4266 u90 90),(R (R (R Z5160 u84 84) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5206 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6876 u104 104),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2940 57),Z4418⟩,⟨⟨(R u71 Z361 71),(R (R Z5397 u90 90) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1832,Z7223,Z1832,Z1832⟩,Z3341,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z5691 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2250,(R (R Z7761 u28 28) u104 104),Z2250,Z2250⟩,Z3738,(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106)⟩,⟨⟨Z1082,Z6115,Z1082,Z1082⟩,Z2589,(R (R Z4022 u76 76) u112 112),(R (R Z5043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5278 u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1592 91),Z7038,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z450,Z5531,Z450,Z450⟩,⟨(R Z1923 u109 109),Z7409,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3500,(R (R (R Z4863 u76 76) u106 106) u115 115)⟩,⟨⟨(R u65 Z843 65),(R (R Z5766 u106 106) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7849,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3789,(R (R (R Z4974 u14 14) u78 78) u115 115)⟩,⟨⟨(R u71 Z1167 71),Z6749,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2670,(R (R (R Z4086 u14 14) u78 78) u107 107),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5332 u90 90) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1703 65),(R Z7090 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3094 u28 28) u64 64),(R Z4670 u112 112)⟩,⟨⟨Z551,(R Z5619 u107 107),Z551,Z551⟩,⟨(R (R Z2024 u99 99) u104 104),Z7483,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3589,(R (R Z4894 u76 76) u115 115)⟩,⟨⟨Z897,(R (R (R Z5797 u107 107) u112 112) u115 115),Z897,Z897⟩,Z2420,Z3859,(R (R Z4996 u14 14) u78 78)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R Z6788 u104 104),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2740,(R Z4142 u84 84),(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5376 u90 90) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u35 Z1773 35),(R Z7183 u104 104),(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R Z3232 u64 64),(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R Z5663 u106 106) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2162 u46 46),Z7562,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3649,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨Z986,(R Z5837 u109 109),Z986,Z986⟩,(R u57 Z2512 57),Z3881,(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115)⟩,⟨⟨(R u91 Z1389 91),Z6814,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2842,(R (R Z4286 u90 90) u112 112),(R (R Z5172 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5181 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z1427 91),(R Z6844 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u120 Z2854 120),(R Z4306 u90 90)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u35 Z1819 35),(R Z7197 u104 104),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4749 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z5670 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 Z2206 35),Z7608,(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z3707,(R (R (R Z4928 u14 14) u78 78) u107 107)⟩,⟨⟨Z1044,(R (R Z5843 u112 112) u115 115),Z1044,Z1044⟩,(R Z2556 u115 115),(R Z3955 u115 115),(R (R (R Z5030 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5248 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1557,Z6885,Z1557,Z1557⟩,(R u57 Z2946 57),Z4448⟩,⟨⟨(R u1 Z389 1),(R Z5406 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1859,(R Z7267 u104 104),Z1859,Z1859⟩,Z3382,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5703,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z2255,Z7772,Z2255,Z2255⟩,Z3759,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6395,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2608 u118 118) u122 122),(R Z4046 u76 76),(R (R (R Z5050 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5288 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1606,Z7050,Z1606,Z1606⟩,(R u57 Z3020 57),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5564 u109 109),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7421,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3512,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5773 u106 106) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2316 u46 46),Z3811,(R (R (R Z4982 u14 14) u78 78) u107 107)⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),Z6760,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,Z2681,(R (R (R Z4094 u14 14) u78 78) u112 112),(R (R (R Z5083 u84 84) u90 90) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5348 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1726,(R (R Z7132 u28 28) u104 104),Z1726,Z1726⟩,(R (R Z3118 u122 122) u128 128),(R Z4704 u115 115)⟩,⟨⟨Z561,(R Z5626 u109 109),Z561,Z561⟩,⟨(R u57 Z2086 57),Z7498,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3611,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5813 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2452 u107 107) u112 112),Z3864,(R (R (R (R Z5012 u14 14) u78 78) u106 106) u107 107)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z6794,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2761,(R (R Z4172 u84 84) u115 115),(R (R (R Z5148 u84 84) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5196 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1469 u30 30),(R Z6851 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2865,Z4376⟩,⟨⟨(R u71 Z331 71),(R (R Z5389 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u35 Z1823 35),Z7201,(R u35 Z1823 35),(R u35 Z1823 35)⟩,Z3318,(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5676 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2243,Z7628,Z2243,Z2243⟩,Z3713,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩,⟨⟨Z1058,(R Z5852 u112 112),Z1058,Z1058⟩,Z2576,(R (R Z3978 u76 76) u84 84),(R (R (R Z5035 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5269 u106 106) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1579 u27 27),Z6924,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u121 Z2956 121),Z4464⟩,⟨⟨(R u65 Z421 65),(R Z5413 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z7285 u104 104),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z3422,(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z5756 u106 106) u107 107) u115 115),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z2259,(R Z7810 u104 104),Z2259,Z2259⟩,Z3764,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R u7 Z1146 7),Z6735,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u35 Z2623 35),(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5296 u112 112),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u88 Z1637 88),Z7070,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u57 Z3032 57),(R Z4616 u107 107)⟩,⟨⟨Z497,(R Z5591 u112 112),Z497,Z497⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z7451 u28 28),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,Z3531,(R (R Z4879 u76 76) u109 109)⟩,⟨⟨Z866,(R (R Z5781 u106 106) u115 115),Z866,Z866⟩,Z2401,Z3830,(R (R Z4987 u14 14) u78 78)⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),Z6765,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,(R u120 Z2704 120),(R (R Z4107 u14 14) u78 78),(R (R Z5105 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5356 u90 90) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u102 Z1744 102),Z7143,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4734 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z572 u28 28),(R (R Z5633 u112 112) u115 115),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z7529 u28 28),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3615,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z5821 u109 109) u112 112),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,Z2472,Z3874,(R (R (R (R Z5016 u14 14) u78 78) u106 106) u115 115)⟩,⟨⟨(R u91 Z1369 91),Z6802,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2770 u118 118) u125 125),(R Z4226 u112 112),(R (R Z5156 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5201 u90 90) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1490,Z6859,Z1490,Z1490⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z4404 u115 115)⟩,⟨⟨(R u7 Z336 7),(R (R Z5393 u90 90) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u35 Z1827 35),Z7212,(R u35 Z1827 35),(R u35 Z1827 35)⟩,Z3331,(R Z4772 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5685 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2247,(R (R Z7754 u28 28) u104 104),Z2247,Z2247⟩,Z3733,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z1072,Z5859,Z1072,Z1072⟩,Z2584,(R Z4002 u76 76),(R (R (R Z5040 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5273 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1586 91),(R (R Z6996 u28 28) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2963 121),(R Z4488 u112 112)⟩,⟨⟨(R u65 Z431 65),Z5517,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1894 u38 38),(R Z7401 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3446,(R (R Z4844 u76 76) u115 115)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R Z7843 u104 104),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,Z3780,(R (R (R Z4971 u14 14) u78 78) u109 109)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),Z6745,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2666,(R (R (R Z4082 u14 14) u78 78) u106 106),(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5308,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u65 Z1692 65),Z7079,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3071,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨Z547,(R (R Z5609 u106 106) u109 109),Z547,Z547⟩,⟨(R u71 Z2018 71),Z7465,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3568,(R (R Z4889 u76 76) u115 115)⟩,⟨⟨Z879,(R (R Z5792 u107 107) u109 109),Z879,Z879⟩,Z2409,Z3841,(R (R (R Z4993 u14 14) u78 78) u107 107)⟩,⟨⟨(R u57 Z1244 57),Z6781,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2719,(R Z4136 u84 84),(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5362 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1762 u106 106),(R Z7165 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R (R Z4739 u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5642,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z2159 u46 46),(R Z7558 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3620,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩,⟨⟨Z973,(R Z5827 u109 109),Z973,Z973⟩,(R (R Z2480 u46 46) u64 64),Z3878,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109)⟩,⟨⟨(R u91 Z1379 91),Z6809,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2795 u38 38) u56 56),(R Z4268 u90 90),(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5207 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6878,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2941 57),Z4422⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z5398 u90 90) u112 112) u115 115),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1833,Z7224,Z1833,Z1833⟩,Z3351,(R Z4778 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5693 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2251,(R Z7763 u28 28),Z2251,Z2251⟩,Z3739,(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z6151 u104 104),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,Z2590,(R Z4026 u76 76),(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5279 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1595,Z7040,Z1595,Z1595⟩,(R u62 (R u57 Z2971 57) 62),(R Z4567 u106 106)⟩,⟨⟨Z454,(R (R Z5542 u106 106) u107 107),Z454,Z454⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7410,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3501,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u65 Z845 65),(R (R Z5768 u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7850,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3801,(R (R Z4975 u14 14) u78 78)⟩,⟨⟨(R u71 Z1169 71),Z6751,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2674,(R (R (R Z4087 u14 14) u78 78) u107 107),(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5335 u90 90) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1704 65),Z7093,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3097 u28 28) u64 64),(R Z4676 u115 115)⟩,⟨⟨Z553,(R (R Z5620 u107 107) u115 115),Z553,Z553⟩,⟨Z2035,Z7484,Z2035,Z2035⟩,Z3591,(R (R Z4897 u76 76) u115 115)⟩,⟨⟨Z909,(R (R Z5798 u107 107) u112 112),Z909,Z909⟩,Z2427,Z3860,(R (R (R Z4997 u14 14) u78 78) u115 115)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),Z6789,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2741,(R (R Z4150 u84 84) u106 106),(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z5377 u90 90) u106 106) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u35 Z1779 35),Z7188,(R u35 Z1779 35),(R u35 Z1779 35)⟩,(R Z3233 u64 64),(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112)⟩,⟨⟨(R u7 Z713 7),(R (R Z5665 u106 106) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u35 Z2194 35),Z7564,(R u35 Z2194 35),(R u35 Z2194 35)⟩,Z3663,(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R Z994 u28 28),(R (R Z5838 u112 112) u115 115),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u57 Z2518 57),Z3882,(R (R (R Z5025 u14 14) u78 78) u107 107)⟩,⟨⟨(R u91 Z1390 91),Z6815,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2848 u56 56),(R (R Z4287 u90 90) u112 112),(R (R (R Z5173 u84 84) u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5182 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6845 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u120 Z2855 120),(R Z4308 u90 90)⟩,⟨⟨(R u71 Z328 71),(R (R Z5384 u90 90) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u35 Z1820 35),Z7198,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4750 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z5671 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u35 Z2207 35),(R Z7623 u104 104),(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3708,(R (R (R Z4929 u14 14) u78 78) u109 109)⟩,⟨⟨Z1046,(R (R Z5845 u112 112) u115 115),Z1046,Z1046⟩,Z2560,(R (R (R Z3974 u14 14) u76 76) u78 78),(R (R (R (R Z5031 u14 14) u78 78) u109 109) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5250 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1562,Z6902,Z1562,Z1562⟩,(R u57 Z2947 57),(R Z4450 u115 115)⟩,⟨⟨(R u1 Z392 1),(R Z5407 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1860,(R Z7278 u104 104),Z1860,Z1860⟩,Z3384,(R Z4822 u76 76)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5707,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z2256,(R Z7787 u104 104),Z2256,Z2256⟩,Z3760,(R (R (R Z4948 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z1141 7),Z6718,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4050 u14 14) u78 78) u84 84),(R (R Z5052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5291 u109 109),Z141,Z141⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z7051,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3021 57),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5572 u115 115),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1977,(R (R Z7448 u28 28) u104 104),Z1977,Z1977⟩,Z3519,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5774 u106 106) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2318 u46 46),Z3823,(R (R (R Z4983 u14 14) u78 78) u109 109)⟩,⟨⟨(R u120 (R u88 Z1217 88) 120),Z6761,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,Z2682,(R (R (R Z4096 u14 14) u78 78) u112 112),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5351 u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1732,(R Z7133 u28 28),Z1732,Z1732⟩,(R (R Z3119 u122 122) u128 128),(R Z4708 u115 115)⟩,⟨⟨Z564,(R (R Z5627 u109 109) u115 115),Z564,Z564⟩,⟨(R u57 Z2089 57),(R Z7522 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3612,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩,⟨⟨Z917,(R Z5816 u107 107),Z917,Z917⟩,Z2459,Z3866,(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6796 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2766 u118 118) u125 125),(R Z4184 u84 84),(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5198 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1470 u30 30),Z6852,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2866,(R Z4386 u107 107)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u35 Z1824 35),Z7202,(R u35 Z1824 35),(R u35 Z1824 35)⟩,Z3319,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5678 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2244,Z7630,Z2244,Z2244⟩,Z3715,(R (R Z4933 u14 14) u78 78)⟩,⟨⟨Z1064,(R Z5853 u115 115),Z1064,Z1064⟩,Z2579,(R (R Z3986 u76 76) u90 90),(R (R (R Z5036 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5270 u106 106) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1580 91),(R Z6927 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2957 121),Z4466⟩,⟨⟨(R u65 Z422 65),(R Z5414 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1869 u99 99) u104 104),Z7287,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z3427,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5757 u106 106) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2260,Z7812,Z2260,Z2260⟩,Z3775,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨(R u7 Z1148 7),(R Z6738 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u35 Z2625 35),(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R Z5063 u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5297 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1649 88),(R Z7072 u28 28),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z3045 121),(R Z4618 u107 107)⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z5593 u115 115),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u7 Z1993 7),Z7459,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3563,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨Z873,(R (R Z5782 u106 106) u115 115),Z873,Z873⟩,Z2402,Z3833,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),Z6766,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,Z2706,(R (R Z4114 u14 14) u78 78),(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5357 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u102 Z1750 102),(R Z7147 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90)⟩,⟨⟨Z599,(R Z5636 u112 112),Z599,Z599⟩,⟨Z2140,(R Z7534 u104 104),Z2140,Z2140⟩,Z3616,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R (R Z5822 u109 109) u112 112),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R (R Z2475 u46 46) u64 64),Z3875,(R (R (R Z5017 u14 14) u78 78) u106 106)⟩,⟨⟨(R u91 Z1372 91),Z6803,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u62 Z2777 62),(R Z4262 u90 90),(R (R (R Z5158 u84 84) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5202 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6861,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2938 57),Z4414⟩,⟨⟨(R u7 Z341 7),(R (R Z5395 u90 90) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u35 Z1828 35),Z7214,(R u35 Z1828 35),(R u35 Z1828 35)⟩,Z3333,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z5687 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2248,(R (R Z7759 u28 28) u104 104),Z2248,Z2248⟩,Z3735,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨Z1075,(R Z5868 u115 115),Z1075,Z1075⟩,Z2585,(R (R Z4014 u76 76) u107 107),(R (R (R Z5041 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5275 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1590 91),Z7012,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4508⟩,⟨⟨Z440,(R Z5524 u109 109),Z440,Z440⟩,⟨(R u102 Z1898 102),Z7402,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3447,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨(R u1 Z827 1),(R (R Z5762 u106 106) u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),(R Z7844 u104 104),(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u106 106) u107 107) u112 112)⟩,Z3782,(R (R (R Z4972 u14 14) u78 78) u112 112)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),Z6746,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2668,(R (R (R Z4083 u14 14) u78 78) u106 106),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5309,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1694 65),Z7080,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z3092 u64 64),(R Z4658 u112 112)⟩,⟨⟨Z548,(R (R Z5617 u107 107) u109 109),Z548,Z548⟩,⟨(R u71 Z2019 71),(R Z7479 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3569,(R Z4890 u76 76)⟩,⟨⟨Z882,(R (R Z5794 u107 107) u109 109),Z882,Z882⟩,Z2411,Z3854,(R (R (R Z4994 u14 14) u78 78) u109 109)⟩,⟨⟨(R u57 Z1245 57),(R Z6783 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2722,(R Z4138 u84 84),(R Z5123 u84 84)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u35 Z1767 35),Z7167,(R u35 Z1767 35),(R u35 Z1767 35)⟩,Z3211,(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5645 u115 115),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z2160,(R Z7559 u104 104),Z2160,Z2160⟩,Z3635,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩,⟨⟨Z974,(R Z5833 u109 109),Z974,Z974⟩,Z2507,Z3879,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112)⟩,⟨⟨(R u91 Z1386 91),Z6812,(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2825,(R (R Z4274 u90 90) u106 106),(R (R Z5164 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5223,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1499 u125 125),Z6879,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2943 57),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z365 71),(R (R Z5399 u90 90) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1835,(R (R Z7252 u28 28) u104 104),Z1835,Z1835⟩,Z3352,(R Z4780 u76 76)⟩,⟨⟨Z777,Z5696,Z777,Z777⟩,⟨Z2252,(R Z7764 u28 28),Z2252,Z2252⟩,Z3752,(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109)⟩,⟨⟨(R u88 Z1103 88),Z6155,(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2596,(R (R Z4030 u76 76) u115 115),(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5284 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1597 91),(R Z7043 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4570 u106 106) u115 115)⟩,⟨⟨Z456,(R Z5555 u107 107),Z456,Z456⟩,⟨(R u102 Z1957 102),(R Z7418 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3503,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5769 u106 106) u112 112) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3803,(R (R Z4978 u14 14) u78 78)⟩,⟨⟨(R u71 Z1171 71),(R Z6754 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2675,(R (R (R Z4088 u14 14) u78 78) u107 107),(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5336 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1712,Z7094,Z1712,Z1712⟩,Z3105,Z4688⟩,⟨⟨Z555,(R Z5623 u107 107),Z555,Z555⟩,⟨Z2048,(R Z7491 u28 28),Z2048,Z2048⟩,Z3593,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5800 u107 107) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3861,(R (R Z4998 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),Z6790,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2744,(R (R Z4154 u84 84) u107 107),(R (R Z5133 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5378 u90 90) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z7189,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,(R Z3234 u64 64),(R (R (R Z4745 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z5666 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u35 Z2198 35),(R (R Z7592 u28 28) u104 104),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3668,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z5839 u112 112),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,(R u121 Z2538 121),Z3883,(R (R (R Z5027 u14 14) u78 78) u107 107)⟩,⟨⟨(R u91 Z1391 91),Z6817,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2849 u56 56),(R Z4291 u90 90),(R (R Z5174 u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16278 ok16278)
