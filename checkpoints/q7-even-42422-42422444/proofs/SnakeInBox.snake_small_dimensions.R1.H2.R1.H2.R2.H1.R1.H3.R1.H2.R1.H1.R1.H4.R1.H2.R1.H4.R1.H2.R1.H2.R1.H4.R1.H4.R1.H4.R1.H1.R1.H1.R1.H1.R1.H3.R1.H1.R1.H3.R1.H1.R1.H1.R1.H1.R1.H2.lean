import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123152013983751) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 139653010145376) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564368581) (lf 114362363281476) (lf 14564368581) (lf 14564368581)) (lf 136904768684216)) (node (node (lf 1302667) (lf 123152013983768) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 9150539929242110165056) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 6125012668180596998164) (lf 1826911) (lf 1826911)) (lf 3309885)) (node (node (lf 1269787) (lf 119852807815208) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 9371999948313946046548) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 936849888300892192) (lf 131407277777123) (lf 131407277777123)) (lf 3285391)) (node (node (lf 864779649745649808) (lf 136351656640566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634058124478159274122) (lf 91269531746326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773452463) (lf 1044949475913236548) (lf 140203773452463) (lf 140203773452463)) (lf 622603))) (node (node (node (lf 1335443) (lf 1035913683047514136) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 864791188845625398) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 122060286967896) (lf 48934106603593) (lf 48934106603593)) (lf 3195139)) (node (node (lf 10805715085) (lf 774704904525938716) (lf 10805715085) (lf 10805715085)) (node (lf 16644513974) (lf 1008922871206674504) (lf 16644513974) (lf 16644513974)) (node (lf 1144037465621479582) (lf 828759098391920660) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195211)) (node (node (lf 1946378253) (lf 1035947767908483112) (lf 1946378253) (lf 1946378253)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 882806693040783396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 11476983971) (lf 704584) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 96767761055776) (lf 7449731143) (lf 7449731143)) (lf 132507124957392) (lf 16643981323))) (node (node (node (lf 1105927) (lf 15435874328) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 100062269718582) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287234073) (lf 7969687071156861091852) (lf 53332287234073) (lf 53332287234073)) (lf 3277077)) (node (node (lf 14161191059) (lf 864776897073512476) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1144030862041055308) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 7010501420816051503126) (lf 123710025179345) (lf 123710025179345)) (lf 3408215)) (node (node (lf 2214846487) (lf 11543543852) (lf 2214846487) (lf 2214846487)) (node (lf 116561454579844) (lf 1080990361923141732) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 7231979452087373643814) (lf 131407411962059) (lf 131407411962059)) (lf 1105944)) (node (node (lf 127005875364007) (lf 16107044940) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 15570599972) (lf 62128917192777) (lf 62128917192777)) (lf 1859763) (lf 954868679756480523))) (node (node (node (lf 1155085) (lf 116553870311448) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 9372062982216054931510) (lf 3691405347) (lf 3691405347)) (node (lf 14967070931) (lf 7453277316283856453644) (lf 14967070931) (lf 14967070931)) (lf 3211559)) (node (node (lf 47830433718291) (lf 12885426216) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819292335) (lf 136347495727180) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 7969930271034297679894) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 14966579351) (lf 94564711579692) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 87970862596116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110621361578709332567638062) (lf 127556503666756) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 327687)) (node (node (lf 129204227498147) (lf 15704342614) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586579) (lf 12752191550) (lf 6107586579) (lf 6107586579)) (lf 16712130743) (lf 136348770959436)))) (node (node (node (node (lf 1106053) (lf 1117015861950873696) (lf 1106053) (lf 1106053)) (node (lf 96768634470540) (lf 16643981412) (lf 96768634470540) (lf 96768634470540)) (node (lf 972894631594852500) (lf 130855037943876) (lf 972894631594852500) (lf 972894631594852500)) (lf 1720444884563640382)) (node (node (lf 1433735) (lf 131948912345112) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 8486511185782886891584) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 6125039689778361270292) (lf 69825498701911) (lf 69825498701911)) (lf 3326271)) (node (node (lf 10671595675) (lf 123151745384488) (lf 10671595675) (lf 10671595675)) (node (lf 106115624206496) (lf 123152013983830) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407277777095) (lf 7969930276531855818784) (lf 131407277777095) (lf 131407277777095)) (lf 3408241)) (node (node (lf 1008911880453079184) (lf 116561118134336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388872717) (lf 108861718052886) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762365821102) (lf 8191327260602071187536) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 14630469639))) (node (node (node (lf 1089541) (lf 123151745089560) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 1035927976699035702) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 15973810286) (lf 66526963769431) (lf 66526963769431)) (lf 3326211)) (node (node (lf 14027071633) (lf 10469605404) (lf 14027071633) (lf 14027071633)) (node (lf 12819259547) (lf 123151745466440) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 7305793440084505690132) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 1946329101) (lf 1117015860944044072) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 9150621008329054142554) (lf 1613893) (lf 1613893)) (node (lf 16108036326) (lf 7674701308757696561188) (lf 16108036326) (lf 16108036326)) (lf 3219847)) (node (node (lf 1351717) (lf 15435874376) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 114359947362336) (lf 14966989007) (lf 14966989007)) (lf 132506722107568) (lf 100060390408199))) (node (node (node (lf 1237127) (lf 17046683672) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 981884781036519478) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 7453205258689818394636) (lf 136354476007636) (lf 136354476007636)) (lf 3277079)) (node (node (lf 12013756563) (lf 1008892084881113116) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 131948912230476) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101272225) (lf 882806692101259286) (lf 15101272225) (lf 15101272225)) (lf 3391835)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 81373255860236) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139978) (lf 8191327237512327004198) (lf 130857656139978) (lf 130857656139978)) (lf 116557292929048)) (node (node (lf 1035927981531652230) (lf 119860995244116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 114360350015526) (lf 132506252353681) (lf 132506252353681)) (lf 8523817079) (lf 105559827677191))) (node (node (node (lf 95118293082253) (lf 131948912148504) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 1116998268757803072) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 936849886958714892) (lf 122610245066955) (lf 122610245066955)) (lf 3424553)) (node (node (lf 84023517438318590189256710) (lf 704552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325151) (lf 1117024657037197388) (lf 17114325151) (lf 17114325151)) (node (lf 195719848542276) (lf 828750302701420570) (lf 195719848542276) (lf 195719848542276)) (lf 3506533)) (node (node (lf 53328528777241) (lf 9150666019036560490540) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 12349243412) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 127556906319946) (lf 132507192090831) (lf 132507192090831)) (lf 9060401192)) (node (node (lf 8633859947400709554314) (lf 123159932829786) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981901281160872082) (lf 13960151120) (lf 981901281160872082) (lf 981901281160872082)) (lf 2039929) (lf 1053958868151468043)))) (node (node (node (node (lf 1597573) (lf 136348502524004) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 136354877866086) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 122059079008326) (lf 47834326425623) (lf 47834326425623)) (lf 140204310388927)) (node (node (lf 1695919) (lf 10469310492) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 1080969471202197568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451359) (lf 7010501419716539875348) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 14698111123) (lf 136347495530536) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 128649974808662) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 8191102056431446442020) (lf 131407143526567) (lf 131407143526567)) (lf 3506545)) (node (node (lf 2885984291) (lf 12885721152) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 15570485270) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 1071984268622544976) (lf 62129856716849) (lf 62129856716849)) (lf 819211))) (node (node (node (lf 4630683653) (lf 12885426200) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 954863182198439990) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 7453151215494289850380) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (node (lf 12752142490) (lf 136347495727176) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401457315920) (lf 8191237155624174780436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211601)) (node (node (lf 10537361557) (lf 100067101294636) (lf 10537361557) (lf 10537361557)) (node (lf 55530505183301) (lf 1053965465221365856) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801099) (lf 1044943976207532068) (lf 61030076801099) (lf 61030076801099)) (lf 3408255)) (node (node (lf 94569074278532) (lf 17046683720) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 91270471270436) (lf 16040714443) (lf 16040714443)) (lf 811091) (lf 954863182198259723))) (node (node (node (lf 106507) (lf 5100863512) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 8855446061760190873654) (lf 132503030833297) (lf 132503030833297)) (node (lf 16644833497) (lf 1044925282898968588) (lf 16644833497) (lf 16644833497)) (lf 3277083)) (node (node (lf 10182728842672787832836) (lf 9371927859933582409756) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953575599) (lf 123152013983820) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 127555698081814) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 10805829787) (lf 94563100852268) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 107761535320076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 127555698294832) (lf 1957999) (lf 1957999)) (lf 126452897726488)) (node (node (lf 162730472685604) (lf 128657088397396) (lf 162730472685604) (lf 162730472685604)) (node (lf 1080987069898670224) (lf 107763548586026) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800679) (lf 9060401224))) (node (node (node (lf 774704907479523466) (lf 1035944469373550616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 30239992635415) (lf 105559827775552) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 7674755338759085572108) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244331)) (node (node (lf 100065692762246) (lf 15435874344) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 1080980466318360660) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 7453277323980437848090) (lf 195719848296484) (lf 195719848296484)) (lf 3424615)) (node (node (lf 87045020344130017658339344) (lf 116560447045686) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385788735498) (lf 111060607123476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203907735759) (lf 127557845844056) (lf 140203907735759) (lf 140203907735759)) (lf 12214919222)) (node (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522515988) (lf 15973417070) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 25233924184) (lf 123151745466379)))) (node (node (node (node (lf 1597575) (lf 819740897712504856) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 139653681234026) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 15570911306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204243271870)) (node (node (lf 5435957261) (lf 1116978477548240924) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 131948912148552) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612367) (lf 7969732111551181389844) (lf 140202699612367) (lf 140202699612367)) (lf 3408201)) (node (node (lf 18143888236557) (lf 1080980466318344232) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1080992560946430038) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 7305703376888051138596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 118757591285786) (lf 6376005711) (lf 6376005711)) (lf 132507192074449) (lf 15704342539))) (node (node (node (lf 13221601413) (lf 704536) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688745) (lf 1080963973643862070) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426865737) (lf 6051225687487578062860) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 5570224147) (lf 131951865233436) (lf 5570224147) (lf 5570224147)) (node (lf 532525) (lf 1035944469373550668) (lf 532525) (lf 532525)) (node (lf 1585320401054597152) (lf 7969930269934786052116) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424597)) (node (node (lf 10537312397) (lf 116559775957036) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 9150621011627589025888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098538) (lf 1044957170347261988) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9059893259)) (node (node (lf 11544076420) (lf 15033172044) (lf 11544076420) (lf 11544076420)) (node (lf 1712209) (lf 108862657576996) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 1035927978913873974))) (node (node (node (lf 1155211) (lf 6711476248) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328720) (lf 9150620988537844842550) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275530) (lf 7674611223571009454092) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 116558232961156) (lf 1144000075715608604) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 1117015860944044108) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806307) (lf 1044942875756363798) (lf 6778806307) (lf 6778806307)) (lf 3473761)) (node (node (lf 10671579287) (lf 94564711497772) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 118756651761676) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574799) (lf 999903583229689918) (lf 69826572574799) (lf 69826572574799)) (lf 10469212171)) (node (node (lf 90068884478223274941366282) (lf 14630469718) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 108863462883376) (lf 5839167571) (lf 5839167571)) (lf 7986798647) (lf 123154362794060))) (node (node (node (lf 1187975) (lf 128649974693912) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1144019866924712000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843413) (lf 828744804740546580) (lf 1843413) (lf 1843413)) (lf 3309875)) (node (node (lf 48929945346069) (lf 17046683688) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362477601) (lf 9150593983432754987092) (lf 4362477601) (lf 4362477601)) (node (lf 65427854647335) (lf 7010501426313609642016) (lf 65427854647335) (lf 65427854647335)) (lf 3441003)) (node (node (lf 123708011454623) (lf 12214632502) (lf 123708011454623) (lf 123708011454623)) (node (lf 981897982089117834) (lf 15570468884) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411994799) (lf 7674755369545411149892) (lf 131407411994799) (lf 131407411994799)) (lf 1105992)) (node (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 122058542137406) (lf 119311307530437) (lf 119311307530437)) (lf 136904835801273) (lf 139647037456470))))) (node (node (node (node (node (lf 286727) (lf 123154362826848) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 15435874404) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368533) (lf 118760409858116) (lf 14564368533) (lf 14564368533)) (lf 2089087)) (node (node (lf 1433739) (lf 1035951066443415576) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 981890277923536960) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 828747003763834900) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 10404098780955983101962) (lf 6711476264) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288670369) (lf 119853479051350) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643271) (lf 7674728328156437577760) (lf 128108608643271) (lf 128108608643271)) (lf 3309935)) (node (node (lf 1008894837821505680) (lf 139650191573046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 96767089967126) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017742) (lf 1044953873959813188) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 14227767307))) (node (node (node (lf 1597587) (lf 1053928081825431576) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 7822284278442500816950) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 15571026008) (lf 66526426882133) (lf 66526426882133)) (lf 3227907)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1080980466318344264) (lf 136352328261814) (lf 136352328261814)) (node (lf 9371954918371161129118) (lf 882806691967041556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293515)) (node (node (lf 18143888187405) (lf 1080983764853276712) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803303) (lf 891813892295540772) (lf 136905372803303) (lf 136905372803303)) (lf 3473785)) (node (node (lf 12013854883) (lf 14630469704) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 12349341728) (lf 7449862223) (lf 7449862223)) (lf 132507124957360) (lf 16644137080))) (node (node (node (lf 188423) (lf 15704342552) (lf 188423) (lf 188423)) (node (lf 62125695639569) (lf 1035927976699150390) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769369) (lf 6051252709085342334988) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 10403111059) (lf 8486367050803601473564) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 123151745466444) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179297) (lf 7969732112650693017622) (lf 123710025179297) (lf 123710025179297)) (lf 3424599)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 14228693124) (lf 1117021358502264932) (lf 14228693124) (lf 14228693124)) (node (lf 131407411962027) (lf 7969849215037097885734) (lf 131407411962027) (lf 131407411962027)) (lf 1138712)) (node (node (lf 819750800901554310) (lf 16643981388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553310987325458780586000) (lf 12349390886) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1728691) (lf 105562176667712))) (node (node (node (lf 42334217805837) (lf 123151745384472) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378131176212152338) (lf 105558217130048) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 14967070923) (lf 1044931879968833548) (lf 14967070923) (lf 14967070923)) (lf 3227943)) (node (node (lf 47832447000599) (lf 589864) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 139646433263692) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 1044949472826228758) (lf 15772442819) (lf 15772442819)) (lf 3391845)) (node (node (lf 14966841503) (lf 981879283478380588) (lf 14966841503) (lf 14966841503)) (node (lf 1477229061188665412) (lf 90169885884436) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 110621361578709332299202606) (lf 999907981276201030) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 327691)) (node (node (lf 15772000427) (lf 16107044950) (lf 15772000427) (lf 15772000427)) (node (lf 14698586323) (lf 13154844740) (lf 14698586323) (lf 14698586323)) (lf 17114783975) (lf 139646433067019)))) (node (node (node (node (lf 1138821) (lf 1117015860944044043) (lf 1138821) (lf 1138821)) (node (lf 95119165653132) (lf 17046683748) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775721031) (lf 111063962566726) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884563509310)) (node (node (lf 1695879) (lf 1053968763756265496) (lf 1695879) (lf 1695879)) (node (lf 105015642841255) (lf 9150593972437638709312) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701903) (lf 828750302298767380) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 10537361555) (lf 126450682921000) (lf 10537361555) (lf 10537361555)) (node (lf 106115221553312) (lf 1080987063388209238) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407277777063) (lf 1044949473497317408) (lf 131407277777063) (lf 131407277777063)) (lf 3441009)) (node (node (lf 1008911880453062800) (lf 12885606464) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495239061920104516) (lf 114359276273686) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372026984762097385646) (lf 8781623070961850581072) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 14630469643))) (node (node (node (lf 1409392645) (lf 11543085080) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 1053942375476953142) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 6051198665889813790732) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (node (lf 12819194011) (lf 136347495612488) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018337) (lf 7453367392674450538516) (lf 53332690018337) (lf 53332690018337)) (lf 3457357)) (node (node (lf 10477894764999764770828) (lf 128649974808616) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55530505150531) (lf 8855491117547673960538) (lf 55530505150531) (lf 55530505150531)) (node (lf 16644907238) (lf 8191210142822503530532) (lf 16644907238) (lf 16644907238)) (lf 3416479)) (node (node (lf 55528088969251) (lf 15704342600) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040730831) (lf 118757993938976) (lf 16040730831) (lf 16040730831)) (lf 974947) (lf 100064618414134))) (node (node (node (lf 1368199) (lf 105558888153112) (lf 1368199) (lf 1368199)) (node (lf 132504104607919) (lf 8634058111277509328950) (lf 132504104607919) (lf 132504104607919)) (node (lf 15034163412) (lf 7969714092754625363980) (lf 15034163412) (lf 15034163412)) (lf 3293463)) (node (node (lf 14161240211) (lf 85768618557468) (lf 14161240211) (lf 14161240211)) (node (lf 96114251527134608588390430) (lf 139646433149004) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101206689) (lf 936849887629803542) (lf 15101206689) (lf 15101206689)) (lf 3440987)) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 84671790792716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139946) (lf 1071984265803972646) (lf 130857656139946) (lf 130857656139946)) (lf 9060401176)) (node (node (lf 8486322024707295297670) (lf 123159530176596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430990) (lf 118758396592166) (lf 131956429430990) (lf 131956429430990)) (lf 8121147495) (lf 1035933476472012864))) (node (node (node (lf 95118293049477) (lf 116554004594712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 954868679756578880) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 84023517546408279781031942) (lf 14630469672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833775) (lf 1008922871206690900) (lf 140200551833775) (lf 140200551833775)) (node (lf 195719848542244) (lf 7453205266386399789082) (lf 195719848542244) (lf 195719848542244)) (lf 3539301)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 104463537258516) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 999913478834339920) (lf 132507192090799) (lf 132507192090799)) (lf 123154362794024)) (node (node (lf 1417261) (lf 14630551642) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 14497022040) (lf 1744981) (lf 1744981)) (lf 206716307161176) (lf 1053958870366240852)))) (node (node (node (node (lf 1138823) (lf 1144046255204073483) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 15570878534) (lf 52232641372183) (lf 52232641372183)) (lf 140204310257855)) (node (node (lf 7600842271574581133446) (lf 864776894657396764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 1144019866924908608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 7231862348601457147924) (lf 140202833862875) (lf 140202833862875)) (lf 3195205)) (node (node (lf 8043492070650799079562) (lf 116554004594728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570617411) (lf 131948912345174) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 1044926384021225508) (lf 135805726941351) (lf 135805726941351)) (lf 3359091)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 87971265249306) (lf 1695823) (lf 1695823)) (lf 202317723713616) (lf 15435874315))) (node (node (node (lf 4630814725) (lf 589848) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 100061330112566) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 7674512144379207122956) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 3422724115) (lf 10469802012) (lf 3422724115) (lf 3422724115)) (node (lf 12752076954) (lf 139646433263688) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315872) (lf 1044942875622146068) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244369)) (node (node (lf 10537361549) (lf 105564659515436) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 1080987063388242016) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 8191264186018032074788) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 11544076450) (lf 14227767372) (lf 11544076450) (lf 11544076450)) (node (lf 14966972615) (lf 12349374500) (lf 14966972615) (lf 14966972615)) (lf 811059) (lf 100064618528822))) (node (node (node (lf 221195) (lf 116553870278680) (lf 221195) (lf 221195)) (node (lf 132504104607889) (lf 9150593966940080570422) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007636) (lf 8191102043237306908684) (lf 136354476007636) (lf 136354476007636)) (lf 3293467)) (node (node (lf 85771907383428) (lf 8486511165991677591580) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575583) (lf 1035951066443415628) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 1071957876451164182) (lf 6913040483) (lf 6913040483)) (lf 3375457)) (node (node (lf 10805829783) (lf 1008900880974020652) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 108861046964236) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856929895) (lf 7969876242132420296752) (lf 62129856929895) (lf 62129856929895)) (lf 131950455947288)) (node (node (lf 162730942472228) (lf 131955623329876) (lf 162730942472228) (lf 162730942472228)) (node (lf 1080987069898670224) (lf 118758665027626) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800663) (lf 123154362794056))) (node (node (node (lf 774704907278172292) (lf 1117009263874179096) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 1053947873035124800) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843419) (lf 8191264172823892541452) (lf 1843419) (lf 1843419)) (lf 3309867)) (node (node (lf 100066162565254) (lf 15704342568) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362592305) (lf 1117009263874195540) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 127555698114586) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 87046200935750735069642768) (lf 12214517814) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206509461699) (lf 114359142055956) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203907735727) (lf 127558248497246) (lf 140203907735727) (lf 140203907735727)) (lf 12214255627)) (node (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 107764890763326) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905775456473) (lf 126452897726550)))) (node (node (node (node (lf 1204363) (lf 85767007469592) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 118761215164496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140204243140798)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 12886417590) (lf 136347495530568) (lf 12886417590) (lf 12886417590)) (node (lf 140202699612319) (lf 8781388850795878055956) (lf 140202699612319) (lf 140202699612319)) (lf 3424585)) (node (node (lf 2214830107) (lf 128649974693928) (lf 2214830107) (lf 2214830107)) (node (lf 14161584323) (lf 1144046255204073558) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 8191147092427720228900) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375481)) (node (node (lf 11476967587) (lf 139650862661696) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 15570518042) (lf 7449747535) (lf 7449747535)) (lf 132507192074417) (lf 15704612970))) (node (node (node (lf 11074183301) (lf 14630469656) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 1144014369366573110) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972287513) (lf 6272586616372495335436) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 3422773267) (lf 136349911810076) (lf 3422773267) (lf 3422773267)) (node (lf 532509) (lf 1053958868151468108) (lf 532509) (lf 532509)) (node (lf 15101321433) (lf 8191291198819703324692) (lf 15101321433) (lf 15101321433)) (lf 3473749)) (node (node (lf 720662262378037388) (lf 11543429164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14228693186) (lf 8855491120846208843872) (lf 14228693186) (lf 14228693186)) (node (lf 1630363545428901930) (lf 8781650068370359042084) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060401163)) (node (node (lf 56628540153895) (lf 819276) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395977) (lf 114360215797796) (lf 53331750395977) (lf 53331750395977)) (lf 2023635) (lf 1080963975187660854))) (node (node (node (lf 1269899) (lf 131948912115736) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880016) (lf 9371981917422762115126) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275482) (lf 8191120057635816423436) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321)) (node (node (lf 954848892909928580) (lf 11543085096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 1144037459110920268) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 7969885235038023893014) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 12819095707) (lf 1116987273641558060) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 15570403340) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574767) (lf 127556101013566) (lf 69826572574767) (lf 69826572574767)) (lf 10470121500)) (node (node (lf 11745468587) (lf 15033172054) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 114361021104176) (lf 6107603027) (lf 6107603027)) (lf 7986667575) (lf 123151745384459))) (node (node (node (lf 1302673) (lf 136347495612440) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 8265096213702441074752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843357) (lf 7231799298206673846292) (lf 1843357) (lf 1843357)) (lf 3359031)) (node (node (lf 48930482233367) (lf 1008911876090232872) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047604256) (lf 1080980466318475348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 8191093047033168429088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457387)) (node (node (lf 106113677893777) (lf 126456051843126) (lf 106113677893777) (lf 106113677893777)) (node (lf 1053955576127045770) (lf 130851816718356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773485263) (lf 7969903274725300846660) (lf 140203773485263) (lf 140203773485263)) (lf 589835)) (node (node (lf 3020201997) (lf 128657893703776) (lf 3020201997) (lf 3020201997)) (node (lf 14295916741) (lf 15570812990) (lf 14295916741) (lf 14295916741)) (lf 136905708339416) (lf 139646433148939))))) (node (node (node (node (node (lf 548883) (lf 1035951068658057312) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 15704342628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 122058944790596) (lf 119311307415701) (lf 119311307415701)) (lf 69826438225983)) (node (node (lf 1695883) (lf 1080987063388209176) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 981890278594658368) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 7969687075554907602964) (lf 69825498701915) (lf 69825498701915)) (lf 3277119)) (node (node (lf 85232590831888008332066826) (lf 128649974579240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 1053962166686400598) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108608643239) (lf 7969876233336327274528) (lf 128108608643239) (lf 128108608643239)) (lf 3342703)) (node (node (lf 1008911880453079196) (lf 12885491776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921869) (lf 12349259798) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762366017710) (lf 8781623064364780814404) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 14228217940))) (node (node (node (lf 1597603) (lf 327704) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 8043645207327418089526) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603545) (lf 130856380121176) (lf 48934106603545) (lf 48934106603545)) (lf 3260675)) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 1117009263874179144) (lf 16644571321) (lf 16644571321)) (node (lf 1144037465621381278) (lf 936849887495585812) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342667)) (node (node (lf 2214830101) (lf 1117012562409111592) (lf 2214830101) (lf 2214830101)) (node (lf 14161633475) (lf 1080983764853358682) (lf 14161633475) (lf 14161633475)) (node (lf 136355549880550) (lf 127555698196516) (lf 136355549880550) (lf 136355549880550)) (lf 3506553)) (node (node (lf 15235080355) (lf 15033172040) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 107762877497376) (lf 14027448523) (lf 14027448523)) (lf 132507124760752) (lf 17046683659))) (node (node (node (lf 319495) (lf 16107044888) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 1116992771199778870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426767385) (lf 6272613637970259607564) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 12013723795) (lf 1116978477548535836) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 6711590988) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 8191093041535610290198) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 2080595991) (lf 128654404042796) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1144042956669141092) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7969876236634862157862) (lf 131407411765419) (lf 131407411765419)) (lf 9060286488)) (node (node (lf 1035923583015338118) (lf 17046683724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901283135817486237712) (lf 107763280150566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 135255098540210) (lf 981890277923356683))) (node (node (node (lf 80999653353768227677749252) (lf 6711509016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 954868679756546112) (lf 1499315) (lf 1499315)) (node (lf 14967070875) (lf 882806691430170636) (lf 14967070875) (lf 14967070875)) (lf 3309863)) (node (node (lf 47832446984211) (lf 622632) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325175) (lf 1080990361923141708) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 8191327228716233981974) (lf 15772442787) (lf 15772442787)) (lf 3424613)) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 1477229061658452036) (lf 91269397528596) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 132507192090855) (lf 127556637884486) (lf 132507192090855) (lf 132507192090855)) (lf 100064618266664)) (node (node (lf 15772016811) (lf 16643981398) (lf 15772016811) (lf 15772016811)) (node (lf 14295916739) (lf 13289062470) (lf 14295916739) (lf 14295916739)) (lf 17114783927) (lf 116557292945492)))) (node (node (node (node (lf 1204357) (lf 1117015862219309152) (lf 1204357) (lf 1204357)) (node (lf 96768634421388) (lf 128658296356966) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775720983) (lf 114362497499206) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884026638398)) (node (node (lf 1433759) (lf 1144040757645852696) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 9371954901322555981888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 7969714097152671875092) (lf 69825498701855) (lf 69825498701855)) (lf 3506497)) (node (node (lf 14698127515) (lf 128649974612008) (lf 14698127515) (lf 14698127515)) (node (lf 4765294659) (lf 1117015860944044118) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 8191327234213792120864) (lf 135805324288199) (lf 135805324288199)) (lf 3457393)) (node (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 118757322850326) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372022478413690945710) (lf 1044957173300052048) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 14630871130))) (node (node (node (lf 2483134469) (lf 94563771711512) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 1080963973643829302) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 828743704692031500) (lf 66526426882121) (lf 66526426882121)) (lf 3514795)) (node (node (lf 936845490254913676) (lf 10469687324) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12013887643) (lf 139646433149000) (lf 12013887643) (lf 12013887643)) (node (lf 53332689952801) (lf 7674728321559367811092) (lf 53332689952801) (lf 53332689952801)) (lf 3490125)) (node (node (lf 88521223397517) (lf 1053968763756265512) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 9372063002007264231514) (lf 55531042021443) (lf 55531042021443)) (node (lf 16644964585) (lf 1044939578160955428) (lf 16644964585) (lf 16644964585)) (lf 3359103)) (node (node (lf 55528357437477) (lf 16107044936) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 122056528871456) (lf 13893198023) (lf 13893198023)) (lf 974931) (lf 100060390408203))) (node (node (node (lf 1630343) (lf 1035933474257109016) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 828752500785184780) (lf 136354476007636) (lf 136354476007636)) (lf 3522841)) (node (node (lf 1220629) (lf 8265123215508996046876) (lf 1220629) (lf 1220629)) (node (lf 11732696719070564040734) (lf 1008926169741606988) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709622460577) (lf 972878684648833046) (lf 123709622460577) (lf 123709622460577)) (lf 3473755)) (node (node (lf 6375596055) (lf 819749695013699628) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 87970325725196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857655943338) (lf 1044931881982099498) (lf 130857655943338) (lf 130857655943338)) (lf 123154362794008)) (node (node (lf 26940786663461) (lf 14227898452) (lf 26940786663461) (lf 26940786663461)) (node (lf 123159329751184) (lf 122056931524646) (lf 123159329751184) (lf 123159329751184)) (lf 8121147479) (lf 1053947873035026443))) (node (node (node (lf 702640716170477700) (lf 1008922871206674456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466515) (lf 105558888251456) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 7969876222341210996748) (lf 122610245001371) (lf 122610245001371)) (lf 3522857)) (node (node (lf 819742003734659206) (lf 15033172008) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 116554944135252) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603336999258325028) (lf 7969714100451206758426) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079)) (node (node (lf 53328528744465) (lf 12214403126) (lf 53328528744465) (lf 53328528744465)) (node (lf 99739700883462732043010058) (lf 107762072190996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 127557308973136) (lf 140203907735783) (lf 140203907735783)) (lf 11543085067)) (node (node (lf 26941055131685) (lf 126458467762266) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 14899675230) (lf 48933972254741) (lf 48933972254741)) (lf 25233924214) (lf 1144030862041055239)))) (node (node (node (node (lf 1204359) (lf 85764591550488) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 131957099724906) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 114362765934666) (lf 65426780905495) (lf 65426780905495)) (lf 140203773386943)) (node (node (lf 2214731789) (lf 85766739132444) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 116553870311496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862863) (lf 7305649324896429572116) (lf 140202833862863) (lf 140202833862863)) (lf 3211591)) (node (node (lf 1286173) (lf 981901273039798312) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 139646433263702) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 1044928583044513828) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 3422871587) (lf 128655746220096) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 12349292570) (lf 5436465227) (lf 5436465227)) (lf 202317723713584) (lf 15704342535))) (node (node (node (lf 10000375941) (lf 622616) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1008906378532192310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 7969660049559096819724) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 11946770586) (lf 1117024657037197384) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457250336) (lf 7969885233938512265236) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445)) (node (node (lf 10805813397) (lf 11543314476) (lf 10805813397) (lf 10805813397)) (node (lf 55531042086981) (lf 1144037459110953056) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1044949473765752868) (lf 58830516477995) (lf 58830516477995)) (lf 3473791)) (node (node (lf 11074289796) (lf 704588) (lf 11074289796) (lf 11074289796)) (node (lf 16040714439) (lf 104464611000356) (lf 16040714439) (lf 16040714439)) (lf 679987) (lf 1008906381149601846))) (node (node (node (lf 352267) (lf 5771952152) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1080963973644058678) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 7010528436916257636364) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 954848892909928580) (lf 9371954881531346681884) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114341567) (lf 1053965465221333068) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 7969849206241004863510) (lf 7181475939) (lf 7181475939)) (lf 3408225)) (node (node (lf 12819112095) (lf 94564711465004) (lf 12819112095) (lf 12819112095)) (node (lf 126457663250566) (lf 111060070252556) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826572574827) (lf 1044942877501194288) (lf 69826572574827) (lf 69826572574827)) (lf 136348502523928)) (node (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 12349472816) (lf 131956429430928) (lf 131956429430928)) (lf 8523800631) (lf 128649974579211))) (node (node (node (lf 81605370723245044590002182) (lf 123151745466392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 1080969471202000960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794261) (lf 8781559983183671934988) (lf 1794261) (lf 1794261)) (lf 3178801)) (node (node (lf 819742003734659206) (lf 16107044904) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592289) (lf 9150566961834990714964) (lf 4362592289) (lf 4362592289)) (node (lf 56631493189671) (lf 7969930273233320935450) (lf 56631493189671) (lf 56631493189671)) (lf 3359083)) (node (node (lf 87046201075363972919787536) (lf 119858981978166) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129207314800843) (lf 118757188632596) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485287) (lf 130857454469230) (lf 140203773485287) (lf 140203773485287)) (lf 12886007872)) (node (node (lf 3020251149) (lf 139652607492186) (lf 3020251149) (lf 3020251149)) (node (lf 1531272257522401300) (lf 108864402407486) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136905775456441) (lf 131950455947350)))) (node (node (node (node (lf 1335435) (lf 85767678558232) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 139654083887216) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 122059750096976) (lf 1777753) (lf 1777753)) (lf 140203706269886)) (node (node (lf 5436088337) (lf 774704902915325980) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 139646433067080) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621479630) (lf 7969741118750436147220) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3457353)) (node (node (lf 15944730714125) (lf 136347495612456) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1144050653250650198) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 1044931881579446308) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 12013838499) (lf 622664) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 90170691190816) (lf 5302214727) (lf 5302214727)) (lf 132507191877809) (lf 16107044875))) (node (node (node (lf 13221666949) (lf 15033171992) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 981884780365398070) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865689) (lf 828747003226963980) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 368669) (lf 1080980466318344268) (lf 368669) (lf 368669)) (node (lf 15101321425) (lf 8191327227616722354196) (lf 15101321425) (lf 15101321425)) (lf 3490133)) (node (node (lf 1302559) (lf 119858310889516) (lf 1302559) (lf 1302559)) (node (lf 116561454579844) (lf 9150666047623862812768) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 999900283486847014) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060024344)) (node (node (lf 88858040197222780681601030) (lf 15435874380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843418185) (lf 118758262374436) (lf 62127843418185) (lf 62127843418185)) (lf 2023603) (lf 105562176553024))) (node (node (node (lf 1400971) (lf 136347495497752) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863632) (lf 9371999931821271629878) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224209946) (lf 1044928581433901068) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)) (node (node (lf 116558702747780) (lf 1116987273641295912) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117039) (lf 126450683117644) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772475619) (lf 7969903249436533407766) (lf 15772475619) (lf 15772475619)) (lf 3514795)) (node (node (lf 14966579355) (lf 1144008871808434220) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 82473304375316) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 909834889216999492) (lf 69826438324327) (lf 69826438324327)) (lf 954848888546885643)) (node (node (lf 129204361732267) (lf 819286) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 118759067680816) (lf 6107619411) (lf 6107619411)) (lf 17114800375) (lf 6711509003))) (node (node (node (lf 1433745) (lf 139646433148952) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 8486457142587358347328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745053) (lf 7969669061156398088212) (lf 1745053) (lf 1745053)) (lf 3424567)) (node (node (lf 48930482233365) (lf 5100863528) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389105) (lf 1117009263874310228) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 1044925284241145888) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506539)) (node (node (lf 123708011454621) (lf 128655075131446) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053962173398212746) (lf 87970996813846) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485231) (lf 7969930296323065118788) (lf 140203773485231) (lf 140203773485231)) (lf 1138760)) (node (node (lf 97318390292645) (lf 131956428636256) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 108864805060676) (lf 14295916693) (lf 14295916693)) (lf 136905708339384) (lf 1008926169741606923))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080987064931844192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470564) (lf 16107044964) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295802005) (lf 15570862148) (lf 14295802005) (lf 14295802005)) (lf 1720444884563640414)) (node (node (lf 1302663) (lf 1144037459110920216) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 8486484164185122619456) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034719) (lf 6051252713483388846100) (lf 53332690034719) (lf 53332690034719)) (lf 3309887)) (node (node (lf 10404368998033136959498) (lf 116553870311464) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272032) (lf 1117012562409111638) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726957799) (lf 1044942876427452448) (lf 135805726957799) (lf 135805726957799)) (lf 3375473)) (node (node (lf 8265006124671624773776) (lf 12885524544) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336231399437) (lf 107762206408726) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 1044949476047454278) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 704523))) (node (node (node (lf 7158066364012550996100) (lf 105557411561496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 100060658991158) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348809) (lf 15571075166) (lf 53332287348809) (lf 53332287348809)) (lf 3318163)) (node (node (lf 11879587985) (lf 10469572636) (lf 11879587985) (lf 11879587985)) (node (lf 12819259563) (lf 1144030862041055304) (lf 12819259563) (lf 12819259563)) (node (lf 1144036915530023070) (lf 1071957876316946452) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375437)) (node (node (lf 2214830093) (lf 1053965465221333032) (lf 2214830093) (lf 2214830093)) (node (lf 15235375299) (lf 1144034160576069722) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880550) (lf 1071957877390688292) (lf 136355549880550) (lf 136355549880550)) (lf 3187075)) (node (node (lf 15235113123) (lf 819272) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 108862389141536) (lf 14027448519) (lf 14027448519)) (lf 1085498367650955440) (lf 864791193073483830))) (node (node (node (lf 581639) (lf 16643981336) (lf 581639) (lf 581639)) (node (lf 106114751783085) (lf 8265123229802647207990) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 828750301761896460) (lf 136904298930389) (lf 136904298930389)) (lf 3227927)) (node (node (lf 14161207443) (lf 1144000075715411996) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672799) (lf 128649974693964) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272273) (lf 7969786155846221561878) (lf 15101272273) (lf 15101272273)) (lf 3359067)) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 1144046255204073572) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 1044949473899970598) (lf 129207851638955) (lf 129207851638955)) (lf 9060319256)) (node (node (lf 1035927981061849222) (lf 14227783764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353743) (lf 108862791794726) (lf 132506252353743) (lf 132506252353743)) (lf 2023543) (lf 1008911876090232843))) (node (node (node (lf 81000833945388945089052676) (lf 126450682920984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 1008911876090298432) (lf 12282388643) (lf 12282388643)) (node (lf 14698504347) (lf 909828289194442764) (lf 14698504347) (lf 14698504347)) (lf 3408169)) (node (node (lf 84022336846697872777953286) (lf 14227767336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325167) (lf 1144040757645852748) (lf 17114325167) (lf 17114325167)) (node (lf 1053968771877191842) (lf 6051252716781923729434) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3457381)) (node (node (lf 35736342732825) (lf 1144008871808630828) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 96766955749396) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 936859785516154954) (lf 140203907735787) (lf 140203907735787)) (lf 105562176487464)) (node (node (lf 15771984035) (lf 17046683734) (lf 15771984035) (lf 15771984035)) (node (lf 14295916691) (lf 13557497930) (lf 14295916691) (lf 14295916691)) (lf 16577781943) (lf 1035944471856726100)))) (node (node (node (node (lf 1335429) (lf 1144037459110920203) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 118760544075846) (lf 48934106488855) (lf 48934106488855)) (lf 140204310388959)) (node (node (lf 1695903) (lf 1144050653250650136) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1053947873035321408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 6125057704176870785044) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 14698143899) (lf 131948912148520) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 126450683117654) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 828753601907441700) (lf 128108608413863) (lf 128108608413863)) (lf 3482023)) (node (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 122055857782806) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 8781650092559614853200) (lf 1974385) (lf 1974385)) (lf 15033524320))) (node (node (node (lf 4630618117) (lf 12214255640) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1144014369366540342) (lf 12819226791) (lf 12819226791)) (node (lf 48934106505241) (lf 7231790286609372577804) (lf 48934106505241) (lf 48934106505241)) (lf 3383707)) (node (node (lf 1543675923) (lf 119857237147676) (lf 1543675923) (lf 1543675923)) (node (lf 12752142506) (lf 1117015860944044104) (lf 12752142506) (lf 12752142506)) (node (lf 53332287299617) (lf 7969876226739257507860) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 10805813403) (lf 1080992560946429992) (lf 10805813403) (lf 10805813403)) (node (lf 46734412161093) (lf 1035951066443448416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 8191246171619522560036) (lf 1925227) (lf 1925227)) (lf 3383707)) (node (node (lf 10773348923200854310916) (lf 16643981384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 15570567200) (lf 14966972619) (lf 14966972619)) (lf 974899) (lf 100060658843659))) (node (node (node (lf 1138699) (lf 1144019866924613656) (lf 1138699) (lf 1138699)) (node (lf 132504104607917) (lf 8486511180285328752694) (lf 132504104607917) (lf 132504104607917)) (node (lf 16644776148) (lf 8191093036038052151308) (lf 16644776148) (lf 16644776148)) (lf 3195163)) (node (node (lf 46731190542357) (lf 981870487385358364) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575607) (lf 119853479051340) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976446263456) (lf 999900282413105174) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490139)) (node (node (lf 6375858207) (lf 9371765739143089799212) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 12349177868) (lf 113263053914246) (lf 113263053914246)) (node (lf 129207784521898) (lf 127555698245674) (lf 129207784521898) (lf 129207784521898)) (lf 123151744958475)) (node (node (lf 1333091880732508196) (lf 126458065109076) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 131955422773392) (lf 15570616358) (lf 131955422773392) (lf 131955422773392)) (lf 8121147447) (lf 5100863495))) (node (node (node (lf 774698310208405636) (lf 116554944118808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 1008911876090331200) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8191246158425383026700) (lf 120410684874907) (lf 120410684874907)) (lf 3195179)) (node (node (lf 86871553228934) (lf 819240) (lf 86871553228934) (lf 86871553228934)) (node (lf 9371810785588483047582) (lf 1053958868151484500) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603336999258325028) (lf 7453250302382673575962) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231)) (node (node (lf 53330676293657) (lf 12214435894) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 108861583835156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 999917876880851032) (lf 132507192058063) (lf 132507192058063)) (lf 94563771711499)) (node (node (lf 26941055131661) (lf 128657491050586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 1900728) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 206716307161176) (lf 123154362794070)))) (node (node (node (node (lf 1335431) (lf 10469212184) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 136355146301546) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 118760812511306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204243271902)) (node (node (lf 3288473613) (lf 1008892084880736284) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 123151745384520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862815) (lf 7674584206371291693076) (lf 140202833862815) (lf 140202833862815)) (lf 3227975)) (node (node (lf 18143888236565) (lf 1053958868151468072) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1117019159478976598) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 828759099465662500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424627)) (node (node (lf 6644097059) (lf 131954281152576) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 108861986488346) (lf 5436465223) (lf 5436465223)) (lf 202317723467824) (lf 15704580202))) (node (node (node (lf 11074117765) (lf 14227767320) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 100062269636662) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 7969669056758351577100) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 3422740499) (lf 128653330300956) (lf 3422740499) (lf 3422740499)) (node (lf 104465551409306) (lf 116554004594764) (lf 104465551409306) (lf 104465551409306)) (node (lf 12986944728738332016672) (lf 7674755343157132083220) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391829)) (node (node (lf 10805813389) (lf 11543347244) (lf 10805813389) (lf 10805813389)) (node (lf 55531042021381) (lf 8855473106447699329120) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 8781587017975575740452) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506559)) (node (node (lf 94569074278532) (lf 14630469708) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 107763145932836) (lf 16040845519) (lf 16040845519)) (lf 1666396739890462770) (lf 1008906378532012043))) (node (node (node (lf 614411) (lf 123151745351704) (lf 614411) (lf 614411)) (node (lf 1080969475564880044) (lf 1144014369366769718) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 116558702747794) (lf 1035913683048103964) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372719) (lf 1080987063388209228) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 7969876227838769135638) (lf 6778806339) (lf 6778806339)) (lf 3440993)) (node (node (lf 14966595743) (lf 1144008871808401452) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 114358605185036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574823) (lf 8191327243009885143088) (lf 69826572574823) (lf 69826572574823)) (lf 10470088732)) (node (node (lf 10994466657705893576714) (lf 139652204838996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 107763951239216) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 119852807847947))) (node (node (node (lf 1187979) (lf 6711590936) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 1116998268757835840) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794205) (lf 8781650055176219508748) (lf 1794205) (lf 1794205)) (lf 3211569)) (node (node (lf 18143619768341) (lf 16643981352) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1008922871475208276) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 828752502127362080) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (node (lf 129207314768067) (lf 122055723565076) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 1044942878440718398) (lf 131407411994831) (lf 131407411994831)) (lf 12885426187)) (node (node (lf 3288703013) (lf 15033204832) (lf 3288703013) (lf 3288703013)) (node (lf 14564368595) (lf 118760007204926) (lf 14564368595) (lf 14564368595)) (lf 136905775325369) (lf 136348502523990)))) (node (node (node (node (lf 1597579) (lf 981870486713761816) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 139654620758136) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 15570960464) (lf 53332287348821) (lf 53332287348821)) (lf 1148553160883421374)) (node (node (lf 5436219409) (lf 7822194192156302082076) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 116554004594760) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 1044926382947483668) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490121)) (node (node (lf 1946378261) (lf 1008926169741606952) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 1008926170010091610) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 855785095276511268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 15235063971) (lf 14227767368) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 91270202834976) (lf 7449731147) (lf 7449731147)) (lf 132506789224625) (lf 16643981319))) (node (node (node (lf 13221798021) (lf 819224) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 1008906378532274230) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769417) (lf 7453178237092054122508) (lf 66526963769417) (lf 66526963769417)) (lf 3227925)) (node (node (lf 12013707411) (lf 864776896133988380) (lf 12013707411) (lf 12013707411)) (node (lf 173727132516380) (lf 1117009263874179148) (lf 173727132516380) (lf 173727132516380)) (node (lf 15101321377) (lf 828752501456273430) (lf 15101321377) (lf 15101321377)) (lf 3359063)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 13222035588) (lf 9372063005305799114848) (lf 13222035588) (lf 13222035588)) (node (lf 13355938164155175485482) (lf 127555698212902) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 196615)) (node (node (lf 88859811120685952352403462) (lf 15704342604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 122056797306916) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 105558217064459))) (node (node (node (lf 1663115) (lf 139646433034264) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 8781415867995595816972) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941)) (node (node (lf 1237015) (lf 12214255656) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 131948912345164) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 8191264178321450680342) (lf 15504007363) (lf 15504007363)) (lf 3539297)) (node (node (lf 12819095703) (lf 954857685714108460) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 84672327663636) (lf 48933703852101) (lf 48933703852101)) (node (lf 110620845065368920025317422) (lf 936856486981271620) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94567328481320)) (node (node (lf 11611234467) (lf 15435874390) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 15570698288) (lf 5839151123) (lf 5839151123)) (lf 16712130791) (lf 128649974611979))) (node (node (node (lf 1695889) (lf 1117012562409111576) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 8855392024062220468288) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159933780124) (lf 6051225691885624573972) (lf 123159933780124) (lf 123159933780124)) (lf 3473719)) (node (node (lf 1261056276323049492) (lf 116553870278696) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691389089) (lf 1144030862041186388) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238163494748198) (lf 8781388857392947822624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260783)) (node (node (lf 123708011454609) (lf 131953610063926) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173196812426) (lf 90170020102166) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773452495) (lf 8191291225207982391364) (lf 140203773452495) (lf 140203773452495)) (lf 622599)) (node (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 111063828348996) (lf 117112149942421) (lf 117112149942421)) (lf 136905708208312) (lf 1144034160575987723))))))
set_option maxRecDepth 524288 in
private def p27463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ae6e681b48407028c1014e4b8156392a734c3b306ad080e101803700dd399e2b3854c9ccb089c2cd82589c9f02441e64dc985de371613282b48e5f0b4c049472b844a058c72b47298b16162426e854e8e4f15a40494659807e0cf2319c0ef00460d3a033c17300ce18cc32c472187660d5238cc4dd0a391c5e1d9834e8e27163c294470f804a06d231ac025067d0f1631a83c48c8319043124351876a0d42382c61504660bba381c6c708b10c76054818286370c7418d85c48e031b6c25846fb88fa0362016c097005a07e412246f581520f3214ac3db065e0fba146c28d0b7a0a52122c05104891bce10d8e4e8de311f46e4436f80763712073c14101cd040e0298102837b01140de41d980aa0762082c0530209041e029810680cb0144032434b80ae0dba023c04706950d36023834c837f01140df40eb808603aa074c04301d10db602b836c80cf0144033437180ae0dc2372c7210e2d1b7639086f08d871c84361469b8e421a6a33ec7210cf919a639086688d531c8437246918e561aa232ac72b0ca9188e38c86228cbf1c6432f463f8e3218fa31ac7270c691a3e348868e8cdb1a44336464d8d22193236dc6dd0db51b3e36e86ce8d7b1b7435e46ad8dba1ab234fc6dd0d3d1bb638786fa8dcf1c3c37946ab8e1e1aaa34ec70f0d391b4638786e68b6f1cbc2db46938e5e1bd2345c72f0dd91a063458704857f1b4415f42638da2098a33cc6d10e051976380865c8c431ca431046298e521a4a2dbc7130b6d0afe34082be84c719e413140078c52001a312c625000d188e31180068c4318840034e31809638c20d3c05d034d376e02e8dda86f3017c1bc407380b201ca037c05900dd070e02581c286f7017c1bd437f80be0dfa0e5c04b0395071e02581c6838b012c0e241c9809607220f4c05d03d103ce02480f281eb012407a407180b201c2078c04901e103be02480ee8197016c065411380b6044a1a9c04d06a50d5602683549bdf177c6f74dbb863e36ea6ccc04b1b3105c632d81709cc7138c013406d80b201b2076c04902a603b2730c1570986060a1abc04d06ad397e2b3861c9cbb02a41e746878da21a1a352c68b0d49039e05780f701cd396e02d815d1cad18ee116858c80eb18ec03a4e5986060a6a72bc0ab0752024a320c7010c81395638a86ee8d431a5439486a09ca70174110809286fb017c1be4e5184a2024a328c0750ca203a21c0c05f0701393e0a38053016a09cc71146af80fe096a1e2c6af078939362cc851c859b181416646358c6a01d238ac72b0e2a16da725c59f04b5392601d80d29c8f181416546858e021a12339c6d10ce53916024816101dd390e0cd8208837302f40dc4e4185fa166c12d4e3f806e08040cd81b09c7b089c2d04e3b87ba120c22d4e3989062cd271bc3db07dd075e02a81d69c6b093c0d84e339086274406788b69c63088c0e1466b8e1e19aa316c62d0d7938be1ea84b29c5b17242f64e2b8e621b2639586c89c5312cc1ea85ee8e3f1c8438f463d8c7a01d2362c6c50dba1cda35bc72b0d6d389e2e984890c151cb6397872d1c1538961d58092837301240af81b88cc71c643314e23808601d432880ea9c4302a426681888c671ca4319466f9b3e1b82330c6610e5219ba34bc17d061518e631c80748cef1c6434b424580ca091431987290ced387e02f8665874a024a324c64900e9191e38c86468ca3191c38c86388c9318ec32480e68c871c9c321464f8e02194231bc0750c9e1ca431b46278c4e199270ec5371c371cc437bc72b0ded06e614280ec836706cc00781b88ceb091403a86750e4e18d2386c7350b2a18ae315870c9b4317246d04e198ada186270bc43f0782375a70ac1a3034a1712709c3f11c231af42f7862d8c5a1c92317c62f0e59383e0b484b29c1b172c2f54e0b8b92182a317c62f0e3617ba20bc5d70692105a704c5e1053217fa703c5c90bdd381612085949c0712cc1ec86d71c031ae41f84dff8baa182a33dc72f0cf537f625886b70e561b526fdc3db07e109ee071827a8e2f1c5c2db46b98e421ae26fcc5dd0c3137de2178b8c9beb0bf42d24df38d6a1b1e39786c69be31b1c397871a9bdf148c2fd4ded882e37ae35a86bf8e5e1afa6f4c2b1056609ac0f44de79bc217126f2c3091bc7094c12580929bc3008401184e6834f069c11681e89bbf176c2158ddd81c610626edc22903d13766396872f0e0d375e2f584b107ab1c7c39086d687970f2c03f83d49bab175416182789ba710846e8c3d907dd373e0068023067937360ce819b0569372e16a82b09b9311e40c2818302aa0c126d6c31f1b59371e02f83ad063e0e026e2c0d3004206d26e1c07f011e060a6e0c35d18250d3e026834e8c931c04324450d8a0614342e24dbf810a022c0134dbd833a067c2e24dbb809a0eb41a74db98bba12726dbc5a10b52089c1db80928317055c24f4185831601ec0c24db58bba17fa6d9c3a907a536c6053830304b536be113858a9b5b017c1d683788943055c25f818286a3013418b8350893b1284047849c9b57173c22185ee9b530da429d4da78bda13ac6d2c71d0dc71cac3714da386d2117a6d0c5ed0c121c6c6cfc72f0e59032e06581129b3b173c2f74d9b87ca0f9c0134d99834208a40e54d9789060f7422c4d93884e0eec6c941cf8376073a6cac3bd07822b626c9c34906c1) (q (ReplayFast.packedGroup 6 0x34f60268c12999f17f43f98c268ee3333c5c7808700f230847d3877103121ef45d5477180922e34704873d1c12012c5e58049171a002400b81b5177a07345ee82fd17ee09cc3b84ccf971e1d0402680190012303c5d6c359067e300a3a9c74d07821d4a3e9c7d3083e10cc3e847d38fa610843f7476b839a2f723b3c04d184a13dc60747418e821dac043807903123e2c0448009002e06d45d68b8f177a306c5d58767039a308c7258bdc979b2e0c07c8b66975b2eb40258bca8ed73e2c025876b171e2f2a3b5c76b171f2e3c5d6cbad0fde11043e84bad885610bc3e94b8f8e9a1d14213874a8fe7022c0438fa48ed71fcc14c876b1f16022c04380490012005c5c68c1b094a1cf47c18bdd039a06d45de476b9f161dac3d9c04d009230845c7840f18211dae7c587f30fde2f34610876b0f861d2c043807902de06245d6476b80922e3c14c874b0f6603ec3b582ff17592f360258bcc8fe73e2c7d38049009a012c6b78d63199e34f420785ff0bbe17843b4c7f30f6606ec3b44fa78116021c2ff8fa58bba12927d1cbeb01f62e127d0cba316d201247cfc0f717092fe65c580f716e51dae0248b8f04e62fe23b3c76b02de1d9a7cecee10da53e6e2f085fc9f333e543054f978c0e3e5638087369f2707345ef47a78f6a05bc3d347bd8fa61d140b787bc9f231fbc0b787c29f1f0134025856d0a3d3e2e7c585f9011601e41e68c1e9cef022403c8e769f1b0b54184476584ca0a5a3a8c7510e8a0d243a5473d8e7a1da407187649f172fa47c4c08b00f20f327c3c04d17c93d467a88eac9f0b1afc3694f35811601e479a4f8381163c442ce859f1bf2177417e85fc9f03119c1bc4f7f84ca0ac27bec15901dd011e186835b008d3dee0088019003e00946cd84089ef30ed41ab4f77811e01fc0c44f7586320de27b9c5e50c313dc670a81c2820f115c08342cd829e087c1664f6f864e17127b6c217037d15061d88541064e0dea7b5cda91ed31bb43664f6781de0a5a7b2c83f1166033c4e64f638096071400e80929ec31c7437184e899bb10c40718c3719c20e1466e4f5f8ada3d762f186169eb7178429485fa9eb30ccc7abc4d509d13d562f282db0c353d4e19884e89deb055477a4ee9890a3ba42d885ad0a6e386c3034ee9890a3ba47a34f5188663d3e1998ebe9e9b1c242cb4f4b89a613a41c58f498d5a1ba2763c4d51d8e14da7a3c48508b13d162a984db0a6d3d0e11b85949e8306a42754f3f8d521c2a79ec1bb1a7d12d624084b49c33178c70c4f3b835a13c2321c1bb0c853ce61de85929e6f177c2fe4f358b320f4a799cd9f0c113cc635e83ee990715443044c2d9916320c08c8c2c9e5f0164005805d003a3c8a33cc05900ba093c10445638ac619e431e4c2b990e04646154f2d88e6060a795c4d509d53ca61b485369e4f0da422c47858eb61d0c067878484f7176c13d4deb8bb6038c21280cf083237ac1f84f2586d214f237dc0590036002c02d86fb0275140628085c49e4706d41054f21810601dc12d4f1f801600740da4f1d80be01747334f1b890a116a78cc6e50e653c5e041807704b1312e08e8c4a9e2b08a40d081c48d43365c21484830d921b54259439d80aa084431e437183320712188c39d06220d3435083709e27130c2524f1181560f42787c0a706060952257c21b029e18e2255c4ab095e3072786c5d10c113c2e053815501253c26053815701253c1e1da83548e5b1cb438d4f0589aa369a781c3db08b53c066d285ec9dff13542774efd870a0e0c6174d7986620da46bc4e979d2e14e277dc5951df318ac3914ef79c56116a2d7c29b0bfd09f61da861684ef09dc2d7827c828b00ec06c40b5828a02d40814ef580ba08ac0494187897e04dc0c3465180861942779c03f03693bc626f85e70b893bbe0ac80c301e93b261d68ec89ddb14e4775c2c103aa0aba774c6cf0e6e1b3437685550a6e09762d5860684af097403e82569dcf0b3c772c265055d3b8e76e84890d6a3b866cf86069dbf134c2754edd87b2107c1f84edb89fa3b6634586e09da30f647684ed7883e3b562448e2709663b4e36d87369da3107c71383f101bb1ae439940d781ba003406b4ecf8aaa1822766c299060d3b2e11582ee9d930c7c1ab4ec789d23ac635486f886873ac41c7433b867600441a14ec5807e0d0a761c6ab071d3b0624284b29d7f1adc37184e90b620fba75ec335071d3aee1ec86b707dd3ae634886d49d6f1bb429e4eb583c60ad2759c17d060d3ac634986a69d5f1adc2448ead8daa12c2755c48508b9380602980571d120f6c70086ca8d6318a43584ea98e3a17ba753c16f097139461248e509d4b15cc0494ea3849e0c22750c1e30a953a7e0f182ae9d3b1aac3664e9b849e169274cc05700aa3a2a74bc71f0df10e361df838c9d2b38ec749c6cb1d231c7c2f74e8f85aa1862746c3a90792024a745c4d50a793a261ed845e9d0f01640508092836300340d84e55862e0d3a321ce5509f918c601c806c80cb00ec0da402b8056010c04a806501ce190c318406582460192742c4dd0a913a0e31e8e818d0e0b2273fc22505fa392a73ec2270b3a0eac2c34e7b80b612542498093002a044a73cc46b0195398e2728e629cef167412d44e789ce171273ac15503010c8619183210b8939ce26683ca9ce30e9c1ab4e6f8ae2185a736c3db08b1) (ReplayFast.packedGroup 6 0x3e3c3a58beb082613045f6404d88261d2a00ac4a905950026026800517ca10343a38c0f01d62e9c00a8009098e3032004c4a9009a01245c48141015e03dc07486470cb601e4004809d02e60454091806d16a50b2e2568766829b01540c9862081d701343a38c0f00922e24057808b00f2184c07583cd181903ae5a582f1009a01245c482ff17ea052c0258bc706062f64109827301d6192c34382cb0c06053404f873b1c461bcc0288b97025a2d4a39dc04d0116021c1cc83951822302c23184a28c2701343a38c0f099a01245c48613015e05340be82a4829b012c0268bc700922e2404380791cc206040c18c1106060bfc266814d17b22fd46068213013e09cc1cc873b1c451d1e0268049171203e43a5440d809a00542068c0d0e8e303c1af8bfd067b0064004847906791d1e0268015000a01245c4874701ee13245d346138bf2111c3094747802a11e43a346138f96184a3a3c749009a00640048747067a0cbc5fe440d802a131c02680491712303c20684bd18210056026801517c91cb62f587b906c500560268b8f181e11442fc8d3c800b00547c48741009a001431ccbe517c60d645f440058e820014309c04d09db304c06acc0706b2307a002c00509da00563a08005002a0024263847908f60354309462780922e1c1ac8b8a8c271ed45b9451f9df2164a27cc049170e0d642638b8a89eb13347c444ed8bf211420dec7230be1063e0c781bc895704b403642758b3609d21a6c55709f502e62ab82c31e19001600c80150012001423d8479067a02e406d8b74826b17342f740b9802a002406d804d16de0d6c5b640059f12001425584ed026a02e42768135069a1f4c1ae840b06b61f942038c00826b021c03c8135030513b600a800908f611e406a44ab809a3e0c5b744158e822f8a208cc2306ba307a1a6c0491756306c5c684ad08261fba05cc481009a01245d38c0f09562e2420687ee800b02e402680050822303c606835f0699104600c800908222eb460d441186ba0d6c3a08c00832b1cb471640b797ca2fac1ae8be8800b02dc00280b9097a06521a6c74117f90c56609835b180d0c4e2ee85fa84e315d430c4195809a3084608835b180a00640048407067902e605b84c7000a06541388c1d06b202e46024275811201e412d4271897602da0dfcc15070e2d5a0cbc10d1efd065602680b70976304205cc4050f9502de3a980b90a3e005c404808b010e012405b8c21171a065c0df88050fde129420a86130bd60ca4026804b0e3a1c8c371869d199e0d94290856d032a201a0dfc3490fdd065e045807918060d645c940b98172147c0268bfd10060cc43ec4195877a1f6205cc51f002e202405c8004816f147c00b80b6817302e421687ee81730064004833d080a01346074005800a01345b740b78e9a1114404400596ee147c0028017171e11445ba400580962d940248b5d16d2022c0208f8716c205047c78b7509822dcc3da8b79072e0d6404e85f9000a0d242088415016e065405c805700a62dc45af846d1ee906560258b65011201e410e821b04262dec5b58e4116cd02e60a080750c7a197431380b8816f2dd45b485f900962d940c78197016e1b8438d84ed0bd6204205cc141037e09bc07182a305e205d205bc197032a16da002c04b16ca01245ae80410e761fdc1388275043609cc31c8e230cee001405b80b9069a13e427a8f9284eb1fe45bd427189ee087431c8677069a001418a83131c4609d41388f938bd63e462db871a9f1f03ec7c5c40f0e953e1e26184c51f072dd41ae8b728ff32dac6d086150ff1333e19484d109d2200a28fc4a90ece147c7c48b728a3f12a428f4b93879a306a5a6cf93179d147e7c4851e8f731a7c392451f8ece005c28f87b91835147e00b840308a5146e28f85b90a352d2e04387f380f206223e5c01900120d023e1c5f10c5a374a3dec5c90c0d1d9e00b87670f7310fc22087548ecf01343b38753181d1dc62f18f8e8ecf0d641ae874118061d4e00b84508ea3012c5e58041184a1d9c10e85628c27012c5e58049171a179430785e30c261d9c6678bf68e8b1d145b08b4902322d7a3a2c745169a04745c947458246045c5a547418032002419f451d8db612ca00bc08700f21d043b880170a3a17e43a287b903121ef41ac8be3080a3e843a985230ea11ef62fc8f868f7301345f2801900120d641a08be28f4f09941494745810e005c03c81890ee214742fc87bd174514763bc8087002e01e43a28189011601340258049184e1fcc2528baf1f221f0c07187a70f72147428f85c10c2a0a5a3e1c04917211ee63e1808700f206245d7816f1f22201402687b88f8701343e187cb0f730d2460947458e821ee43a247698bba17f200bc0170e8a005c3a687690e811fd626984e88fa30f6420b47bb849e0c2a3dcc74d0ed30eec3a340178ee2012c02480170bf21da4167828c8f6b01343d5cb6f06b22db23b4c771002e17e40258bc3002e1da43d587f50fa11da63b880170bf21d0402687b507821da43fa87bb0a461ee41a48be48feb038c7c147698fea148c3b44f838ee217e46b1c04917091ed63da87ef0092038c5c240178e7a005a667c2730f711cf62f082990bf9005e3b8874100921de46678b910e7a012469e8b9106b2301c0258bcf0032002400b81b506822f0420281cd16f22f7c07b8303175d))) (q (q (ReplayFast.packedGroup 6 0x1ed43ec8e8b0df21ae47d68c150fdd3eb67d582bb130e3ea44c54fab915222b47d4c3351ba13e9e45488b3174f0cd45d34fa587ea04a41c74fa184ca3bc218fc31f075a0dea7c9c1131b91197632e861a9f1f05440aa82b29f17099417182ae9f130abc0ad81129f0f123c22c4dab909236ac4c14f83887e110c42c4f7d811e0bba581c48916053a462e48e909eeb1be43548f569d5b1b247564879886e107c43c4f6d8baa0b0c3044f618b9e17b25bdca09143e2dec4ff4f4b8046004406c4f3585ca179430f4f2d8d7a1ba2789cf6908bd3c2e7498c4a9dd322d415d89929a7b34f44574ee39bd6201640287329db70a440acc1591da3030c0894eb781520f4a20ac2d508293ac645d82bb133139fe17782b09cf7040473cc2cf1efd194632886f896f72dec6254e778e3a17c2730c2c102020ac2726c25f0561390637b8e238e12164a6f9c5f9174537c61e085929bd717442ab86069b831cf46e04ddb9dbe16540e684fc9b83070c28d4d63878226aa6a7c0ab04b534f615d898c99db177c28b4ca7994e16446524ccf81c637da507c5550aba283a625c3db1e8d31064c68989131e26644cd8b8987b63d1c2e48b88982b1ecc605c42113b52fd62ee8e6e96bf13545af8f58975b0f6c7448df307dd2e9e26a8b5f09d12e661998b979d7e1c725c9c4850329190e47789eb1416280c4bc83db09b617442ae8642971f1b1c3694b8b802206d25c4cdf10bd92dee26a8eb70d992dde0a8830896e30ec42d24b6f849a08325b5c08d03110f561ea85f096bf3ac429e453f89b6157429f4b5b8aaa02225abc489096518ee726863a96a7381c5a5c5eb114317344f3489f8666374a44ecd9f0ff1204645c82bb132d20264fd88b713a228644f08ed1024a3b5a403c8bd0576266a402c71f1c59200e37286f88ff3155c78647f782a2024a3bcc71d1c0d001600287788fe717246d347ef914e0aec4c247e59d521adc37b83ef0b6214f23ecc9910fa70aec45947cb91561ee615d89888f6b22dc15d89948f6710cc20f89a08eeb05bc40b44158c3a186c2f184148ecf0a8418347578bba186a3aac22d0b111d4e2e485cf13051d467038d9d13051d3621a8437108d1d2e3ab82bb0ee9091601f833e812f025c1224173876205ca1a6c5d106991d261988f4a895f011425747478ba63b8a073c15101cd05262aa8ee8820f0524083418782ae061a3a0c2251e151cee1ec8dea8b07055c78941a38346160a075c15d01d501e60ae80788e73030c7be4705858637fa379c1630e09012628280488d67057473c41a78a86069a358c5b108bd1a561db868d845a024a33bc3bf096119762de82ae8cb708dc18446518e3e17b20ccc1990385192e132828e8c8f111c2ff46459d26365a317c6ad0e2118a62dd85fa8c4f0b6c7b946218e12165230ac1ad1dbd184e11181c88b67008400681b48b0b0034011833e8b0709fc0e344f98332071a27ac5971df217c2270c5c3052512de0b284b6899b02940384415876208b42a2858688230edc0b18615094510360c98f6c878700ec06d439d9ad235d42998d4e868f0cd477f433d857a2522020c041189633b219ccc1f1b82308a015cbaf16b62e440158b78861b0cd419988fc859713c479f859484eb22744508335113d087627080268113172404441758a123de20b9c54506f505360d08dda81d70ebc23684a281d3224444d81ad1165039e0978f2d02250356053818108f6062204dc5830122161204cc1e3040d022e2ab86090e6619f436e82790b6613f2026c4d31dbe155c76d40498b7216fc70a82230389011e1af8389005e02641cb830d0092011c34a86770c521acc19c8437078501261af8389005e0264212842b06721ac41e14015884a10ac2188af88013172c2698f610bd9001600a8005001201245c6835b0e822e1a00ac005009a00247c48014809b0014004874109f100563a08626800b001400480e9002a1d0402680f701aa022c04d40d588a2022e2fc808b01a9013600a800901ce013422840e78e820054074800901ce1d542fc80d50e9613042098c2681cf00542f4809b88f2113a045c4f5175d01360268016811318bc303408788aa127a03cc46d0225012e0eb8673073901060918117188100560028015001203e47c54015801203ac00a83470e950056075800505961ce45d5804b179603a400480e704de09cc5fb80150082308a00acbab0012306c1ac801518060cf43a640418282012c5e580af0116021c03c80411cfe2f74109809b00ea194432e84130f6602241e98f35094a163c3018750811302240438079095205d40b982f1022a045c1778e7b1731039e39c814100962f2c057808900f201040738645043a192404e80950136306c5ac8bdd0e82300c1868031029a308c5e9859f03fe096210ec04b1796084c10d821d17ba2fdc61282fd1cee09d420842cb80120b2c60d835918060cf4043800501d202bc07580090596306c1cb87f300962f2c020830305fe2f745fb8213013e09cc0a587390c910b2e075800905963e22205c6db0d190b2e262804d184103ae004800501ee2eac3a08c0306b2306c2658f8881d3001407480eb1ac603e45f540eb8e82001406680e91f4200245f1835909ea2fa2074c0e917d200241ac841481d300240458079079a03a426684c517d62fb4205874a81d301245c280091746) (ReplayFast.packedGroup 6 0x285c5c489fa83eb07d406d80191b8e017c1b386431b1e30bc5b8847b06fa0dfc048808f07620094011832719da07a408980e91bd20ad46fa85bd0bfe107429f84d509d61ba435e8faa8a7f236446788d707b6136c2ae85d11f7e14fc37c87310dca3c2c304464383ea036c00c836706fa0dfc048808f074a0ec40118e9b0c86363e6e3836706fa0dfc1d283b1064e33b47d38d8f1fd61b847ab8f59066a26727f5c6c70d263faa6c7c9f7137627ac4d38a03090a0eec2ae8d8e9f4f280450589c514261d244d84c2f874a0df20facfa7185e036c1b3847b03ea226a7d3cc2f01b600641b3837d06fe024404783a50762008c74d864388f63e4c0ea8fa68a7f136c1ed86c90dee1c5474486430a7d3fbe39b8c409c3b3fbc4c74c418aba17443034c2f803230bc70e8c409f4b0cd475f4e1d9fe60d9c7d28a0913e627fc5bd84d507b6312c24281d50d961b3c7738737130237fc2ea82c11c3a1b927fcc3db09aa172462584850d961b3436786e50dda1cdc12f8e8b1dd6382a7fac4d51c0e1c7437186f709d607c47454fa58b920d9c7fa84d51f4a2e2449f88ed1fef06b46d34fa593d226dc21a8fa49feb27ac5c489f69fe7282c4fa8a1f14020f6c21a89c51f9b0cd47e686bb07dd3106617801906ce3f047f68c411fde2e247f8c2b912913fbe15c893e9fdb26347f4c2b912793f064a582b913353c2e1608e1d84be0aba617ce1d00320d9c7858a09138627cc4ff83db0e9a30ba785cf0b13ee26e44f483db185e3ede21e883c9e17172421a8e7f09aa3c2c7d289b69cff10d42e48f0b13d5387600c8367141627d450f8a0107b610d44e28c2f866a0fbc35d86d10d561bb41a3838f1d1606a403081d50415036e61780db1f6d34f601281e896e32dc41be4c2f81b6045400c837d074a0ec474d87b48dfb16f473f464383aa30ba08fc0cf1091036e00c8643022a371c02f836706fa0dfc048808f074a0ec40118011064e044c06d811f1d3639e46f482c11c39047e08a837d00fe0dfc008806d0632008c047809106ce047c3ec46438032190c37e4c2f8202097c15a4643822a371c1be837f0122023c1d283b110f2009401183271d3607a40898ee7056a0acc0e1825f0b7a0c042908fc1099e190c20e84d51f7a0cd415e8dc112951bf600c8fe9022a0d9c1be837f012201fc047802300220c6403680db023f047c0ea8f92823f045474586fd1a7a0aec3678e89130e047c0908335185d3e4e0898f929fd73efc4f68c4b13f13fa608a87d89f273e4c1594fe792720af44554fe5857226427d8cfb112913f8e0ea8e8a9fc30b5432e4fdf84ca3b9c16785e1053205341474fdd8572261a7edc4890c0d3f6615e88b49faf0af44594fd58d161c6a7e9c4d30b96369a71ece3d0b5111be23785c49fa30ae44ca4fcb857224d25d3c2b9128120262ee8616803300645d38fcb08ee20247e7c89b057222927e5c0191f962e9a7e6c6d11ead3f2e404870e9f9326f47e3c5cb0bd93ec64a089371f62250a5d3c477174e22ac5d380191f7130561dc85510b492e9e23b8019174e226c1b388b703eb22a4459833509aa3e9c27481f518292e9e00c8ba71f6d3dbe1928f6e9f87108c21a8b0896e3024403f8b709f7f136c2ae8536974f2e9c18f801906ce3f0c23382b3056a0b042e082651c3b3efc26a82bd067a252c49885d51c3a15442ae8ced12853f1605582549f8700642398fc19f7e13547de8335057a252c49f84351b81387670e86089f7f0af44a04fbd857a24da387c2bb0e1d2e9e5d38fbd08ee22aa7dec019174e3ee615e8938974f00640ea8367174e11dc45b84771152226c45983351d161be437e86a90d5a0d1c0fd838e974f00640ea8367174e3ede15e8944974f0af44a08ba7126d3c8e15c894496e3095443c470f857a24ca31dc03700d9006602f84770c762dc423382b3056a09ac1328f230e1e2fd41bd8019002239440da82068e1f3ef438782ee9e4701ec047837b002201b47914b7196e211dc31d870f0f952dc623b8fb708e63ee47af8b7111753ee67db88091ebe0aec4c9c999131e26444c38993086a0cd45cb8e0c9f6f3edc23b863b0e1e1ed27dbc4771f7222ec7db842311593ee631d870f057626647dc842313153ef603e809104920dec104801100d91c3e1278879040e08241bd80370e1d3ede45988bd1f6e22a27ddc0a500d93ee64cd8991130e3ede26a8fa5866a37062748da51c0d30567a4838e96e322cc4548fb111691de675f877896bf22a415d898690f30e945b8474987761d2231dcc150c76202616a861b08ce1f962de8dca8c77305431d87e506ce07544e88e8b0df21aa426a89b31ea6267a3f2c4770fca26fc19a847313f621e44fd89bf143222dc127836716be1b54404830902ca12cc24489e090130b044044b5f8d221adc7d247e5849e07541b38e8b0df21bf435486ad0fca0cd41a3838f0352018410647e583aa0d9c5af899c8c770d9c60a824f03be076c18f89bb139a282c3f28a0908e627dc7db8a030a46177c6e0873d0b520ec42a081c30c753ede50281d50aba14fc2e886ed0e6a181c24489dc8fcb282c50281d506ce17244d38439065e1f927dac7cb0f6a1f6474586f91f4e1aa415d8f57066a261a7d9c9bf141a3ec619a80089f5f0b947d6c5e50c3533b62918cec9c0712247014c1583aa11dc1b387cb08e6)) (q (ReplayFast.packedGroup 6 0x3db2836c14d20d70a0c157502986d23d12765c2b51d960ac27f7c6cf1fdd37a62aa85d50c0d19c616a8de88c830cbc6e9462384c2190406841499f8205247ee41d78322188c33881d68337066c0f4445f88b240a422f50699b3a25c2833c3db06d210cc19783bb20cd411e1b490471b45419e1f7838b0d561aea708c439065e384471b50658206193c312506387b6368a830c3bf20bf15542c9505d87b63c6a7dbc4351f6d3a5e74b85ec84d709ac157408b8baa022a82cd05914f5416e49c82b91311416621f8a64a0af389c6ff8a449f6302047d85055893a35ba009c05b002640aa57cd019055d005657c874d204621cc00a8af295f32be47db905495f32bac57c842d1541415655784211619414e1df83c11339414650c848513dd2e3e1b48b8ea09f27cc21489d8a01b177416a8fff1bf20edc24f8081201941361be904b875e0ec4404503d93c2210c4be903d20930f746ef4fdd9fba24da823c459205304048145045a06227fc4f2842b108d410e2e785cd12e5410649a82b913092e3e2588b8f08b940fe49d82b9131540f64f7848313c140ee81c88330856268281cc441084e20e281bd03513ea120c4f35035891212144ec503391c20ae446d5031a046407a817c9470572265a816c22101460962815c2b10566017480c502989021f92813c05b00ba0aca812c3b70315408e2218429087e2152810c10b1f9140766e3810b2039407e80f8431088a2aa280fc857085a21d280ecdc71fa20424077501b80fe127a80cc26b04da009a6f4c2b3056201742de8de8a02f024403f82588fcb1f947ff501581c6404e1b48cdea0230b54183500f85aa1d9a0f4c22103d140360ae8fb0a01717747ff4de985aa37a41599009845a1862803c5cd0b9e28fa7e8c26505ca17947e88296a00b127c801c3b70c314006048849e834f0abc0d385c49fff0b5430d4ffd8aaa1ef20a4c36902913ab62418ead1b2d3bb626d855d1dda3c327fdc17b06113d9e16782651ecd3f860808da29df73bec7164fcf8aae164a7d8c08d02c637a27d5c3dd1f0d3e9e2f08265055e0ac40a6810902163d9a701c1011b8f099417282b0989f099417282ae94bb107c70148d98912383a46bc6cb0d86377a328c6c30d95105620a8fe0836f17242e78a5c8033006423c853f1f620df41d883a5036e3a6c3288018836f14fc7d8837f140a00941be8011036e01fc037894513f627bc4df80191bea236450c848508fa22dc4798063035a313a328c47d0f6914fe00c84791f6219441be837f06320e941d883271b8e33b45fa83671f9e3e9c7d5853f090a190c4de89a90662235a581c48516053eae4d289f91f56276a7e7ca0b13ee280c7e789dc9fe70b0c7134fcf8912190a328c01908f219447d883671f9e3ebc4f989ff1302279424183dd1b2e1b2c3618feb9bbe211a7e7cfb106fe0c9c192802506fa0ec404886511b8e0d9c4f989ff143e12143218a111f4207d450489810b7a27946cb86cd0d9e1bb439b8e8b1dd637fa37ecff113311a862478485161919467d8801906fa0ec43288f5f1cde18742de82d508f20dfc011837d0d4211f437e49939b2e24ea37ec08f06ce044c15a81d51d163ba437c871f1f8d1a861b3883f13ee27ac4c889dd02de1a82328cfb10032194423e837d01220dfc01283b1074a3a6c0f48ee7064e008c0478dc700be0d9c0898de91f9e0b0437e89931fb33f644a146fd92960af445e46519f62006423e837f064e0c94011802506fa0ec404780911b8e0d9c08988070ca23ba47d086fd03e93f460a682ae9f9f3f242de852103ea053411782b29f930ad4158822b03d13efe1dd84b09f73123c5844fb58b663e4a7d9c5c1055d3ec623a8018867b0cf445d4fab8ba613542ae8fbf06921be436e84fa9e6306b447c4f0b9b4a17aa730c1ad11d9356624286cb0e663aac06dce611c15006606d801913a1264e2ae8fbf1c363c3200cc01906fa264c5fa837f064e0ec46e38ced01b60d9c4e489d7139e271c247864296e309942f085c493272dc44c980db00320d9c1be83a507623a6c4e489d513ae17247dc88ab08f635644e546518b9219447df42b784ca0ada780cf011ead1916214864496e3036c5b8847b0f952dc606d89d5003227241b389cb16e23d7c4e785cb1ab3271c4cf842d0c892dc606d89cb003227244eb848506ce190c4e7801901b627244eb848506fa0dfc048808f064a3e844eb898912e20bbc161829d1ab1190e7df8e1b1881036e06d801916e2190a6facfd11289190e06d8f5f0c8628147d98a168c87036c4c986429b1f0ccc7ac8d3d9e621ba2617c3d9160d2e2623d870e8c87036c00c837d06fe39bc2de86430046023c1b3847b02260ad40ea8fb496e32fd41be499380320b5430e83b106f91c3e3878fce91b30b5430e865d076215cc69e83808c87036c7af801906fa0ec47378bf50c3a16f42e382d50c851d26099820a8c870dfc00880251326190c15c8fb08c870d9c23f81b50c8613543a486f91d16233e0ea820b02660ad23a4c71f0d5213a419a8fc91385190e4fb8a0913d6277421a86448a7f26dc4f489ed0e92268a0fac1c30a41036e29f81f501b6190a29fc01903ea14fc6e3836706fa0dfc1d8832719da233a46bc3bb1afd233e50289fb137e28343a489aa8a7f036c0fa853f0c8711ec45b453f803207d41b38a1913de) (ReplayFast.packedGroup 6 0x2dea36fc48505620b046ff87310d6e1d3436f89ae8d4b006435289489c57121482e8e2b1bfd001e00389f71cc2001c74986710202043477f901d086a3c8c524909f14813c8e2e789eb1d2a277277fc00713993a4e0038941000e3f92730c0071b4b0064504478985722632352c2b9202919461b489c28c4715b47af85a30e5616820dec6d103790fbe7498f02873f07b454941f183e22a4a1b6cf75152508466d285f081cb12042a8861e809708440254007800e276c072901d000e0984211900713f624fc196ce612019098600c89fe81cb272c003cf231fa2039421a901d0ce2043408082d52086001c4f089d909aa0f6c75486c90dee1c5422d825f09020abc30e80b383aa154429c4007886a3a544f7897509aa0f6421a82d50f121e2c6ce871d0d6e1bdc38a8edd07de097c13080b3066a0cb419b82af000e075435285390a7a0e7c1b640e59fa23c8c80e8671021a040400c811513ca27cc3d0879f142e26043a683d9090638ec26a85db1dfe419c32886cb065a0cdc07286b90dca188c76e4fd19e4619c408681011f9a27244e383dd090617342148e3b0ca21b2c06f871f1fa241a27e6c01913a93c8e7918e1c9f233e446ce4f23a0b63f347f890a5086a3c8c6e381010be21c74364903f1c763fb2791cf232086429415c893d127642a632283691fb9429621a810d1b8e0ae4498893b1b3a0f6438e86b707de0cd47ee4ff19f9a00647f85035926626544c588e10b9a40860d6900c9f9b416c80a8435132a262c4c383d91f99405600c8998a01b17ac6d2cda51e553cce6ef86bf0e353bfe2ed80e31dfd337e2ed8cde9dff120c3284df1866200226f4c5df0a4617f2699d0a91dfd337e0718650953315cc6f18ffb01252a5e19a833315310d1e79683468e070cd438146518ca2116a381c333152d052638186e08033052400c89f698833ccc3834019829227ec23b81491882403424e8a0113d234cc00c8fdf13720da48648cde9a673f7c4f4893f13b627f46f8848f0aaa07c46998de89be3276c4fe90c5091e37c2809c5d307ba123c77b860a95b700848104ac39586123c56d4f518eae42e424f4de992ee28046f489fc9c370a6c3b44d339c362a4a620c1491c39200e2198f5083f707ec4d146a78d3e1ba20a4c1490d4e200c5058477160627ac7ef89dd140a25e441f83dd1bbe1b043648f4706d226ea401c1491fbe1a9c23b849d100642946208fdf219212144f0894512fa210c07181b311e606b46624c419fbe42947ef90c9090a34cc8638019188206b449d8937126240544154c4191ca31048094d339fbe43242429035003206cc69990cb06d226d2865ccc51a660da44b780e31069432677780f1004209b47e450a59432279c4e283dd06d2422c85250c7a18e15544a381ad11e9431e86284850c0e1cc439986f70d862a4c0f8893b126241244155035890a3f7c86281b3198a37c44f1897f01c621126f8c5550c0e19bc7954c41904a237c07188e8947b3cc44a548038d4e11dc24e89f5206a27bc40189f1127a28f44f68c410e621b8c582c61511d528f649e8523036623ac0d68d38900727d481a855510061cd43158df11345200e6f48a3c8c87200c549425d84ba14e20a4cba70d4e0524321899292870ccc5604643960a3f748638485057237d481f902f06d2190c6cb89430d9e1b246f787370daa1074726ce2705ea12ca582c99b130e37d481f84d506d2174c1ee8d970d961b3436786e50dda1cdc12f853d1dd6389a525c1011c9905263538477149605245824fa78b5a116a0a4c2b902922512582c6a708ee3fa4525c98d0292265251eca4b160a28f42aa8fa705821832525c5d31c4e181c16085551f4e292a863c2b912953e767ce84b2a18b174c2ea89729527135429c496795260ae44b350c3835a2092860c4330dbf0ccc71b464d8c9a1b7a85fcf3f0b2d3d461e08f50a17b136c2ec8553217706ec27e50b99bf20edc3ab46518ca2106285bc3af093d42d67b48536a16700941f450b187e63cb47ab46a78d4e19c4086900c83f70ccc219893d136e0eec25886d50dc61a441a381fb0721419e83b8f028d4f2e9c6fa90670d4e264e23b8fec8d4f41fc8588fdd07760cc41b4838b0d4e1b1c15c8992a1633f2c83f50af86d20e2a83fc47d13112e9e5d38990a0cf11dc7f6907f1fba37d48338fcaa15b0ccc4ce507fa0fe26527f1c369066a38dc5d686bb02021bb47f182b4a15717742d748d787ba120c46b8e3aa1531b1c3704d7b866a38dc542cf2d09e1258e4b182b91509337e500897713b620f4071848f19bd31b61978d7d1af60e1463650a7877a0e2a761cec30d9942964f38849130640dc6ef507f930a419c4c34c0ba0fe2a7c21588529553302c554842510ad428e6ef882aa1430efc4da509f8b9a3a5284ec08f0799426e21d89a4a13315442408808a12f1b2c366871f0dda17b42d58538a12b02441169090a12704241db849ea123127c30e508f818e03c2388c711096142362f18618a11719446cb4eed8b2a1c247768706a1130ebc1be5087847a165227ac3bf047a13d2842c5551df5420e1b38e88a1031c7c6ac4eed8dee367c776507f884e11044354eaf88663abc6e9507d8896180283dc32f077610cc83ccdfd1c6d41de36586b91c6d1c4636d8710a0eb112c1895073877e0eec551507187ba120c6ef506f8aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x16c02e82b48633017c18c4ff182c60ac27f7c3a90949095603b808304a93fae6dd851a9fa302447e84fe58442089c2a54fe380f642727e8c07f04a9382e03e80911c1506c601081b086330c640134fc39f862dd27e6c5610d021a227e4c24f04193f0e5c68fb181ee2eaa7c8c2a10f753e0e29981d89eeb0c941bc4f6785260a3c0af80ee9e6708bc0e24c2f9ef2169257ac147185e2bd273dce7b0b513bde2f38ef70b8937d66fa8bb29e630a4c791c0c70b893bde1338ef69dff01f403f858c9beb37d45ea4ef784d2009a74ac3a907993a4e11881c49d233a44429844315413a4621e843510ad39ee1e683ab0b4539860b78e23877612e2583c489160d382e1e685a49beb07345e14a8187760d92534c5e10535299e5338a69150210cc5454a67a0b210e421a8a6698171ecc6054ddd890621f206cc03d01b103062f08dd4817f02fc06085c489af172426b4dd584d20a3a6e0c2a5051d36ae0dd8dd49b4b17e46af4b39925206ec59c4da393820eec4d64d33858638aa402c9991436090447b472f900a1ef2168c2d10e5d337e08482b2955701a4126820890e710ec42147158e2a3b3a179c2f31b412176439885d087610945554cd985863682664c445133d2d6e21c844510d52bce210843b107121ce5798873085e2a9242ec85d084221ea582c00501252bb64c28adb89aa3d4a46bcc17184a14cc5e9482d9a66368a3c4c07d00f60bba18bc31706a51d8e26a85368e03123c3804761844a0bba3a8c2e51c311c567758a928e030f746ee4261866a098236fc29b0bf91b1619a90ac8a7b1b8c71145358aaa3812298c1091f6113662e983ef0c0d135e2e985d514890cde1ee8cde84c7174c24783dd1dee181a130c333153509761988f3a842333242fc8cd883f70b9c2b98618836f125430e418d82fa403a0a3c3db07ba2bca05ac2e720120aba00cc47b000f00644fb8019140a051c00385bd04be02d400c84770d8a3e0c4f58a0b13ba172458185ef07ba1c7438d86c90dee1c546cf8d970a6a14c412e4007800e051c23a80b500323e0c4f589dd0b9a084424183dd03f6282a003c01908ee02d4003818d14162c0c4f585c9139a27741ec81fa831b3f0c2148aec828f00645d340b59b4a00660a389fb016a00640a3901e816b02d400c8147127e098450040b5816a051c0c685bd0d8a38720c6c147021a19c470e4019803227fc0a3c47d031a1b7c0a3843513a1051e05a82650dbe063400381b704be04543cc87951432274423b89ef20a20f6c3a8871d0e361adc36487151d7e367c1f8905d09ae136419b8e0b0162051c832418d816a11dc29e84d504ca097c821818d127a24ec498902307ba3e420c6c0b50e0211dc2de86c5206e099429e904300321d848118263031a260a3b0d043209e4084475470188ee14f405a82650e0224f449d842911ad1c0623b853d016a0994380878888bb14dc7b4845c8a7b006405a825f04ca135423b853c8d8b0b543388fff2126186229ec98113ca176c4f9848307ba1c543608fea843b137c10e432d821a0ac2130c5c90659036e24780da816b02d400c9044816b02d413089fa88b7120430e426184c202d449f89db0b9a0cb2130c0b504c10fbe3628418878b20147fe436b888610a441641fb81b617ba05ac53d204602d209fc3db01b71c7438d86c91b3e036c22d40b58a7a07ec05a813f13c217342f789e108aa1c7438d86c90d7e38ec73d903c827f04fc05a81fb0a7a24ec2e68211129617ac1b5893684231734108436b86d24202131c3ef0bdd08461318dca831b279c4248dab07ba3cca09fc47d016a07ec29e82110b921214810818d027e237a0c6ce79031a239a09fc48516b6172416288e70ec61d847fc8fe306d604fc2f742c589aa3fda09fc71d0e361c9437186c91b3e1b6c7ac905d1c1612cc258813f058a02741e243ef8e361c946cf86db1c1612cc16081650ecd098e0808e94816b14f405a8443105614f405a8443057220c205ac0b51be9063608083ee816b07ec29e8b05016a371c6e0810116f624ea05ac26f09aa115481b8fc10b9240fc56d83dd022a404c71381010e621ccc7e487150d86063405d841904c6194c05a4dc1857240d2582c1fb0a7a1c0446b4adb85820ac44c9c10116f5235e49d893109060f746ce871b0d7e428a380d043057242a44c546a5837a13aa0fdc9930a7a00640fd8475209e1a9481b89f513de135449e89b71fea381c6e0872507061c02352c9ef127a0b5480e82af12ea07546ce871d0dc61bdc54985510c32178c58289ec83f7001c23b903713de07ec4e446519c4e3a44399453d9cc2006456d86a50a7a40747738e79029a04040848f670bce287c2428a1713ca28447f78e3a8a7b398400c88d70ca204044f290131c760b0436682af0dda075429e4651890a0ac415a82c103aa415c39886f70a7b285c26a86510a79235e3528e6100323a4c080898113ca235c4234e939b96287a730c6df003211d44f94b7b8852427a3a6c3691ab1084636f80070e9a28644a584351e6208423a6c00713ad1b7e6d280190dbe27fa372c061071d1b7e7e680070dbe099412f8019143e006450b898109aa175423b89f307b6121437286cb0ca2116236fc6a51f9a00640038477142e006436f8ee703aa1d344f946df8032287c00c898113e61b7c0808e2b05820abc0ea874d8ca2) (ReplayFast.packedGroup 6 0x45162428b0aa16f057485b514397d62e1407c8b68a28316ec2e18290a27f3a4c2a550dd849e0c1285accad181d40562f08feb8e720a427dbc4d321b93e8e7d18ba281b70f7406d4f8384523faa6a6c4231f51345689282070aa23d0a0fcc1e30a9d07ce06b8f9e83df07bc6a681f31a3907be0fc81ef1a293c8e0ad90149dfb026c2c583b10a9d0d2e110834a9d2338540e24d5b9d9239c419185488c9f0ea4260849e820f193c0834513818a0ac2288c5110a25345e30b85b90a910f4e10c8f82872b16741e9434b83fa0962187c395061e0d2a283c0c51e4514062838500996f024c7528e6f07521692656cc0306b2306a61ece911f6e111421f886c95ef10f42218af6985b30f46164c879b3a295a44dc82b1136033c49c4c3387ba321a618cefd195923ee47d8cb7070e30ca47dc389070630c244bc2f71a2d224e24a8e6e904f0ad40ad82ae894f005c25384bd1ab5047e08f88bc902b209c40a482983520262413c82702de05a4449482791f6059c44b48159052209c0b588149ab70ea47f184a4894f16846ad85fb0b7a15a400b90b508e63fc425350b59ab617ec2de85a10ad2005c7f884a49ab712ec00b849d08ea112a06ec0dd1c6d005e1898f1d0ace356c40485a10902130400b47eb80be01742a745178b7e16ec28b47e7877e12e21f8c05d0fd632143f3411987b2108c1f8404180820462815c05919cf01741054c8786d242d422c4c7f80b201741044c438e521532615cc2b18fd04766218ce7023a321a785c4c70b51371602e805b1b8904462e68f0b1ead009e01381df15f1009e0138111205544f60f180992277082c89cc0a300d9012678a80490a9544de19a8f56a26b09844ea50a1a142278a899c8ed13ee06b449f462f8c5e0e42898c10d1cf144be74d8006a25b20dc21c8832a2571544750512986622182893c1e31dcd3c4e2f382969b5311741b48da90b623c4a22ec36908b9449626e854aa2473d547848626a177176485d4d5b8ace168488885a299a334fc66882731ab53a5e26d85531d2d44860ab81510fc940f616a90b90eae40f46fc50db855a1acc0d3503da07a40427a2c55321b63d12798c2371d750a3e147829302be3cc4077511f85aa0c126d2cda51af9447675f8ea88c6b003c31a511b845e0a0c7b851198aea189a88bc3bd0b2d3c261db8f08a22b15d440450bfa17e13c23bcc32f0ef1444e1db83af1d093fc60ae8ff0969b2d345e0511190121cac6fc510f890a1ef21f7c3d90ba6389c244841f07dd4436239847b022505261ed84d5066a13a41b481489fef3d6421c8f0a9bdb37441ec8dec9f4f0f747934ce98aaa14e2237c46f056903260f182b3055e170406480790a9d321626e8ff6987b32146748c3c9c4b15947424c8980ba08b47124c85824630f2640c09b0b0e0edc30d43a7874e0d5261ac4851b3e1b1c7d386068e33111c2fd45898b121c642c54119986a321408c8c8c988f320408c8c88987b311c08b8c3c99d30474674510b835a282277ccef90b2d44264bc81ad1261441e5c180fb17b944165de80fb16fd0a260e481c505123852881c02101a5440600f833e817f02fc06950ff817a03ba87ec455022543ee2f4852ca1f302ac1e74e539ca63b9c15050f782c203ca469c05500a630ea461c8d3104205bc46150f5907a20e424488488453068411481c2a1af435c0e480c7011a03d2879c5df0392023407948bf8aae1fe4425c2410e192076425816f02d62072425c84b02d222fa878c2270d5e36ba877c3a3073612c2876c5590916181a875c0bd01e143a611881c8a1cf057c07950e5890612ca316c62d0269145e2b685168ca310a432850e3819e0fd278ccf190c1543861d78378a1bf0ef419890dd8b263cfc27450939b42424c77d50db8706164a849c2c121253a0e0a783991d0521e643c85690a9143663738734a13f0acc18481511c4919be3fc866f1dbd19d604f83990ce93aee26a86d10dda427c2754e419c8214da6b2c4231d751a8e27b8d648ccb054402d80a90cc919ce33986a28c4b0c3c0198624a1af38540e3475f80ba0164102875e899b0e94266806d002200dc04c837aa1ab159c2d150d38ace152a868c6b70d31433e26e8ea087bf02bc1ef8418a19b0d9c2a450cb8bca0a82714c4351c5104fe242813ea19306a476f50c78b2a3be677c85eca18b03dc5d750a9978613dc5f250a584ca3a7a851c6e30dee3b7c84fca9303520754103509d849e168a75dce071d761c72849c2370609376e26987310e661cd437186dd0c56376a324cea103c63eca026c5d10099061e05081868087010c3245081849a091c049507785aa0c24126867089bf137c1a750698bba185c119875681b3373c06c50678c821aec3158592a0cb1b8c27845818bc6160430c50598c46386282bc5510b2538960548e24a0a3186411680b50566413e06481129d4b15c47525045a06a186430d8307207b0c14784c2271e1140d616f82dd012540860bf8308a03b05ac2594dff890a37fa6e4cee7059e07f41844b6f80d22dba5b5c08d011e1622009c05b00ba02040418dc90025144e28985c496470e941e64b0780fa2daa350c6a1160e2c8a80ac1550275403e03e8091079a169a806c027021640aa804c9cb1c6e27a2625d07718953e7e5d18f9f16d1401e0ae813a9ff3239c471832f11c93fde2b2854a9feb)) (q (ReplayFast.packedGroup 6 0xf7406f89fb09060b0436b86d30d86367c7138a1905b625f46ef88428233037c4fd8441108503468bd8dd0813b38ec08d90e480630f642e684350bde38a438e871b0e4a1adc35f86db0232374420c83df096200c40a080f701a2027431f817082db037c4fd81058856210a070c0df13c2127450c88431356038450a810501be27ec2158a19137e3efc36d84b7083504163bc847513a103864d589e101be27ec0708e17142d03864d580df13f60f0442180e1020a12941d48be90bf2307a082c9ab01be27ec1e0858f00f6055c0b081631b6604f408286c112f904f668585f91a01041606f89fb02de3b344ca40e19356037c4fd83c10b1e210c215849d08aa28643ca879910e6129403d813d02ae05840ae8b6b1b6634246708cf51b1605b40b480e1020a15642ad863690e726ac06f89fb0782210c21583a918351de606f89fb108626540b78a5d019e11dc45b44b78dd21c945a98a170a46281450684d322f9106e4a2909d18c615441dc8f9681cf3a6c75183b9096d037e4d5847b0ef225f43da841b142e210c23d80e705323824261844701be07ca3bcc9e101be11ec45b841b142e039c24088430e76038c4e884471bed1b060718ccb0bf2338a33dc5571bb637aa06fc0e702c203bc06280c708f227444f080df0b5626ac502833322f6227a06fc0e702c203cc50289e10836285c073847913a20f6406f84810bc2210c2e2842509a2106433d86c0883735944df89e10b9a108c2f7871d0d6e353450240e7940a106c0738a190ef210744398a171c0e1c8c34e89bf083a26ac198836490e71de44d589e1088e274420e841b10e6460434c487386ca0ccc5024779908611ec45b847913a2035c0678b75087626aa396c0e3084a31f2380c03d01a60cfa33dc9bf0dc631722dac0cf1c25147e30084c194d217ea249c62b1dc2165a14ac439052909de26990ba81cf039c2498a1504ee285c2238809135627442a889e10836419c4df427784ee106e2498a1513560ef44df427784ee3ebc4be427789262854073841d04ee154428f8d9c84f7147c2f5427781ce107430e8f5d141a383438d867b0d7e210c4f082c10b9e09bc2f480e321ce09dc13d85b5083613dc16a829f19a5039e23d80e7099e1ed416a861d22ae39f418440e7908611e44e8847313de0f6c23d88b7019e039c826837d142e45ac21e8a0d0b96384a073c47b09821c04036800d01ce1f943da470188f622dc2658473137e3ebc4be82bb132a3ffc3f281790bba3b444f08cdd142d130623d817f0f69124e3cb8493135626fc380872d0982285c5fa875720d220241898599099e11e4239815513a20cec8268e8710e631b2396c9bf13561de465e89d1088e285c38089e109263d7c50689ab0692173420e872c997b107424987011ebe28344df89ab065e2784320834906c71aec34e83628e031c044214b5b8b3e0c2a380ca1916b611ec45b84c1142e26fc4d5849308f211cc4e880d713de033c197843b1c6e1ad435f8cbd098e13244f085d31c221c047ef897c9c23318c2fc87ba997b32f424789e0898326ac708847913a210e42604e11892626fc4d58f5f141a172c23c847313a238444f7517f866a3ea48bdcf2d09d13b8612088f2898313046b2c47913a12d6e23d87b48ef30cc450244c1935628643bc89be892726fc23c89d113560cbc2608a1716b627bc2498a191aca27825adc47913a226fc4d5832f1dc238dc35e872509822d6c50b47798ef22812770c9ab0982285c2228842898312043cb879b13c245ec260844713a226ac8c185230e8e168450c85511dc21ad48bf4ee18ba63b828c1c9e122f6111c4e883d9135610742408a0d082e1b048c0c6b722ff19044df517d9ea626fa8bdc9ab140a27844df8def141a0d2426983311ea61ba434f884322df10bc1b14c4188721de25adc13513c125164a282bd000e22da575c9ad135226144b6916f11c50e561d583948a7b155429e8f569553153c2a4822d0b152a7e620859290ab21542168b5a90ab2154218843d153d2156429842310a921b66058aa9154221b42178aeaa2f3072411782aea2ef0b542ba8df8868300f42028340a02b0a6413282cf202a39e2149c291052608bc748489d913a1b828bac4470c0145ce2698c5ca2e306a47e9516f858622fa8b4c2d50c3f45a47ff44b58aa2164425a861e990713442d58c830a953d0e0d98e4303693766731854e9547343c68f8273197d2a5e54b8aa306622af2306c60d1bb23d0a8b6c50b21d145ae2f184950afe185a8b4c307060a3c2430c516798020e145ff43419e960d028b2c321069d458e4d39161933a457e19a899ea2bb22d44e780cf1081456e2aa8a92a2b3159c31351578bc6186a1e8c08f00f6167c1e851558202120422b8471107542c619a90b09f7700d47dd50a186420d4a82cc33106ca1a9c2744f9d890a3e725d0d0a113b52cfe3508b3e8e8f148c82c451d973a2e840e68b9e89b3174c7ed84d90e8e1cdc07b851ca2a7058c70c515183c6082a8a7c3bf0b250c9e193837ea29b27ac475893d0c2a27b28a5c2d5217145262b38618818739e477382cf01863c5414b4f138aca433a631c24f0b511c9e2b5872698bb0cd42744969829a3c4a069c0230022034a4b2c9d3019e22e24adc9c9019e22ba0f7c96912ca0efc4ad41ed83de318c62881ed18b9451e0c180a70609) (ReplayFast.packedGroup 6 0x24c5ae84e309ba098c408872711e615325aec1f907623a8233fc70f03c6099415782c1100e2d747508b6b0aa219fa5aec70f03c63e2c3ad874b09ca1374131881116ba15342b48e51165a2e5e01b81b496bb1c3c0f18265055e0b8475a8f8b08ce3ed213cc8b51d62098c408870f03c61d6c3a5854d1d4222cc2e085b909c60abc41382791146313c170917111e7078c04c8e5106ea44f40068b5c84f309bc7e981a90132394412483af1cde0bba131c8b50e1e078c3ad874b0b1e098c2e08eb5055e209c45982791d6223cc2a885570a9a201c1738fd3035202648a880a301260dd489e800d022523ce758870f0b96431c414cfd308c708dc4144279914a1c3c0f1858f116a098c2e082af0582138c2688891048209e42ca870b0e0e1b746cf90bb1e1a228c627880684f31c3c0f185510aae1534403904b1012118c1bc4263914a1c3c0fc8ea10762154445a81e310221d6c3a588b304f21654384870b0dc61c7c76f81a9013245447f28daf0146024c17488271f8e0acc758810f04c509e638781f90e9608dc5968099006e06a47e98eb1172e09e41bb90188de7229438790cf0aea201c2a886f304ca228c7b687350c56229447985948de71c3c8678575100e154426e81e3055e2e5c160867f9b423ac213cc70f172e097c15d8b6b11463a842a881f903c6098c15982c10de62ff488a90d3116a20442ec88910376090413c85950c5619fa606cea112fa07e25fec2bb115e228c1b388071eda1cc43648bfd1162365c4564bfd857622bc1b384790f960f6c7c388ac84c70aec457826d02020aa403c8757100e098c4564b9796d63a840fc81e31d6a0abc413823305de119c2ee80cb0b892dae0fc81e316e217841328f8b08de032c75a4b5d9f26023c1bc4b538662429a10bc3c90b4907660c9821703b12cb60f182088d2b017434a4acd9402123c4ed4a699f722cd2530c3830a6d297616a82ae9433391414b4a17835a252a351cd750d4634fa4b2c9651089285630c8f090c3528362de85c10a3128162108dd321a20d824fdc4d31ea527be175858093c34594290460b8ba2121430549d193a2426c4e549d1888210dc4cf49bf877e165a4d5c4351bf52656005910092fb0ec41bc495b81f62d724a2c0590409047e08f89d691e7090444848d391ce274c45f89ce916f09242d244e1a28208bc270487392b620ea42ec8471176033c4ea485584b60812421cd9f1e191e6e4fb88b302d62642145c5c10b7a146414586188f2f135c2ed8a608f2b1a84596477987820ef4566455b829e156a061c26901851dc62e98fda8daf178487944cd814a1332311c6231c311a36046868c861f0e0c187439581560e52369c1ff20591b0612782068027007c00946a780a2234a34dc2e720a1188e3b886228d1b0b7484a463f81f23ec2009c00b002518de42a885c8a7f14bc29f45638a92153c1da868c89570284255446d88da42da2adc21f1c8d13862dd84e08ab3053c3028562896f12dc656835d06b6300225bd0b517fa0d7c60644938b72170485043d5845e0722068c4d30846034208cc335086a4472070c44307aa383a06fc119142e037c4fd89ab087e03842f887250db6388c4df416d9e860832070c0e1132a037c0b689fa88232e5c2f843659086046450b80df13f603844ca816f088617c439286db096d046606f89fb023228344d589bf140a134c19889e11ea605c63538d92823303843da80df13f61e5c3cd8119142a11dc4df874708fa27bc50c89d1090a41ec4d5411981c21ed408c817084f71b5c34d83648233037c4fd827b137e0efc08c89ab065e10444f7907b1c6e120435d88090c56415a208c0e108ee1ed213dc0df13f6286413d89d113560f044df832f1d5e278213dc0df13f6358c50c84110232037c4fd80e1132a09ec258441181be27ec242841084f7124c36c416d82de210a08dc4891f3104162ed834909a606ec27f40e181be27ec4f081051356046c50a827b1432038450b80df13f6278424485d31c2d03864f0827b1432174c06f89fb0912038408d8a15137e0efc0b6897d05320f2c6b5416d84f628644f0811b142a037c4fd8489137e0efc25886d70d861b5437188431bbe16c40b6427b937e1564240827b2016285a2acc0df13f6046c50a83bf023212c436c862b04f6285c2ee914f0aa23a3a235c5c30b763ffc2358dca84f709ec4f085cd01be27ec214811b142a26fc1df85eb0e4a1b6c258848105aa187213dc9e10b9a037c4fd8429023628542a889ab078209ea08cc119135512de6b184b888370eec82c44198ada189a0b6ca051ea626aa09ace2f0269046e06f89fb128a093c4f0816d02363a8c86e816508323fec0bb8843083612cc36b871f0d8604d450b829908ee25f482489ee8837037c4fd87970f3612042448a191d4a187220cc0df128a046c86e89e113f622dc20c8481091228643ab8f550541106606f894502364374751816513c205b44fd84b30dae1c7c3618135142e0a644be88430e76377c4e883dd082311d44f7411b93c205b406f89fb0582046c45b82d51432122471387370db6383c421411b823611dc4f743df893239ba08dc9e102da037c4a282f113f61154241811b096243941dc816518c63a6c3dd841107be285c2918e11053223cc8b68a0d1a9206ec4be43df822a037c4fd803102e311f44e8411b93c2))) (q (q (ReplayFast.packedGroup 6 0x69c05a8c65173a11d4685c5dd229611e416a91491ffe3b440c5815d1d4619c2669c26502ba0ac264fc26508fa0abc15884751e2a056414b4c9d8ace452472f85bd0b72342c1584c65935e069c6328c6988fa389a632c1a708ea268c0d380b5173a0b54751816508f2269409a89a0986702841844aa59c3214aa09ac42902691b662b385a0816b26b44198b9d016a2a9463282d51bf215442ee8fff090226844d2842b1c1e1b6431590530b252a9623c81a6816b2e7463282d51066269c4d78e17016a178c8ab8d270c32120406f855101c213544d284731342268c619899c816b2e7416a8aa50a4a31a42f28f5504ca02d40648c6698d3238c4d4896d0542447c3098f3c98cf320430c4c65954a229a349c6e10d262a4a5cec985154a374a5aac15301e52d4603f808f03012a9623e81a6953304247434a1982f605dc0c58005154902ce2f280b293c306b44d34905a20a2e721c3c30114290e161c38905070a0e0c63249059aba0e2463341bf96a206fc1c1838916a90e1e6348d67070e357a481c4970b0e1872480c4970c3523f630d90250c311a5e48188fd120a345c480462d85421a5a298c2e51bf111b6051825a836f16fc2e189e0834f267c31682d5204e06dc6fc8757034e11b48a585dd2292113c75482991c3243a406b88e310da229c419896d1352033c0dd8c9f0bf23272236c4971dc24084737444f85aa409c54c81771d4614c20d3c99f036e069c4d389a5135a21b46d5899c834f18b416a81b70eae37e48a585dd204e11cc24b847b0d362c140bf83091d0e069c83b85750976334a0dbc62d089e0b5470c81b72242286480841b78c5a113c0db846d05aa38648138a19223e40446e18de294330b5415085e504ca3b9c7aa80c31e2a2862770c2531dc106de316844f036e0b5470c846d1dee0a820dbc2d5204e447c8088253049605e473781b716093bde23985e51cf23d540618497022511b616a8e1908f63bd412780070a5645243958e5f0b7a11b46e54ef588ee0b5481383091ff605dc7378ed1212218742dc83a910f244ba770cde31cde06da768c2d5200a3ffa227c637089d389e4538e17857a24d20d3c6b3022609b40d3444f8a5a0cec22791631b0518b64cf862d13091a56003870e8c5b374c23b862d1c4e1a544d38fcb195226744d1814901bd335e0718cd68d2b389c00a8e16800b001434a474b800a1d2a766c005208929860028a60942b001450a4563800a158a754c0052079187e002861e9bb300146ec421d800a08723a3c0050e8d37960028de48e4f00143934e1f800a387a65bc005196d009e00280269d4b001477b4e53800a394a74bc00522453a360029110991300146444af9800a2be2743c005210139de00290348ccb00143324e6f800a3a92733c005213d398e002900c8633001418c42d1800a0b4254cc0051531396e0028ef48e8300143a04e51800a394272bc0051d0d391e0028e8c9c5f001472d4e29800a395a6f1c0051bc536de0028db69b3700146cd4e17935e389c4d389a51a7a2672658c56703c6385a654c5671d42078c2e085b91cce0ad4236861698f732a4658841318f51bbe37790ba9c4f384c4c24e1799ba185a709c47b1ba518b64cf89850c5a374a706c0cf106518b64d6862d08f6269c4ce8e0d0f662692708c10d1b8d38366d589a49bef0cd44284ddb9a7e3a8209ac4830269374e15d88a68c5b26844d38637133a26bc3168fa88a4336ec29040d1866a03426d9c28521cd36ae19a8ebf0daa1c2433b9099229d34f619a81190b5616b469e84e89b3b3e947544d93887a35326c5c3671c4935ae3158f310b2933767338cdd21a507d626e8e25222636b41bc802503e9345e1b48ec68e5700142b385a121aa3c7468b85490e5616e48a44d65a0e62a820a4c33506d2052484c8ec69ac700848594d4d9f4a39da138c5e304e1352605283ce9563078c7d981f8954b04341594261954a09845584d3f800a398a693c575219d348e7d287089a1f0cd45324d0b88da152267ac2e70afa186266ec4e321c1334e29483128a0f141c0774b51a2ce2d4265ecba317da12b45f4408b8376022a656c5cf1df12fde5c6827317ed31f65c081cd16fd147628e910701f644140e68b8098db11541bc4c3f80de04ea61cc5cb0aa6431a615c4290269102e20582fa97fb177c2ff4b6b9a46343c27b8d26959b3f5c4a04a6185aa409c8b448f386ce365a325cf150c95233653085928fef0b948a4411d823a30aa3adc8cd1192123c46a474b80b61fda091d163139a0cbc4dd411d823a048c08b8c388de740dc56689e88cff11cc23c83e88cfb24e449a8433127d13360288057187d0c3e23483af1ee909e6299830e84c7353c0488f1081670b9462780b30c31024e2e58e9680f31d6c387874b03c6024c26685c10b72137475a882704c62044733856704f2185c82580791ca216cc04c44cd81261c3c0f18ea121a615d433f40938e1e22940f188070126228c16185d5099a3a842a886090e6619f45b5882704be1bcc78988b51b562242379c70f03c6133475088f310221bcc77e4b6b8e1e133475088f3012607e40f182ef055e0acc1368467022523ce2bc856b0cff098c40844cd81261c3c0f185c109ba0abc413826305de204411982490a9a2cb426685a481271c3c0f1875b0e9609947c582af05c219fc04c91510146) (ReplayFast.packedGroup 6 0x24566de84e6922715f42bd8b04920f244c48b89071f4e245248dc5530ddf0da4720458185ba1602068c9171256243449680d11235176e7b08fd52179176626a90a30ddd175e87380f302a63a8a259c4b3148a175c52c44b38bb2176c58b445b82ca0bfc22d84b29207023404782df12050846071821084c32b8413042918bca0a44722861a905b0cd44164f7d8b72434a765c54b0a9a138c1bc486386e615ec2a4485190c6214271cc60f21c21522434c3150169122e43482b0811343bc24580889bef3bbc7658dbf82be0ac2413c2af104e0bba6cac4d521bd216e42d8b789ae33c1c1d385a0995716342d2485390a637dc42c454389ca150a618c0f12285150e69f854300ba401a3cac0911ef9162e03e807f0b15150e04d8d3f0a86020c3ca4afda276081a570cc3115fa0cbc1998ae098630cc41998abe910b36544424b3f8c0a2fc2426ccdf10992c9e71c8b2695970f6c858479589c6401c6df858a8d431a8459f879509062c72550c48315950d461a883388e071c0c55045258a4a2fba60cc4531ae12f265e48bca955f115c60c4315862a308a410c1bb10411eae3d58b7291f723ec6188caa95372d8c0e68b64911f308c603835f183d221655a8a9b077e2aba43fc47d0675216e8628b9090af15947128f831909214642d8851077e215a434c7390519218e4348885077a218a43dc87b10fe123c447486987760f04434501998062d641c48c1aa01b2f1c1ad8bc497932f241af8bc49dfb3bf42a54f8b9f1628da803c54b0a9a017c69f476b97961dac5de500582fe39ba0fec33b096d060e03e808d0305066e0fe819a97ff0d3c25b453397a230242998bfea0031c8478388089fef439c87b861a9faf1a2c35a4ae987762ba2388c7110b2d3e1611385869be73e148384a85891219ea326c333150a227a07fc4b90c9a03fa502c3bd14092eae5d78df3175528161978349140904f609e8d089de33f542f6421d9de208747524a7b94de0cd453d4fb992e225dc69e896e8847108c6ce4d0f89b6157485d42198662343a0ebce990ec63a2c10c81d695db155479c496b92d62bb47dc496b92d6111457687ee99930aec4584aed92d62bb423e912c95db25ac23e843d199125ae06f896b1fee2bb47eb4ff795da11f44bc85f10e3a25c47d2896e92d72bb44b54feb857220aa7efc3c1133d3ee67ed88309e0b0aec4484e0b8c2607248748e0a95db2bb43ec8aed0b9e17ac38d86bf13ba20fc23b89eb20e211ec4fb4aed95da3c142e785eb1f721c727edc2bb102d3c162e7847d0bd61c743718f571e0a458a576c5cf0bd61c74371899115da261a499c8e1035a24ca7ebc2bb11453f1e2a9914e9f731b8c6e98adb16bd3ed670688a68a2703c477790e70a252a9e05a8aa6987f03cc77790eb00f6054c61f4acf90ca2b148388ace99a70b8c6694d3d886a34f23cbc5cd0f2d19ee2e8867a956702d455944cd80a613327d9c2ab21b5399e8138e669f630d9c8aa469b811a1a6a088c42d0221189602b8624804f409c0134af9a04e2be2782cadb1fee26ca3bac2bb0eea22c2518cf0501bd16b67fb85ad1b1d06de2dd81b690c30ccc198886114613ea61988aba90c321840718ab69b0b35f46a985911b0935c600a8d709f2f0ccc8944ecd8afe3b327c5c33314612486080810d20c624827c3c2d518cd3cf616a9156960702945cb4a0d8b8616f47b88a0c94d32c0c5344f318586237a238c03b02750dee1bd84709e4f401c24f4a438b96290a784c3db1e4d2bde44882bd11b5220657b88808ab30e8c2ac4a438b9a173c5214edb849e3bd25cbcb97040d3ace05082089d53178c741c2a114c139a61b489a29c2f0a847594e0f8b9218226ebc947057a22e26b5c08d20011d9639c87649acf3de473486169acb3a1c81042eb85d615cc7b94d5f9382037c1b489f09abb023403d82589a9b3c5489f40418e72010266fc8c302ce05ac4414b978c760822111c223051105362f28c4f029a0b62480c5e505da2402440c881086a21ba556d1411d2129a65348b1e952b01ec03f84a2945f029473d496984ca0b3c73c8ee702b225a2516c3e30b8928ae2b285a094530b841718b048a331ce4158438384ca0e0a26fc51b0a320ecc26f4a21840e2e5c10447cf8b9212146eb47ad888a2ab22dacf55076e189a290c265059e3b6c73c4031891200c2255c7391efd0e0e7f582b0852f099414b82b085b309946e382e5052f1ce414b40bd85821942020c0bd00810b1e16c8b04817302e44d38c691c4e11ec61e899d1a9a267a0c8cd65152902e64d684ab01720bc44a689a7016a1484391862b0b6a1c6c6cf871d0dee1b8c0f580df0b9215541e28f011e56456c76787630b2a164c1cc8191058e027c1c187cf009512ae05a894d0a421c8c31580b9095625344d380b50a421eb44d444ab83c6433c68a85510b2a368411b82c1165a0acc184803709551eb6391862b0e3a1b8c2ab8edf08c616523d4c4511ae116d651687a90f5a28a42ca8da10e5e164c10a809f1d050d9686785770af20b4466f8b0485e710f42da40b9929a0bcc4c289ad1c5a1c6c6cf8f6d0aa20b0c2e780b91d9e3f2c4d490cf06c9253605a89b085e728b405a8a2f0b92288415c894d14520bcc8634a298aa2155c2aa8a29219e28aa632d0f719992e762aa8d6a8a4317b471685cf145d069e2908e84816b)) (q (ReplayFast.packedGroup 6 0x10f48938444887b38b4391862b0b92270404c81e3046e10f2222ce2d0e36367c391862b013208dc23a8445137e25fc4f88dff221e0b042a88648888b026411b81e31c5a1c8c31585c913fa431c68a864081130c4471687250db61c8c315871d0dee1b8c0f584450caa037c795808901be093c7e48ebb0aa2169405283cd059e370c7514655a24e11161888e2d0e4a1b6c391862b0e3a1bdc37181eb0bd2111406f8f571e561954044c74b11ca1dfc4d989b9138206ac21a8089078a456c842804b891a090c025474ba26e13d483089ca8cab093c3608229002a3fe4229876a888b09d471687230c56172404c81e3046e111404c823703c638b4391862b0b9213d48638d15137e19062ab89f889eb27f469e89d2862311e4188442d8aaa2332188c3111c5a1c7437b86e3085a3b9c89381d501be456c27a442d862238b438e86e3085a037c82884f5938244dc4e9442d862238b4391862b0b9202640f18bd9046e10b4222c9c1087b34548638557137910b604c823703c638b4391862b0b9217a4150842d1a2a431c293855710fa3582216c9d314b22112188c4790d82093c71687230622026406f8ebb0aa2085c2d283c7059e39e40ed874b1d450c46360824f1c5a1c7437185e9045209d406f8f57206e3fe213ac24f0131038608c8275062211f418888b308f227dc23a89eb090a038441f4311937638b4391869d139a0c444fb8881134e0cbc540431188f638b438e86f70caa22cc4e685c91dce07540f180df0622281c67485b105e620fa188ce7902020b3c7e48ea300c205947b2812a84eb046471687230c5617242f48275140e414406f809903c608dc68a90c70aae280a13ac8ef049e1b0411490368233046427a884904ea1b4439189b1088a2d2a13ac8f9138a252c12e89b08233046413a84f5062210b423e8e2d0e3a1b8c2e48af7204a0af40d686151b4e22d41328e7909a2179c5168101115e2dec456442d88f20462188ce2d0e4a1b6c391869d0e3a1a44371893708f224fc49a813f93f60c4208cc27509ea10f4716871d0dc617244a8842d027e239408c88e6827f38b438e86c90dc617240d68f3b1b4e16c4320833513720994898813f136d19064e58e792262040478d89c8885b2544716871d0c8210b243ec9bd066a273a21ecaf71c5a1c7421e86e320f510f62e48937087a24e227aca0b04ea2b347168265226227ac06d89dc84eb13d413a906b09e6258443e88f91c5a1c7439187250dc61a4434e86db11ca23b418888e290fb13d44b0887d142e253c15e847d1179253e4a7895d0b9e17b438e90650662255a43ec4f510fa254c15e847d1151254e4b08e2d0e3a1b8c12e8c6890fb21f449b4311887e3efc1dd833115b61214244838b06220d8243ec27509ea258423e89531c5a1c9436d871d0d221b8c7be84431c4e0eec711833109e221f41c849539c5a1c74371913309e20cc44a9496188fa2b3227ac27509ea23bc47288ed1a7a239a27ac27509ea282c4afc9d7138a34f450044f584ea41ac716871d09ea2544320c1ad0c81254671689510e39046608c8335226613c227ac95f110225044dd800713ee273427a8a071c4a0d9c23b8e7e92bf42044a0427584ea10b623d8af684eb09d44af894b0ea610b42f5871d138a1b8c12e894c92bf09d45054959866a0cc455346418dc62564278427588f238b438e86e30c8209d479d895992b242b44d9495984ba457a13ac2751c5a1c7435b89bb139a269c21c832f08ee38dc4f546419c5a1c744a8864092ab0cd42784951927225544a884391e9d255662089348c8338b438e86b712be25644aa864112c109d6716871d0dc61724840894104ea3ef47f3843d887a3672840ce2d0e3a1b8c566907b9e760af47f38335115109d6074827509e141de21f8fbea0e70a84182506b8bd20a842f4852b17dd41a6813830702f2378a833c1c9045e0c12823c021022508ce11983089e6b226c15e80e890fb049c07447c388721f0a42fc2e507051fde33080048f5b17943fb44319e72429c2a890cc885b1eb4218842d10bd1eb63d6887c8c971794172864b189d394e2a88f3499573b9c73c8f15195537562da85e51cf204247298a6099570564146492f8306370c37a8caa924f3754722828c92470b6c31385b512023594489491985b6179430f490d924e0efc486490f923224bc487892307b6411a82bc9d31abe27c41ed845ea013272c4dc89a5065e4022828c5e90aaa41261509092a08b24f415e88ae987325fc4bd8c3901bd40f64fe85db13f13f1e47288f501be3f1c4785037854237d281ac43f12ed40b616a8c9ca04b0af44585021877a414c4d2501b85422fba802c1792009401e0bf87269fab0b541848dc31f07448472b4e419c8222c221ecf7d087a3f9a7bec82b057a205a7b1c9b9087e2672720c2bd127d32c636489f113c6357c1ee845e97ff125c5824bd9a27a00e48a84bc782ba2c1258bcf1520d52b860f482fd055d296621e8d9c91b310ac46c475f89da02d2040c08100ba01dc04180851ec61d7a496c3150b3212da488c21716091d7e02c875e815b166c056485580ba016403b808310a91d7e0f68b4d0ebd23765ff80b48cc301ec80d41d98cc2076244cc3ab07521872031c8991222018c46e492b978e07345ec40ad8b3202b473741a789ba069a349c6931e55245e0f18f7d1961) (ReplayFast.packedGroup 6 0x13c436887230bda17c42e7903488bf03840d48fd32086369c2f684d50e3a037c37184f1066a11e443e89d71a4e3f9a211c0e10352108c716871d0dc6117c278442381c206a421184e38b9228c2211c5c901c206a47168fd31b4e1c74391871b09a21b8c3158d9f09e20cd4198842309c602e4070847509ea14de2b290cf036513d64fc89ed1fb244ac88744e39c5a1c8c3158fe7139e272c7898ea10c82274a211c47909a23f9c4e78f131d42078c4e98551190616541608237165a30cc5cb40e181c21f4c211415b88e6056c89e85c1096b0044606442380622644070c03116be108c15d88ad01c2374a211c031131603843f741118b9a108a070c0310e1e0cc408887c30f6a03843e5445f86621fba1f9c33507e5056e89e8eb51d3e00340ad910c88b71374752444f85821922222c86510de0cbc42c43c59f2e214a138c2d504e10b76271886284eb0edc50c41f58aca07d212cc0771ac9091e10f8558831b0bc466f411b8bca0b6204ec5d30235024e08a8872806300c4049818d013a091c125824d0bd23752125c6270aea0532123c0310126189c0c682270b6a092c04e85e90a4e3e1412382591d2e05dc72b8ce684b311f437d8923089a005461142478062024c0c6824b05b6179478b861f05b617941328e79162e1d920c6c03101260b6c04e8f550c4e0c247fd817701a30014627409380620b5401885e9031a41cc1268093204e03442f182a11d99034601885e9013a092c0c69073048e096404984771c2e154411b858719020edc2e387e50cba431c08081d5078a11f484b9056812700c404e84770c3a120430c85e30b8e16f412c824b055e372c0ea847d0bda1c743648275121e034448380931242242a13ac0310c32171c12585e9013a063423d907308fa17b4391862b0e3a11dc2f18259046e037c61c8cb108be40f44df89ba84b3063408c809c831b092c018818d04b20b542f490731e2e405c7c285e30542187a12cc031013a063412582d50bd215f4839825902f61d9a0c6c275049600c404e85e905aa41cc30e8d5d202e063424f427588ee0272125c031013a092c2da862722b2113c7aa424b806202742f4824b049e19e45b7907305be0b747378cb7213a178c295424b84960274003824b205a00c2125c47b013907a639590d50ace092c12985a11c3e0b7c30c8e5f0b7a38bc6e5409d806207a404e8275087b16d47aa8dc51dce334c0ed8e871faa083213ac031013a3d5431385b505b609d40f44429965e2d048a78adc84eb24046e28ee71aca001204ec44503d200c421e809d11ea23b446f88e5077e173c16a8ef90bda1f3c11b87230e4a0c2431586db02ca3f1c214914e813b111401881e905aa1f3c21e845b01be117c04e827512ee25bc82183bf0bda3c0477c871d0e461c9411b86f70c561b6c1848f45229e05944bd84298bc612d213ac5e90b9e176c78082751d5226f213acf610e4a1b6c391862b0e3a1bdc2ed84d505aa23342a886190c3a178c240903d04ea277a04ec9fd12fe22e42e785ed0e3a1c9436486db13c610a404e847513e1117e22f8fb905aa173c7b085db1e021c7443e86f70bc6160479e8619076e15448638a93046e07541848f830409117e27a89c088b7281c4fb897913760efc2e78f611df21c8c39282370c561b6c8a782d5223e154418489dd0852116a21ec753088a07a401885e905aa10f423987cf046e1dfc2a8904301be431c26a89e313e2357c1ee85371ed2117a3a9c03103d211143a947cf83c6032432e477f85aa409c324908d0c3a240c24a8e868ea717a450389791376173c7b0871d0d920b5421e8473046e27744f590c707ba154422f864906d2037a222c03103d21b042228fc88e9717a429546558cf219548028f908cab19e41278e9b213a085c1e38e771549111616a81db1d46448472b857111323a6a0f4c03103d20dae7aa86270bca3b9c7d98e7883d300c40f4844506d519062a8914e86d72bdc1b58dd7057a08f445488a30c8222c21b5c2d51262251c49f89370b9e3d841df87230e4a3be431586db046e453c88f83090aa20dac22d444583d22b340188af705aa327406f867102023864521844508ea0b1449f893b16f624f2222c2c5127e24dc69e893883d317a401882d5088a07a41388527203519061df8cac83d30b542398671087a35740898021001a008c0f48af8888b0b5470c90271dee10f4770808f054241a221ec2a1223d0b46168810f05650f1659d8b1916f62caa13ac4290ced046604c915116de0164035804b05a22d742e08d3f02163ad2070c1e3227a00340088475181a17047c48eb4806300c450589c501c2037c4a689e706620442070c031023217a4893809903c61d4c1508237049e28748638bef0aa24494293404b83c62ac4159864907622a62018c11901c2012c23d811505e211f413a89b3137200c44da4311a21e30543e7427582320384025847d08f638b439286db0e461a7438e86910dc6172413a8d3d027e267a13ac9cb14b220f2044c2a10615012e716871b1b3e1c8c315871d0dee1b8c2e481eb0622022413a80df1e5610f422288e50efe26e44e081ab078a456c84290ed0095111637180df1eae135437b8adb085a26b221ece2d0e3a1bdc3718723049e1b0423a8ebb03aa154474585a5077210f44dc89b71ec61f3a21ecadb1cd109d6044831104ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383463d43af950217843a84181816a15442c68eff075e060470490e9082f24ac3b543af9ff21a5a0a9c15301e638243f743ad8c4a11e40fe43a3885e105a1d0c4891f2a1dc21bac26f01c60dd42fc8c0f07270d4c01180f117190dd66098353004603c45c842cd801e440a10fca5f017229520d8c4550939056606180068287035c19d80e104c2217465140c3a24e06cc01880c302863b9c0f28e79059e06c42a2837504ca3fd46f1810f22b20b3424591270366163c0f3901505e2116c0ac821f1a760e4c23c86a08727035c42e8c9a82b3347c2338159060633e4695837901a6230c43d43758b4a1994184421f8a5e09bc10f8374859b3fd47f880eb1bc6244210fc21f07460b343028fcc86eb087c297826f08ce0564662814b05921a243408375074236b46974375843e09942af856109e63b220a1c48b1dce06c42a28547224e030c0d991590b1e079c1678265202a14bc178826f072621e41d683af06ea00c4290845b0606214c3508d3b028634aa245cee70362151489380c30366163c0f281e704ca3fd473c82cf202a14bc178826f0212122c1c983ad075e0e94018847b08b604bc37f81431a7634dc2ad8cfe8dff33e46958d290ab712b44ff4143843e158437f86850592156c0a18cfa8ac3087c2b0855f0c0a13cc697894709ee3442245cde502f62c120d8c0c304ca3fd473c82cf0362042424585690e4e378c7fd448b9dce079c13280c31c4a251c167848b0a9216e459e4853836611e406b803110ba2d8c22dc45b11ed122e16782650915116e88589488363449c0d840c3a24e030c89881b1a02a032e0d980e10679030e061912708f611f480a81b30062214a061c2cf1cf2449c5b782651fea0dac08980cb001a008c22d80c30b7206c480b8379155106c61678e79224e2dbc08982651fea032c006802308b63b9c0f38947036240542938af7969a2bda5b7cd5d16ed2d86232849c969715446d04919853224625a0c1a900612cf61328b17052d00de0f1824f0d822cb451085b309c600dc0cf8dcd1bb22d747c04b3b89c63032595c1d51dc92ca626e8e251b7633b20d3d1250452069a593cbbd17760d745dc4b19885e2ef24f7d16b120227bc5824af983c63e4a544c29b0bc20a9231dc0a10c75063e10981cd031d24ce49989909187324407b8cc0831b230c0c681691511215e2918856843b371410e4a69817225aa22bcbe717da115c5ca4a4d9b3e182a492cb29149a06ec492496192c229a458a4ae98aca14aa56ec88f1ce20c52025c2d500961f3a56dceb50b8207e255ac3311e723cfc27844d9883e12241ec84d8956718d477946258a123c1a083c1070c492ab66b18dbc92c329a4593492b92c22ab40e6892b081e2e02556cbb9081e2dfa54ec15502ae1d5a4adc08d153918fe7e1895b0c7e03f45be495b92b62d82553c3211acd25864b0840f17052a9640e8874953b01ec12d451d8a3a1daa437c0f1211e0034011886e9533459425b46af81221aba12ad02b04a92a362ce8e8c9503184c8b685a49043198474a4819904220624acc0b51566256454e4a599ede0de250cc0a704b518a6314840880fb01f47274a17911e12dc2fa90a093cf366c20449bf844a37e24b0c92b1a3125761ea90e91bf1255e6538ca092a71c8478386168de309a46f3430b8de20c2a147c5bb051d25464b2811f0aae45724a7cf331d2637e24a5ce570419251e78a8f33055d25168a383069287034c7bd49319d662e5a491c4851bfa37ea490c5e10c8d243e24484b11da637aa485c3ad0ac5241e4c8816f107d23260b388c88ea307146b18e908c971d4432545219956179c29049039f4a1b54730436386c6227a46ac2410476251a386c8eb035a24f2146c5e1155a0a3233ad0c310550a46010826705210bce2ae82f31dd61a4a10dc70d1e19013676f85570cde013437086e30436367c3848deb0b2616542468674919b141c6f080ee91633dbc1bf489d888e3822147c5bf0b860a3a442c33313650d1e1a383f290e722743fa4171866205c44fd486f867e1022432c33b09d9218e1ec84211b1d214e1e5833b0892214a219c4330ba20d242448dec90bf0eec757485384c200544298d7c90b325644a14853910a2cf45748ab4908709941728e9e8f87179442f477f8aa23a1210ec26504391d9e50780de8ecb077c135475386660cc4535458d811a023c2c6409580ba2512033c09500cd196e08582b48cab0ecc1da861c8097012c59644f58bd21d9a271c025171502e601884e30c5a17a415080b9138226e41e5852d20a635b205cc1a909ea02e2316c47b004d176e2ed8e6289c7009c2f484e30c82093c32a8ef489c7009c23e865b006206a431684e312bd1bee79580de8c5b17a4320824f0c5a009a32dc0270c82093c2f4803108f614dc32d852b1cf5196e0f18aaa8c8306cc01845db83ce2be22d8c65b0b2915662a890ce88472a3415d88d486ef05e480342f39dbe210c370402788460bcc4dc896f0b9e22a407081a90bda1c7438d86e30d920af46cf8f2b126e037c2ac84dd1b4e16c478981e303f2349c86789c106ce27142a88f4719063bec4db82c1046e0ddc5968037004d156621180e1035225bc2e785ed0e3a1b8c76f89bc85e7108c4b785cf115203840d48da70b6211e44d982f31069117e17882bb00f1108e21180e10352117c4a684f58662) (ReplayFast.packedGroup 6 0x28ac2d7883d0b1e1074162883510a220cc41c827b0cee120c377427b866209ea162c41d107a06ac42388371b5620d20d5c5e90356205c0d585e914d2193442080df09aa0b1442284190b950b160d58a69058a0e740d580df09aa17247168f010e3a1c8c37b862b085a20d21cec45d109106ae31781ab10920e7442288430ae90e761ce81ab109211cc654439d873a21140d58917109106ae2f4853f03550e761ce88490aea210c317439d8a7e17a41ce45758bd202e44b5857510690b162f480df102e135416285cb90922d043f942c58bd21934420881701be1d0c48082db0b6a27bc41c8259104a1734162882a8aeb15d4424839d83560e722bac847106215d442081070b9620f41df884d1df115d64238575106e044441c45758aea1bbe23a883a8aeb11e441e83bf108e20c42ba8933219e3faa2bac5510aea037c26a86ee820f041c4184a2f906220cc41a89fb0dd21af41988fdb08ee11ec23e883b106e21b471b492b925620d2515c4a91456037c41888431fd528ae297845d81be13541728a2b202a37e43ab88310aa212047ed82e504ca037c70882b11076040422e88349457211c3268841126615441728e19108a20f406f8c4f03aa2a4c37b8709229e20d240bc84714d2205c42487c3854a1f0a499ca6905ca423240bc847106217243118833066620dc34cc47d1fb5193642380df09aa172c6d381a90c4620d4070833508fa20da1cec8470b9220ac1ce88470c5f3fac29f8830835720c441a81ab0c5e21020d5c1e3224a15440d5462f908e37c441940bb8c5e02ec422462f90662094317883e8b3b3f9423640bb907e20cc326859d108e177c2918def017610741dc83bb145620f406f871909aa20dc8bf88388b3b20fc19885c91882188c41b8f1308fa0d160d980e0817720fc41983310176211c6f783451b020d86200833a868b02ec42385df0bfa0a6c6f784c7083a20c441f883306623f8c15d8e21102e11f441b833b1f4a341c34c82f905ea0d846aa8d77068a1674141851a8c9b20fc49990150a4637bc42b8a310c9a06a433a824f1f92131c5174a3198c628ac33a864c8c5f0cc41de853d01be28c40d4867522a2078c030862f1a2928c61de8331156a42fc2a8823d219e20aa326c83f125621244999015105e209406f8f2b0dc21b8c34587091a1e2104326884515da20ca326c83f01be3cac37486db0c9a20f46f7841d106643d47df464d8a46177c38c8833106e193441c4933908e02e401885c9018606a4518492b907e24ac42380b90062313c31380c3035207542a8869301bd24ae412883f202a20bc4958331106524ae16a8df90aa209dc420856d22ee21144198d9501bd09de13b8ed90fe924467d380de91ff2d54873830891f7157468790d91ed9230e14080f089973f142d044bf892e0bac7234143899612fc0a185a485a70b4c18448958b321bfa15bca29056d21ee88488de90f328f450546758cea20fa0b5c0e9226605ac499485388b6349239fd0cf01bd1a760678970888725cc4c1848f12e904fe50389ad027e274c21c85f10e3a3e944e0413f940e1cfc05c847913fa270442284430be21c7439187250dc61a4434e86db135a41dc09f84811eaa287239fc9c108f227f44cb8845088617c439286db1cc226b2311cf0101bd16de26a80b28a7f030c05c45398aa21a4a29bc1bb17850e7606f82c5104906ae4238da119b20b04852882e820f0aec23d8816817714dc4b580df10a620fc2f482a51a4a13543a18623109238b438e86f70e36367c29c85510b923c0441281ab0e7e21e41608195090214fc6b4839d055633cc7d8810707ae02ec2db48798bce0e0a29cce0f0a720b0459548538a6e037c3a181a9107e13543f98623109114de29b85e9054a20fc6928f130ce92136120882489fb172c77884fc8fa301ac10446ffa1522fc234bd0ff01de031c20446898d1206cc29682a51a491a2681789330d120904819468984ae14b41528d50835b23a40d6893a8d0311ec070455f969a157c6fa46658392178c7b846379d4a3dc22c6cd471b2213dc6c3458b898a3a521c0c45507010d1e1a383cc876f0edc582419d833a06d22b0c09b1ae9157e2fc886d0ed5156e0b08fee8a8f008c23a83788a8b0a844a2418d831a2132290c4210fa1122e1e08eac882b076c10443f383c6192455880c9082a0ec42c58daf172d0eb674f81e30b823bf21c4c1d50d25037606e8dfe86a3395c7e441fd83fa18942fd85df1e0d07f623c833b096e11ec4cf80d706763ed45b6899d066a269a0c0c1fd016905ce1a8888e828711ec267814301c218ec0c08173068e0fcc5a483ad195e32e41c4899c87e711ec1d7c47901ad0eb60a183778bd211e431b434788f20cea0c0c479068d05ce23c847b02a5050e23d8479068e050c0a9c8a71c1a267a0a1c14302a6133c23c8347030211ec0b9899c83030604267434786760d1a0b9c59b067616cc27181b312620f0c71f817311f50d1e44786251259054e5048143035211cc23c89f3138627544d7815307b60fcc1a386bb01be1b442b289fb1421054e23c847b10b9050e0a98a09099e11e423d815304c211cc2a887a313e6270c68b80df06ee0a940a14153899e054c0c0c5a90bf618042f08e5882a70eb44d0859b099e18941d68def08f20cec239847b02a6035c0c0856b075e105c7fc889511fe)) (q (ReplayFast.packedGroup 6 0x19321f5c3630bfe0fac20f8885002e109407185370dae3332442c47b0832224220fc3eb08f622b420cc0cf002d0fae1f583630bfe16e45fe8e09083206e447489a113ba0ccc4ee8c0b037609dc2a8855d01be152c19d8d991a8910661b18e090372107c244801701c631946b74363910a03345fe8e0912e625ec4b68979069210641b18970883317fc2dd8e0908f2102420c858518610d8e210833306c522166da8e09130505c64b6897902e225ba218ce091bde093c218876a88270d4c5c68c210826303a04ec42b0139217e3a08a1490af2a2438c437786ee40c23fbc5e51b8e0b946278faf02ba1fdc30c484d89062342424c849179a03e463e484995362d9a423c5090e2e2022422c227137d210642d8016907f06ec51a483d9bea17e45a64817884e205a41dc6e31e5620e60d480e0828713240a148378482421241ac8e7019e2242419cf6510630cc4442482b9f46005a412c489083e393240bc3c1121d0dd647088f105320d241ba88de8c8b1734322478f865e217a372c0c51185162e054858a8967290c25946dd827e286a34fc5b91c7109d60be827484ff09fc58b454389ba150a12cc07b04b119a606189688c2b16cc089456f9672294a2acc1bd037227fc2ac838983720e240de446d89b63ca21c4c38913ed06e641e846d04ba06f415b89fd0ade38240dc843189f2366436041b9856e27f412e81bd08da23b42b78e0913f225dc0dd861501f63a8c218824f0f1e2f2c436847d006e24ba07dc2ff07aa2e7c5e580fd01f62d940dc8b808c2b43741ea8bc28adf0adc4fe81bd04ba15bc63189f70bf226944dc833106c22f8a2b7c41d134a11b44fc83b913ee134c82c89b888db09740de82b713fa37a400b8523053225dc4ed85d701c62e42218c2b713fa1e3c3a3869f13f10ade0de82b701be18544fc856f22ee280423689770baa097415b80df0c2a27e426e84310e6a433c0f181f90aa2182430382c10566119c379461593ee18540de89ff08da02e230ac9a513ee134c2c784f30c2a25dc4768529037619a4500855721be26e2334c95d179d1856279858f0c2a06f22d6c2c120e515be0de89ff08da156605c89f688db0adc06f81bd224e0972218c9f713720adc06f89a5059718ac35586d11ea60cc42688430856f06f415b82cb13ee0adc0de85e907110b2e80a89fe856f27dc4bb858f037a02e44ff89db13720adc50085dd002e3fdc07189a520420f2c2178ce319c217e45f442b7937213542aa8668837b23b44fb82cb01be0adc4fe846d140215544c78241037a16544bb87071b3e41ba236c8ed0ab20adc4fe89b9131e0904810846c8ab30adc4fe89b9131e27fc36e88ed0e46090431590210b2d0b2e4c78cc9137211f44e589f7066a1a7c4fc84dd04ba0adc4fe898f1d4207e42a8836711da09042ca82cb0e1206a434886e522a114ee8378f6d0a63156406f42b784ba1a7c4fc8f1301be269415b89ff0a62272c00a85ad13ed14c64c7847d19910ade4c78cc908ee14c406f89b913d20da412e869f13f21e3c2ef85230bfa37bc20e89a507d60cbc8048bad0d76040435586ed215e0ee42d085a90aa215bc128853b0536075415b480383760a6c5e1469f937226944fb89db09a63d4c374869f06620d248b780168c2b14a439e425d900627fc4fb825d13f224fc47686150dd619b48998e1d03a206ec80a89768e1712743798d1a84bb387440189ff0e1624fc47688170532215c4fe89a5047a097240bd13303662eca12ec8ed127e27dc89981d30cce1b8c12e89b88ac31da42b048039c8227dc70e815901711c2e0038e408dbb407c2f8438993fe0e245008e2d0e3a1b8c36e438993720e2400b8d930a610e26313855101c206a47e989f922323b9c1c480de8dbb26e44ff89a506622d04278453188fa272a0dec9b90dba15442aa8a010a6226e44ff84d5134a40c40de8f528dbb1354334d0df134911b64c78cc91c3a26e42368faf1b8e210c1728e11189e3dcc240810101be27a40ea880288db387447685dd0b1e25dc2cb87090e161b8c33486dd102e27e40e790bd0352037c8a8809919ea11b240bc9b91c3a349c06f89f70c0613547a9894c900715446d44415849210523f9d06d052d1d0e7b58fa68ddf216c1428bfa8d331abc87c428997aa17e45ef42239a2634948748223201e0a22345c1bb0c9b2f0c317c61320cd172e2ab8efa8aeb035c292cf9f002d0a7e14f85248acb0ef44fd83311e920e4222ec9f308ba279227fc9131bb5117648889c28867422c83842c591e6152213ecc831b4d09ee38e86e316823caa0d5c3b304f9041e6da82ff0ead005e05d883f002e09ec4224017817620fc0d58847020e24ac162801708ba10ca083c83f017606ac423892b04f621142918a2f108102ee0838837109220d441f80bb108220e4419889f1e5a27ea083c10710690e762b28b28820f20cc424839d107a20fc05d81ab1082211c2e884d313f61b8441c81070d160d2444e84ff105e06ec412439d906621241ce883e886715d421988488aeb20fc06f8835106e0524495883b106211dc7ed44338aea20dc41c883d1066112c2198847035620fa219cdef108210cc199883e8aeb20fc422860321ea20dc41e88031065117634c8830883320f41cec835017621040b88838858b24ac08340bb817620d213dc92b020e06ac42385dd107a) (ReplayFast.packedGroup 6 0x3244368e09002e088c0cc81b309c605d425b8b8d01c625b20ccc01700de01b4064886d0052382421881991779088e00b806d005201bc70485fb111e318c2dd896d135206cc0cc81bb04450d2e81d83a0837f442489986750856083a0d1c1bb12d9032623e80c8820f02d442384b68193032455980c9020e0dbc314410782e217d4704806d0192005c4a1847506de102443785c30c7e370c31d86f5020e0de40df899c820f370c37a8a988193005c1a581a3019211d470483d10812423c08343d19c1243ac06484750346041e036806f1c121564379842b19ca038c4518169020e34321bac75b091221321a5ce0906960dd4380886f005205c41e7c427002d0dd631a8e30869701b4704837506961c0431a81c303061a2a1a5c37500da00a40378e090696147400b43759c1223fa1a5cb551b86395420b43158856005a0d1d00b019301b470484751b7212746b585fb034603244ae850f0cca02d41fd8821096d068e03684751b7217ec0b88661093a068c17e8f511bf205742cd834b0565068e2508f8c819301b423a8661094212740648f8c805b00b466140c982e201b423a866109420bf481381a3004a004406980c913cd068e03684751b7217ec0b8849d05fa3d441e890b90346101c46e41a380da11d46dc85fb093a05c417e8f5107a242e433084a111ba03260368db90bf605c40378661093a0bf46fc8e650aa23d440ae8e0921ee12040148631084e1d14105881f103607543a180c9104501b623c847b02e2382406b81a31b663bbc07880f316aa43dc010800d0046373c03d808f099e01b41a783cf0612175c71a859f0e8a0c54074815316c5068e0378e090676005c0d18153075e20cc2178cd683473824037801701ae068c4b6872d133d068e0d1806e842b035c8ae80171352068e2178b748333442466789e11269041e03780170ab210ac08380978de63082020c2290c26081a014c06f002e06640d180290082025a107c0e31719068e0148890808338240788b5503460102014c01700de00a40ccc42f11c500a6014817100de37bc00b82f106ea238a07ec0f10bae03f2014c02902e2382447a80971b663bbc87580f101e643dc47f813b004611dc046808f08f61d5c36983791e22310c3948c1b11ae243204bc097171903f60068c3e812f382403780fd002d00b6071887b177900a60b8806f1c120bc417f8303005a00a409b817106060832014c1eb022a04dc5ee8b590052083c10982150332350a014c09700523d0a016cb55022a005c0d980fd198633546638215005a04dc61b40fd81c6237a07dce6f1bf101be47480fb1bde01bc00b80fd01ae11e422140fd81fa268426289c715e62dd2262c0fb1bde005c4d08479079606e45d08441183503f67048171019a005c03788ad019e271c43789a112e6131407e863f05fe2fdc81c84790ab113160b8806f01f6177c2fd8e090a0a08a42628521a11e1b942e244c5819a05c400b88ad019e271c23a863f05fe0abc1598f8f209d109e31f83030dad068e07881a311fd04762628eb6808f2d240d98427191e326464b811d192632540238818884f03a488481bb188d0ebe417869d1145068e006913881f7005c4ef8e09075e25cc0dd81711c1203ec0d180fd979603f407c8b9f16aa2e021d7c9a113be01bc0b88e09075e14840698353059a071c2138751837625ca213c9a10e02109a290cb7516f211042fa8a3f03762d940e490d7030618fa1d7c9df02e238244b981bb01f60ebc5b281a39b32068c15743af875e01be03785211bde277a36bc8490ed51a2e31f80168c9b357416941ad835a2772290c47b0a41110e1e58443134114861e589a1002e110e2ac844118360f041dd8ac880df13cc03789a10a520ce41ecc47b07950ce619c8317111d0e4e160808a82eb05d47388e9a80df13cc4d0839307b20e4c0088e0909e600940e389a106aa3c1c18b83a708f601fc23e8e9b179221b403781bb203228ca1ecce09004a071c23e847b10da0cec18a84b70b3e138c3b5439388ee05c427989a106a611f423d886d1c1221fc18a84b70bea167c03e88ff0ea2109c0dd8c03171a218452043639b32068c8bc41719c122ff41ec81710d1625ca0b8c3d906c62ff4704817111be238c1c9801682e3110c1ec836317fa382400b81710ab211ec20f81b30a4214dc4b69109163114860e382cd16d105c65fe8e090c5e0f64704853702e1110e36b83d91b6a38243268973130625b440b82b7088637ac39986c30a4211e44b844439c1225cc6da898307b225b440b82b708e6110a345c68b11d10e4e07183928daf0f645fe8e090dae25fa1c9c349085e0e4c66d90eb19691c4e2d981448c9b19341ec8bfd1c121b5e34588f48c9b18045fe8712884f40345e5441f8f760fae127814287b30fac1ec8bfd08f2273a1f5cbfd0372107c1f5842713510fae5fe841f1b6a284c1ec89cf0372122423a905487b32ff44ef8e0917fa36d4509897b07b222d44bd80170e761224247855908e627b21ecc3d906c611ec0dc84891dba1ad435f8ddf002d0d8e1b18bfd07d645745fe836313520fac4e78db51426193423d81b90f1e26f2326c363083f2ff44ef43eb8bfe03342dd8e0907d50d8e2ff80cd0b7638241b183eb88121614618801686c70fac1b18e0917fa18bc5e181bb11cd0fae1f58db506c623e40dd8bfd1c12))) (q (q (ReplayFast.packedGroup 6 0x1c7c09b405580aa04aa0a4c137009d04ae027812b026f0ddc2f8412b8eee1c7437b87911d3204aa098c05700a23af2095c04f0a7e1e62029c05300ae1e0c744878a81d7371c2328fae809f04ac3bb81910f4204ac23d804e812f178459e404f809e1ddc02ac2b90ed9013e23b8137009e01542ee904b209a29640f1813105521a9a02ac04f012e11dc09b805100aa03ac0a48f23042a1a9c62d82a904320df452c8b2d0bc21d8210cc13700a201541d28f7718b2311425681b8842b0aac0f1813b1eee0df20a4c13708ee013c0758dad00a2025c098832706fe0df419283b11eee1e945b8813b02920ab445885df0f26366437982148293014402a8c5f18b6181462a4131a2a219242a08b3a81d7014c0288055211203ac0f18c3a809f04dc028847700ae015462b84cd055604246358f51009e3ddc62487a502622d84639413180ae01443028c75075631c425682f50f8d013e09b805100ae133402a8c57055631ac08481e308ee013c251813118e639443d2812f18c2312417b87c5090a1f1a098c05100ae015462b8755094631d463986050431025e04b81370262133204bc477026e052404b837f08fa3d2a04bd15106e600ec04b414986fa45440398064826f04cc14c84770f22013c0358069054611f409b814885473ad40f1826d05660ba427f414980a6015c02a904d19de33ac0ff8cf105f21efc3e287c102921f3214cc13300a6015c23e84770f4a0a643ee87db0f7e1f5c75584850d9a1b3c37687371d321c143ef87af04ca3ad214cc79100a6015c02882990ffa272c74483351d850a663c5805300ae014475584850d9a1b3c35586ed0e6e0e3c74c83350f821fa43828eb504ca1ec210cc80f04321f8a111c54303f10866029805700a2204c3ff87fb071a3a7471d421598a631dc27b8c6e825704ac23d812b0f4200a420e8215002e1d6406784731c021e2a10ac12b0f4200a422387828257085409587a10f1600a420e805300ae005c3c3877b07ba120c71d84330d961dcc361829907461e4c6f4848b0f390856095880b0ffa1fc4014841d00a6405410c87b70bba3ffc24082148433203c80a87b70fe200a420e8053091e085619b874e82571e8400b8029083a014c028821508ee06e43ac8169019e04ac32b86b921c61dec1978780842b11d43c1420f906a005a0fbc50b1d2507c60b78ec083c319e404141bf804e11f4004c1bf14d202e42f48a6703c207c45358a2314ca08642e783bb001217bc53e871d0e461a44165838b1b1629fa0f8c0b91a7a298c3a9841083c302e42f48a6714f610444e541c396f6070c6cb41bf94d2009c05c855903c206fc4da8477136e2dec32281c382020d9c56d41bfa08617b438d8d9f14d2009c69e89c712e211dc7f989d71a4e245c53485e914861b741df8d3d1df220a44e740e981d206fc15e88bd08fa07c2074c1f703860af429f8e2d0e3a1b8c0f580e883ef070c05c81eb02b1070e0e181bf08ee17a43798195058207dc10782b104ca0a8a107c1eb0ab211dc080903f16f63fb20fbc1bf08ee1bcc24e85e9206211446b741f183ee07c40df82bd03d6083c45e8e2d0e3a1b8c06180e981d21bea107c1f103d605640fbc1eb03c107c62f481bf017207ac15c8a671f82416c82085c9173217aa0f0ce1d20b634f47ee41bf83c215640df81eb05723f7469e907e81cb164c07284b083c306fc0e1c1eb0e1d06fe2ac81bf204617c20dfc5e9017206fc36e86270aa21c7439186e30dee18ac8438595038644640f08fd311e1078605c86270aa217a40df86dd0e4618ac0fb85948387037c1cf86fa837f02e42ac86270aa2456406f84d5204617c4352871d0dee07c20cfc2d7058d066650389dd139a28144dd419185761d62041c05d00be020c0428c4282eb2fe45d44171966e06ec52841079c86083207eceb10193009c3ec4073804a13940394097836a067c039c1e10a9625f42a7406f8712005c3ba8169114901b63b28006808f055c1db402d89ae1e5c58e4029805a177c2fd80290a0a143c704817122da08a40398def00da0f2c064833b00de21b425b8181002e26b44d385210c7e306c17f819104d60cec71881c31b0a023404889590e06129426c84890b22355a014c073005a37bc03683cb019221b42ef8e09005216cc0d980f1008e080c71f8a2118362ab442884770c7618fa023c01700de382401680290b6603c46f7806d079603240234029812e01cc037817100da0324016886d0bbe17ec0148e090abe0c0c07e908f1dde1b9407880f321ee3fdc09d87450a02008c0478c2106ea069c1bd40fd82e20324014806d0abe0c0c039868a812f01cc0b880291c12025c07883ce812f0324014806d005a157c6f783cb067621b42ef85fb001a008c89c810708ee127404b40738192035c09c8017019200b40378e0921d637bc03683cb008f0cec436820f2032300c7c58a26805b00b4294802d019201b4014806f10da0cec1e5888f134e26b46c1870312b22a1443e402d81920cec064806d00de3824023807310da01f40e480fd005a16cc0a280170c7e162c209402d9c1201bc036804700e603244368029086206fc016801681fb05c406480291e96138c1e740739fc603ca023c0c9005201bc0b88e0902ea3bbc87586e501e22d5407e85d7142e00840068023042a01cc0a981c706a6011a0bac06f00da) (ReplayFast.packedGroup 6 0x178c1b9c5e91d05092e1b58f550496334c0e1843c86df1d2c87d82d51c31043e24d810f0fc90dae16a902708d617a409a836b0c320a841328b3d0a220b621b5c1350c3d0d3600b88a9019e26ca18ec5a91606082202bc05702ba36da185c2a106150b2e7f1831c83b30764206418f813e0e640a7818e858f027c1cc82c6831f3a04163404f8aae180c269826f009e13f477185cb1fa63684391818f0dce18ac331834d1f9e0e5c04f82ca86cb186c47e8f26866f132c2d143278b32208430b42f78c820bdc0d980e11c2204dc38e8ba70dc603ec2788f3b11c621e44738c4111c90bde4a089391276044449b404f9c5a22842f6404d809e0132123c04f048d010e02780428597013c2574075809e01d2163c04f0c7908468298da2808313e40204161a24a2842082c1051fae227a07dc83122c100ae3018211005603ec163870d02c10b1e70c85231bd20b5c1418e1a82c3058411b89ed1dbe1bac33681d311d5058607d802b02c2263449e870d229a23ac375823b0cda074a0b0c6030422148c2ee85fb02c2180c1088f5f0ada193c2d341618c0608440b0828da2a63d7a0b0c02b0e1a06cc54e808d01f60b1c174875702c2347c67b828d112e25745518a24858f0ba430181bd00561c340d98a9d01f608446fc9001058e17e42cc8b26858f33f468e8d311a5a0bdc5438349150503ee0158603042206cc38680fb153a0b7c6fc83090b362f0207dc2cb0c06084407d8253058e0c2207dc2d5204e03ea165c0290596130c80542cb8c060b1c7a842058bf22982095ca9d05be3a8a08bc5f90c7100ae0158603042204ac1028117059606f2192c90105350b2e14d82cb1c320a0c16b42cb8bba400416585f905db11e40c042cb8e322192102c12b0c060844165841e825717741028ed102550b5e2ee8f5f0ada148c26f4205953a0814095c11702560a6a102c60304220b2c3dd402b840a00ac3018211037a0cec7f182ed00ee1d1c1d382d6840b12f430182110eae20242cc876905960b9414d402b805611e47f1402b8c0608440158d0b022d00ae301821105960a6c23e820517ea202423c86f50b320f34052875704de07ac14283250b6639240154325872a0832102c64f104212fc189805d00b23c7c2cf820485db0f3474a8bf485af01fc1e4849f089624b440441178c0608446da8769022e16646fc880902c6193a08bc11705d2180c0de82111bd2045c176895d17862a7403d87570e42125c0ae816105ae11f431c8ba30e0218c440a8f9f0e8a2062176c603042237a4176818a822f36d430182111bd206f408b856710121c8416b82ff880218e208bc6030422045c16bc603037a0cec1088de9200218e208bc603037a37a42ee8db5088e11f44669001030a18e42c2870102262da47cf8ba3172a045c40f42cb8052180c10885f9058e318c3ab858b1d450b1e16a89f4851300a42d7421193e20a244e48211059627d410881bd06663fa41638f590fea037c69389ec858f06f43718709222e26da108c1bd051227d42ee878d002e27244c68919066600a44ba8ff713b20cec10842a9888e00a2144c01713e20b1c0de89f50052111c2ac83c113b21e342ee89191fee25d41e580e305120aa2165c24111d50b1e4c682bb08fa22ba154c7790796338a14cc02905350a462858926851317e4665425da2423e3210cc5730492168a10ac5bd14ba1a342f182d50b0e18747f890908387185473c404b85aa012c69383f2837b02d44fa4159800a05641b5419180da398a0c5c5dd0c360a444a78926829b0a245ee40ed850203140764149979e304c27b8c28826b17942ee82a100e104c624c849b1bc501c609884730bc617943178bc3060e0c1405385dd026a11dc23a807121ba0522038c071036600c4508845b0376018c62641498bba178c2938c18826b17942ee89810bca04d2098c5e30bca18bc1828307204e1774098817916aa3b842938cd1130204d605c89788263178c2f2862f17860c1411b85dd0b8e04c4240861d0aa205240a690dd026a062c8638a508317062c8638b36831714dc86388f4826b05342f285e30c5e04c418390dd0bca178c2ee8bc3029202e40b28b550a4e33445248135148105362f285e30bba18bc5e1813102920c14240861d060e029c73283770f51052650889250ade120c0a441318bba064447b85e30bca17743178bc303220c1c0b28131029a062c0dd8980832317942f1830702ca05346158558831717742f18a1104ba04d44f6414d8c5e277c5e1875111d105265228537123904c62f285e321ba052405c814d02622c3a0a6c5e5029205942f1814d1856291c48f8537164105362f28149017243740b285e3026a04c45974149a1ba17742f18a11026317742f18527026235cc32a818a826317742f185271ae6183c351412b85ca3ebc6698f5080af0ea45e340059202189c16d8f550b6a3b9c061800504b20532025c2d50096078c32e864900d20acc0ae891280ab078c1b240539ed23c92028c2ff0309013e09582b9009e014c38e85ed0b9a1dbc02b80511086013c029871d00a9015e02780530e3a3d843b940559c5a1e92029c05500a61b24028812b05e2013c23c81bd032211dc3c381c30f15014e3c087910d2204c4364805302560aec23b875c80a3052438e86910f2208543ef805700a21f54198838e842b1e440278e990df2)) (q (ReplayFast.packedGroup 6 0x1ad41b383691b3e037c3bf86068437004c01485f902a6035c19d80fb1965037606e898483c3121413a40dd929a1564471896d05860bc40d1801320821fbc4d381e1135a37bc23b847d083a268c4cf80fb01b9078629d87350c562e742988e04834726a40f080df11c6068c4d3409b8136352a0d1c94d0aba086c009901512da08cc2ec81a3049e26b210dc7ef129a078410d821f8aba037a10dc1e108ee037c4d189a708fa267407d8d1683c302d44d88233043e02d40f084f304360b040f183f3075a1924159812f044d086e0f089ad0ff21cc437185570466269c76f84630435087e47181e1135a08cc279821f15d5078611980b504fe078401b4105849e0414014427f852e09fc4c2429791c60a5c11984f3130a004c014824f0d823c5441e4297934e08cc7098559133a374c23e8477133e268c8b984850dc2367c14b870512d90a5e3be91510496374a13fc8e304fe0bc413784f309f2200a13fc1a9134e0bc4119896d0fde3b7c23d8477214a1b842ac89a30582293213ac3db1e3108ce47189a7208231a44cf8935002600a420e89e1057a229c23b89a31af6267210fc9850aae22fc12082c1214a099477680de8433215c8ba42158bf22f020d1c52f0b1e180c279809b0aaa004c294856106c6068c6a541e9a02a004e4d78233026e1c6c6cf871d0dc608644a68603043e085400981e3134e07a4138d0a504960b048a88c831e8107a60f489ae849701a403590a504ca28a475a8b5d021634fa10cc9af042a08648204233842a08644d7421f935e08543f782198a7e269a10ac0df135e08544d3813710761c7210ac9af134e04dc38e80df0dc63d5c23e80fa842308442ac41ed8aaa07b20f7cdbb0ac6137424941ed8df21ccc38a41e9934e06f631681be820b107c2fc8f0a81cb00240728199026e1c7437b80d10209039600480d10bd2039407e41058f6a16dc3ec40e590861c3a004c0e501a2002408285e90d1104160cc80d10bd2349c14f405980b201a403582a30216042427f400981ca06640de80d1020a00245d341bd88ee245a072c1bd0f5a03920dec0e501a217a4421868881cb041461e80e501a217a4152864a81cb041409b82e50e4a1b6c391862b00c606f44e589d31fbe03920dec1050bd204dc38e8e111b8e040462781d505ca1c9436d87230c561bdc36480630c060e2436e80df01ca0efc1e081bd1e0626ec2408e531525041623d810483371eb400c4177985a0e140f9881a820b0414088c0d10bd21f0a082c02701a21f62031c19b00c604140688177174e3f74088903e820b05dc2ee8104833717742f2819902ee279450480df10c626ba0ccc0d112d505de2ee89d5139a011c2f2862c808f17940bb800901a2011c2f185c70c06066c2c785ef0e4a1b6c2ac8a0313ba26ec33b87e70332120c3cd84770379066e2f281770012011c0cd80d113d6264423b87d283371794068896b0b8e17bc38e86c913ee16e409f89dd0ace0b120bfc0051f19018e2dc85bd00c505f6002901082f7134c26d8b4282ef011c2ee817713a9041650485dd11ee17942f18a1113ca260408289ae82ef17744f285e31422270c50484d322fd01c6003833c80c73a7c3088ea0808f177400a400585aa409c031847302fa05fc0028fff0c321a6c023400580c6047416a800500e1018e031847d00c6448408e817705aa432c4a24063823a0b540318f5500e23ffa031c11d089a0b54031817b0bca189c1c18265052e1fcc13a827f0a16145421e8ec510d105ee08e82d502f609d430c807180e241ca0bdc2d52242151208ec5dd1ffe00a42618a9d023a05de23a8ed0823b00a42ee8a610bf241d2040c11709d9018e138817700c6020416a80d1060a04740388f2f070d04760d98852810305dc295406382ee14ac0bb80630c4e0a82031c57b03d205dc1508f55023a05dc1508f5502ae0c0c180808100c605fc48940638afa15ec0bb82a11eaa055c72b81e906060344106808108b6244c6288d3502f6018c0f78b4d1e2a07b20bbc0290bba2a7480a82d5204e29844ae861922920e1c48985f9009605ec0d98af682cb035c47a8017106a255a068c19b01a205dc16f82da81a3190406882d5046503460b280d106e505960b2821903360dac16a8edb113208520b2c21906d60b5416e88fd06d6086416a8365212215440cd80d104660b741bb817b02ca02e42f485c70bc617ac38e87230e361c9481386f70c561afc36d824b0852087c58f8ad108da2cc21b2c19b01a2086416a823305ba0ddc0bd816501720dac2f4808504ba092c2f185f10e3a1c6c39286f70d7e1b6c10f8b1f16662b445989029165d087e1b2821f11122c948388b1286cb1f9c5678a3680e30c0c03842dd85aa0b6e06884f484bb400c30d423386d608cc79783091d0e15ec16e86190d3e1872119c0d10bd20a8418282330061092e7378e9a84330b542f4819b1c2e0346002819b1eaa08640bb862702f6034210cc21903360b6c2da85e506d60c2401885b3028a080c1b2421988fa066e1b5824b0c82086416a87cf06de16f46e58a5d01c2066c12e861486df1a6c7c3430189c63de4122875e84b30eac72e423386020c0c78f8071070d089e1138232843319041b78c63049e427410c82d51cce3e3412e8c8884970dac125866906e9092e125916b0b020b5479e902704b22ffa125c24b06eb) (ReplayFast.packedGroup 6 0x1c7483283330dc63cac7d49064856f3c7c42a428b8c820a2a152c47500550a2e5c4870f207e09dc70e81bf0516380c5bd428b9f8238b481f80db04ca01ca12ec1550e82252a117c11d0b05088e2ee85231bd20b5c70c8f5f0ada08bc141911b141a145c1d9916483fb0cbc00941b784120aac09d417f8842004a09ac005026a3e320bbc24f02fd059616a82b28217042c0f1822303f215343e884dd21e104d6743813504b9016602c9150814f167c34c80290a59025604a8013014e05dc040809502ca130c24a8497088e1c5c3198f4b1082025422381650e2e3d2c24b84950c66130c2fc852482ef0254223833a82cb0254223833b012a2024053801302ca17e4312863882cb3ebc2ee8fff0dbd029e263809588f60254051c0290e1d025605184bd0129028e05180291f5e42aa04ac0a701460254271871703f9029e04a80a315660a8a051c4c7012a028c800916b0251028e223828b002502560b28447012a06dc05180ab014e01fc03d82a51caa36ec1a7863300463d2c23d8013088e11cc08982b70bf205da15bcb791066301a152c165002602540db844701560a2a0b2c095036e028c055807f04160bb48008e5502c906de04a88450bba06dc0148db50626392c12d83251bde224c728899512a60a8e25b8012836f02542ee84bb0c3606dc449914b0d5d06de815884505d22c1204ac20d012a11e410381b71b6a00a42ee8f1505b20a6a0dbcdef22d60cec6a48165802645ac18985dd096e1424281850f1bf206dc15385c4812b11e404a84c705461d1c0b242a3802617744a9828b867602020b2c4bb0bba186c26384c908f611e4239916b06760ba400985dd010218cc34d8013010240042ee9165054605941458a0c82cb17e42878df502c90a8e06b85dd0546142442042a3802614a44a984ec83fb07f4404429f8dee1b8c26a842d1ead03a619790a681bb21640094073837a00de4bc803700e611f40f440b98ace185a039c037002617a407289cd01fa10e423b80b900561c7435b80728173381c6434037802600dc05c80dd01a202e45058e2d0e3a1adc239802b13760a5423c89cc81bb03445058e2d0e36367c38e86b70ab210fc07488b3053e093c188802b08ea273406e89ba853f03445058e2d0e3a1adc0748acc84ef11dc01540e988fa11dc07489cc806f17a4296803681d300ac039c295137500de2f4901a805700ac4c6803701d200a414f847d0895010631c8012805727ac14f8fe904ee27c403980df008225d4074802b13ea00dc132847d136e272415189ed1bde02ec20e804112ea0e24481801285470cd42ae82f306da06a44674073808225d41c480e904ee27c40158037073a27b415c893d08fa26dc03989c922e61bac34781e3214a2884160823705f605bc05d427791d603a401589f504ee38143838d9f053e0adc3b889d884e3078c138429f88f600da14bc4d504ff437c0094277806e11ec074802b13ea155c4f6855501be154447582410b1e0bc4867825703661c34385404180823fa2093c55501bd010602089f111d603a401589f5058622fc09385510aaa1cfc4f6412790963db2020c8eb01d200ac4fa812711f6037c7f4826f006e049c2798041037603a401589f505860bc423e827f0f2a078c4e489b71d960cd42a8827684ff11f443f80fb1a81049e4f680e9024e37a213dc24b22a108ce220801281d300dc07489f513e6002623e800881d327ac4f980e90465089e17a8b5681d327ac07489f3026e1c74371803708fa272489b89b681d300dc13d89f3044e11ec49e80e912c509f61608b4a84f727ac06f80371e5e27cc09b871b1b3e17240f1824b214a082c16081a904f909d61648687058d08ce01b847b037d089e4f989eb044e037c13d8136844f27cc29f89ea82c3099451482af056207940848b04816b15442ab8160806f00dc4f54093877a004a01bc8af0576263411389f3005200ac20e803713e2004c04984470ab226dc3bc83cb093a1bcc19880b51afe101465d4093915e089c4f982bb131a004c01489c90666024c06b833b196617e46514037915e089c4f9904500261e3415d898d006e037c26a81050ab200a420e841b136d089e45781370e3a1b8c15d89eb131a14fc41c86fa843703840d481370e3a1b8c1a287d91fa63cac7748f130f69032606480e105ca38641758371023507a613780c883730d7400941a386be004a0a9c0a91cb504a6271834e824f09bc178829a824b3d4c00940dd87760cbc05a83f50d761adc35586d50722049c25c40b5877604940948e231d720e42029c05320b9004e4a689a1002603744cf4013802625b405a847308f6268c453848f0e76005a009c0130436384c05a40dd88f202d605a847d03d102d600981b9016a26c44cf82270346054c06e80130efa268c24282331ba609d41ce84dd1d42078c12590a5041226b42a882c10c1909d60a989a3134e037c43680fb133a0da4625423381ba086c009422781ba004c7e5821ba02a26120a9c153022a07a63f781e901b9054e23b88a681bb269c00b80b5136215644b680dd134211f423a88a7134637cc46c40dd81ba25b42ac8017034602d4009821b1bd23cdc11388a702a6035c0b48c8b1b861bd41088ca4844f03740098029083a21fc07d83cb0422369210dc9b10baa267c0098029083a086c23b89a3133a03ec2428e371896)))) (q (q (q (ReplayFast.packedGroup 6 0x401641e9800211720f2c00114210776000845a83af000489a41d3800209820e8c00115e9070e00086a0837f000442e41478002051a0dec001100906be00086fc83330004758419780021f820cac0010f45063e000879e82c30004406414f80022c3209fc00113c904de0008a8a824f000455f41138002270a088c00114ed040e0008ad881d7000446240e980022662073c0011301039600089d481c3000449440db8002287a068c0011291032600088ba817b000447b4083854205f203ac5e505ca3eb46698e1904ca0ac435980eb0de2044a039c001143e049c36e403787c600aa004c2650b89000601b80090001009e11481c707aa09aa000c0370002020c03981371b8a1c8c335802704f6092c0d48b2d046e074a013c07304ca000406185e900ea02f42dc84e5128e3704013807300ea000406185e90d1214ac1708336817b000403980c30bd21a2403a852b004e152c0f28336804f00dc0008073018617a4344847b0366371413280750a56009c2a8856902c202f4160832d152a258439788791a7102f60138da112cd00de01380370002009c06187d880eb009c03a8036816709341688e86816313740ee8fe50af208d203ac265016601d42f486410d1101d6059800100ea06cc34040758bce13742e28e25061e02e41b383d7026e1c743648027016228b403a40b18bce13742e28e25061e02e41eb8137004e220417b80b080eb01d401540b3800213742f385c516ba07e47ba81f903c611ba058c7250db61c6c6cf871d0d92009c015896108b20d9c7128e850aa21ef459a8ae30cee2d1a03ac96108b1001e074801280072b7400940018002001c1a240018166037c2f480030dba38b438d8d9f0e4618ac2e481eb000e020c2f48ffd210a417c2aa8ecf106e090c11c8399029e0004164826f209207a2000ce2d0e4619ac01380008007000c00380270d0201cc3ec83eb1b91000e01389f7000638b439286db004e005c46c89dc8007001c0018e2d0e4a1b6c0138075032a1cbc160855106ee232c0738227118101d601384891195000e716871b1b3e17240f58083016201cc137813f21da3ff48428ecf106e123412182391c5a1c8c33580270592000634186850cbe01d40228001000606bc0e840b1804e27da003c083004e001c05882f10166172471687230e3618ac6cf807304de11ec73c9131020200ac05e80c910022ccc7fe908520be3b3c248823904e9032661a8555140d02f60138b3116f62c42059c0270166282a058c0b3004e282c0418007016204fc41b80de81631724003896b026e1c6c6cf87230c5609bc0138083151e1f24548908520be3b3c7fe8239031d001e23d81150166009c00381eb017a03244b582f108fa093c23b802b01a2295c5a28ae315fe173c21a85ef0e3a1adc36489ab1e12418c058848702060afc32940d192d617a42d68b92819302cc05e813704ca0344064827681a3009c50540c98e3e009c06d8d59158a0da458840bd8166009c59a8e2d0e3a1adc568847d08ee272c0158295002502ce08881988107009c477404f840e16741054027804e020c07040339cf211d46e481510385009e01381370e3a1b8c0d484f100630cc40094027806211f407081a9004e04dc38e86e304e1009e013803312d604dc132871d0e3e1bdc02784d503da02cc4e2404f81be00ce4da803108f20a2c01881bf108609948528eb5058211d423e81010056404c5bd8422804f00c41458033009e020c01380e1026e06a438e86e31e5611e40648a7914da29cc53780bd214903260188083004e03840d481370e3a1b8c795847908ea14fc73c802b158e264c56a408388fa00c2027c033006203440278a74806700cc1788031027e013e23e80c880672714018847906ee38b439286db009e2b2456b82270065013e178803108fa086a019cac90ca22b5a018c1bd01ca0a2c09b871d0dc6065c019804f010600c44aa81a904f60382018c04f006600c414581370e36367c38e86c90dc6099485281e31d6a0b040808da1190615442a683671d1200ac23b8f4101c100c6027819701ca0a2c0188033026e1c7436481d704ca3ad408082bb118e11dc08590830055013e0cb813701ca00cc027871f04ca037c09f89c503db17240f6404f826e1c743718c5d0b56013a0ebc0e5006629e46c9884e809f0cd431140338066065c55e80e51582013c55c85c9026e1c7c145826503da2aec852827d219d00ce0cb89d3057a09dc0cb82bd058a099407281370e3a1bdc36486e3051607ac163829f0fda2c0426a8f5706d23c94019832b03aa075c15a83e11fc10a7e09b87230c561c7414f80de858f065c15e82c504ca04dc38e86e301ca3cac58080db15dd0b16132828b1b8a039409b871d0d921b8c29f8eb504f611dc080810b035200ac1b386b109d50af609b871d0dc603840d487cb04e314fc37d419784e211ec01887cb04e204dc38e86e3032e06a4018895508f62d7a138c1370e3a1b8c0cb81a900620b144aa81370e3a1b8c38d8d9f05162d7c15e8f2f04e21bea162c031026e1c74371819703523cac145871b1b3e3b7c3e582bd07e209c406f419781c211ec14580e1205600c409b871f04ca09ec15e838901be0b1469e81970e9a00aa0cbc197058219444e342c58e4a1b6c38d8d9f1366261c41289b4857b03944af4031802600c40d4853f026e) (ReplayFast.packedGroup 6 0x46405984b515f9017e1608f6d214a039a02ec3bd21be16ac54f405b80b6454481580990b1e078c02e8b5d0166013a02ec11300c2000426e81e50aca004a02dc05b0352163c0008d2703ca3b7c371870900ba1fac750804b0aa2044c8a78595026e0904070405d83c6170452e808880b7016c0d4800102263a842a88ab50025016e0d480010b82137474f81e5058219bc06d4057821e0b5409a40478fd61c9a002c05700b6011c00285dd08fa112c144405780ba016c0028f2f00ae371c1728faf19a604bc09980ad1bf101760cd8004801706cc0c28bb302d62e8a002c00b0e1e002c02b8047205a0b54338817d000a3e342cd86190c3a11942de815d208e2b8200fc0d7030a1e6c7b28c8c8017002c0238ca88017002c2f285dd006603f2005c075008e017423f8177003e002c30d849b08ca0ac413680f5053615d2005c04700ba11fc1ef8f2f00160ba40168e510026400419d807707be3cbc1748e5103f62c1402b800b0b32029430b8209041a118415384e31229007e023805d08fe0f7c00581fb1e5e015c42f8931003e00b412e815309c619648008013022e060200fc04700ba11fc1ef8f2f10be05dc02b800b0c32186c2cc8187041a138c32c80a106ae007c009405d808e11d402d805d02563b4202ec04700ae01d423a805b064e004c005900100ba017a031c3fb0636139a02ec3610b5d016e02b800b0a55015e02d80711e5e16842d485711ca20ba402b8475093602e202bc05b0b42002c0408057080235c43af405780b601c479785a10ae216a472880470fee0ba412885511c7a1b64631800b00c602ac054829b04be015c2fe82b301be075402e40d58672004a038c0d5008e016c2ee86d900e10206005808081ab011c02d86d90d2a016c2d481fb0db20b543388fff04a6409c02b40ab81523fc473740a98c2e186c1748e6e810305cc009405d83ca00040bd84b303a2190a02dc05b008e3f8a02dc04700fa011c02d80810156017406a8e7b0b4602942a88209041a07540d480a901d6037c349800081d706a4075804708ee3d42054c0471cf6029410681a90412075408385a30aa202a40a180eb8f6a1a4c3ec40d5801638a473e8a8d005a1872055d0d50e5602ac70f408185aa00147c688991bc50176023869480b7011c02d805d1e3a0594797869480ef007c2d2405f81020a8a00fc0811259002e70c82d50ada002c02f85a30a4600b470c400b851a3d7c005801f02621264728805f844606ba00fc02b1ebe002c0098481008e1d1c000801f2226037c03b8f570dc21ba436386ad0d7a040c860805f077642ba02fc5e3051a011c02f812680ef000400985e3051a011c19881d300bf11f476880ea803f002c3a3828d1ca2378c0d7400b802615b4023800b003e017c03b80851e3a0f3406a802b0b42148c0b080df032e000419f83bb1af10356042804700ee0f342b685a1010a011c03b83cd003e0d3c23a852308920602023c095008e044a05cc0630c35011e04a847900c602e402382d5229102e623c8063012a0004239802b01be13541b481d10172185c24084590d961aa409240b9812a11cc01580df06d200042a8856d0ec6079437c86a913f6004a023c0470ace11cc3d6847900c602e430c8cdd05ce0a9c0f381f503962a9c0f281b303ba0a745b5404788e6245a016c02d006611f40cc402d81aa011c6548033033211dc09d8047190a07940a3800109a6081c124902b01aa0b04019827b005a209a023c033008e022623b8198808f00cc0cc80d5008e04ec16080df0002135401682b5028e1d22016c25f04ca00b406d40478276051c103820b20560354044803305d20b94023829d1ca20f7c23f8111027203d42924147827603540448033028e0ba41728047033200cc088847701ea2ab40da829d007614920aac3bb0025051e09d80d50582051c06d8c8503ca00040d4803309a6075c2ac84ef03321b8423b8d9f0c1600aa0a3c033033211dc0d480df000200ac0a3810101ca044c1ed882c828f00cc0cc813b01120ad40ce806b08e10446136865a805b00ac0e18147005a3c62075c111057603aa09dc15503fe078c06f82ab01120004050813b08fa11dc066802b02262b2c07241558066066413b81e30066004c0ef80890332000406f81d502860834030811309aa0da479283310685050e10081b5007606da06ac47b014102260aa808900660352096c47308f62be42d9815a81130224050c03303310226050822b082a081c3e88088814331fc096814302aa00cc0c48f77014209741048b2d0352075406f85a50a720002096c14302aa00cc0548188811304b473540338112093c01981431d4500ce019833b03a605e4044847b0026093c0cf85a503b61b0429585b30a120f0c0df87aa83b7093c2d2855102f200040ea836d15d2037a0cfc0890cf20f1c1e4819f049e022423d83c9172e0f1c15081da82f3022423d8679049e318c84e831d078e0f241168b0502f20b4a0edd0dd1cb61eea044c03308a6005404481bf016f035c5ba408980660054229887f03a6300a019c47d011211e40194089849e02242d285a90a56142400982a105fe02da044c24f03b602a404441db849e0c2a019cee71cf20b3c0ed8ea30066370c0a88350829f11f417881988207053c7d381028003000450440b5800202d20bdc00102f501c60008070805b)) (q (ReplayFast.packedGroup 6 0x370c0c18b55045e04742d48f71010e004c01c8064810f36ec1a780810046026201fc0010052100c39e82a9007e3f8c0798840807f028c000803f0052100c15285fd0552459437280a50362001404380a982ea005a052c001007e00a42fe82a922ca1b9420182a51ffe309c42d8006807f00040148403054a1cf4154808f01e6028c0d583b50766168401f808790b6214201fc175010d00e62c4851b0b1a00fc01c89df01c6338a051cc1f0027301c0098c12810f001c6c64065980a30740098c1080c7414c0498908807f220c446848913bd001e0038ddd110d001e2478006807b223424288828073277c527848914b500d657381bb147500b65c28be50dfe103c4ef401581ae3232003c48510e9000e00080290a3e000c000847d0145000e0018001005211f423c818500220f941fe8007069e023c34b868a800f004423e8007002d000e000802d07f6000c23e8015005211e4052402d80020fec31a802d0bea2acc6f78062805b000c008802d000200a42c2821d053500b60008f5b05320002008c00108f2102423e8003005200447dd802d04c6041c032820c805b00040168fbb005205b42cf84c0805b00047dd80290c0205b42cf8262802300040168001081211f400885df0546034c1a940118546004428690a080231024001847d0b8202fa001c00108f200440148039081200ec01a8003041a082c1a78353044201fc6f7825a8073000423c8029007200fc106803d0796167c28f403d800200fc01c820b041a088411b8407054a11f423c800d005200f40548def12b61abc50c90fd010e1d1405988070422156445c88ad090a0c5438840b380021d5c7ae82a70a0102a601f803d001a003c23c847d0152018e00080290bfe0a6c132847d17b2018a054c001005217842fa80a8807b0004016c5fb0bbe0352001c001002200f401d8035054608341e5859f1bde000a00ac001067e161407885e1002a0a042ff40078b8616fc2dd8479000e00b439c8dbf0a0d00b60008def0052061431f83ff07960a8a003c0010b7611e40148185051217fc64f83fd050a18fa000c007005a0002056c1fd1ba1020e0b18058800f001c0d78159010502ae29182a9079600a415485f917d2148c10840a981e202960c2882a81432f8c0098be4813737dc06280f4810b0da4042409982a243f2045c15700b1005618d89428003032c23e847b0002022c00a813f03ae03946e886bb0da23cec05e408b800e0342042c1fd1cda3a748574061811e01fc042890a809b0f142224033806611e423d81bf099200a2019c04d006606cc23d84791e6a06fc01482151765013623c847b037e083c4b29015009a226c326823d01e606fc7b28f3503660cec030808b19ee32fc69080f70789022e01485f905fa3472030c029042a0c1a026c47b08f206fc80a83af041e259404a811f005201348ae89510376022c1608309060e0fcc30985f90135013623c847b037e025408f9015075e17544b287850bbe3d9402680991c66069c26e81f900c215dc2718c6c8133155426a8b9d01121cd43718ecf0e120b042d8408981f613a2040cc27155e2e6a03bc2a9043101d61d28c6c80e7122418a901c80270d6400940718876004a034c35b0025017e217801280bb0d24009405b88aa0fa202cc4550945015e22a837c805711a4015405588ce00aa029c10d00550136239802a80670414019404b800a319a023c6371d21001e00380df005a001436e8113008e15641df804b00560da409f83151d59012e016804b0bc601342a88e8f0111013601680050dba044c00380df052e0002025c02d000a1b7408980470ab20efc00380df000213540ca81e50aa63edc48d81d7005611f402b8198808f0004089800701be00b400286dd08e600ac1b4804703ca154c0188ec6808f044c00380df005a000426a80050dba011c2a8827e808f00b400380df000a1b74000811308e600ac1b48f5d090207a436686ab16a6004a016c0470dba001c01640478226163c000800700e60174009402d8066066401980e9000a036c016847b0ab2053c07284770056011c15982af0202099469980e6808f00b423b802b000a00cc074847b029e03942ac80df0002135406d81d5008e039c2ea82c303c2292c7154047805a11dc0158005006603a423d814f01ca156406f800109aa036c7bf810100a6044a003c19503c6001c36e8033005a0664558864905660ec42a081091ca2011c0348208800f078c0ca858f009a0664061804b01ce036c05a80bd00b2137402a81f903520d9c1038007046e188202cc58f03ca0e4c1f9405583c6163c0ca804d0332012c06d80b50186039c2ea805b005613740fc836700e21cc4303848f027d01360ca805b0056163c0f181eb031e000402c82f108f62aac02581190ab2015406d81a9090a079433d804c80b3163c02c86e300be01d41b3810b15b50166074858f0cce01dc06d8d27108601640f280e7035206f40e780bc80ef1c240f180b51c0a02f202fc05b00561b8c364807500be036a03ac0011a4e016486481e480e31b8c03880db1a4e079476f800080e31b2402d802b00bf3eac09f40078d921a4402d802b0192001c2ac8eab02420e3408940078d2211e407280070225016e239805a80bb0ef406d90df1e721c1c6cf83310a7a037c55a81a909a201740ca805f01d201860f1809916ba) (ReplayFast.packedGroup 6 0xd5403f808f03dd00a615d82771159009e03684b8801f003c0b5807300330f2c1088be8801f026c007847d06763fe45f1400f80e6026c0138029003206cc27185b308fa0914017800f185e0102007cbef04ee3c7c0028073077201f47f18e7100ea166407286ff001e2ac4731803b006a162c0978456806b3e7c445803d10ce0214438402f848a0454101802f0b3e04f2017c0411d921c841ab812b028a3e7c0174019813621fc039809b004e00a46fa8bef0b3e0074082859b02c2001402080190266053c5f08063017a01043908ec9178601ac1c28035167e2fb2031c2770e423b241908457055a1d2200cc7211d920d5c19182770a920064728810908ad00a60e481c7012201f401286350051009e1e58be900c6009c5e14063815e02ec0319053107e2b4a05dc8f515ca06ec51c40af82aa024c0b888f4813702ec00e809b00e6038405780e3059a034c20281c706a601040378179112a2fba071c07301c21492057c0730136038407180ae8177026c05d80e38806007205dc16b00e60384057cf9f079621445f4409b80e6112c00e4073800202ec00e809b08f6035c0578c790002039c039897100d2328c362897880e7038c07e82c300e502be00e809b08f60004057801701cf007404d847b000207cc5f0813102e902be08f83af0586039c20c80f080d3007404d833a805b08fc47a401d831601a45f483a7003a043c057859f0b3200b410b83c7068d02be0c58529021d007600e8bea81530efc4e2402d97d602bc088810f015201a40818be90b320e9c00e8e0b1fc6161407a802c815f062c1e580ae82ff05fc57887b31615018e03183cb17d1062e07f80a8815f01a45f4406d8f661b1475f82f91e9901a60368069062e2f92036cbeb03462f8a034c1b917d500765f2806917c5003e012801d001e01b2021c0af04e6010a0bfc17f062a272a019c03301cd062607f810c830f120c2478a00830b06140c38002830b06142258b73030a0364009804d1801061e0c38be8830b2fa40c281878166307a0c2cb730006060e23d80d683030ecc2e19164825b3c1406a40dd81ba2732074c0f10d8a07f4074401393a2306a005c01300150256009812c803f004c00f4001812a00020bec8450001013e009804e82f7004c15b407780ee00020bcc013031905360a6800082ef062c0004097812e00020bac0131ce905ce0098f2082db004c583416b9bd200020b4c0131c3600020b2c39d0001058e00986ae82c3004c12a415d8026256a0adc0130fb10566490800082af004c55241539f3600020a8c013120d053e0098794828f400400041438026416a0a0c013205d04fe0098b5080f3004c03c413da0fa000209dc4a7000104e638c8000826f004c40e41358026353a099c0131fa104c600987888257004c7bb40c181820002093c809000104960098ee882471d5c00041218026204208ec769000104661898000822f3d6c00041139bf20002088cdef0001043e3008000821b17ec000410b8bee0002083c5f5000104162f980008207178400040ff8bbe000207ec013131503c6009898881d7004c4c340e9802629c2073c0131149039600982ee81c3004c0c240db8026265a06ac01311c1034600989908197004c4cd40c38a46000205cc01304ad02ce2fc8000815317fc000409b888e0002041d1451635016658a84851611014e038801680a302e400b8233002602e402880b30106026c00b898902de019c25486031a123ddc13282b10212014c24280591b11026e009898900ce107415c893904ca0ac485289b30202014c06f8485171d020e05c8017086e02d2036c5db00d901460098be900a2180c142815f0135014604180c3017212a45f480510151020e06180b90952005c06582770952180c24280831839032e0098f7702e9030e00b80b901860b0404e823301ae03344e3892304ed032600988d31311030e05c80170466004c00b80cd0172030c491898902de03fa061c0b31efe014c06b40bf80263cc447040bd8bb6064205cc559017211ec03340b9802e01c405ac00117d2307c2fc8c1a8167004c14d8be880cf019c45540a5802640ca039c013100d01be000841d175500ce15d8001002600cc4cd8095030a004c000898b002e02542ac842b02d22eaa019c01300de11e405280130ab200cc2a8834b0ee2055439b89870db601ca019c0130156156401980b501be02cc1a5855d1dd102d62ac8315091202cc2278f988167004c0aa8b5e8157004c387406f802600040558de91bde1074223829b030a01bc5d580008157000400985df0156005c14d80b30ab20f2c108818502d23402059c647000102ae23c8001002615641e58211030a01bc81d813c814b0aec4c5409980260a6a043c2890001019e00987b8806717442e989de805f0e145d18be3169e2e1465e802f0282019a014c3570081004e0008029013217e4009808701ae112c0198b7881330004009808701ae00a4225803316d1021e0008013005211ec225406581f6048a01fc52917dd004e0008013080200a201ccb710001004e00082a5002602ac01485f908fa0aa401c81b1007e01046dd835506a6023c01190fd08ad00fe00082a908fa0b2c0008029002617e41548b5b079500e60008029002617cc1024013800200a400985f717dd004e00085fd055200a423e873d07ee0a9401f83030596))) (q (q (ReplayFast.packedGroup 6 0x2392010c2b901a9003600888f10aa2155439f4007802e006c00382c1001a0024005401d80060d32006c0070582007406684ab10b5001e01f8003003a011c0108559000e28744e9843713c60fbc07b8ed4800f000c02380210ab2001c4eb80cb11f210dc12080a90049001e01080070ab2003404e80fd004a0904474400d80060efc00689b5136605bc76b40078036040c0034021800600740158021138e033c23d88ac8057000c00e804708f6047a010c003003a0334010897100560322010c01d019e008406f847b00f100862e9801d019a0084767860912fe283c015c0090089008621287310e6a1adc31580ad11ca270429a80ea803b000c02b800f980e000c0324007883a0432001c02f003a2ebc23e802f000603fc09c80328007000c01780768007007401782a5005a000c01580072142051c1d383170e420d54132814f17f6309c0c38037001e020c02c80310126340a007c18705ea03f2003c003054a00740178035001e101401081b1184e001c42d80410086146201ac3cb005b11f400282a5003a00bc01640338eea00ca010c02f0041007623e801c805f008c0014021804205a2016c1b1175e00d40c38c26804b05bc2058ea68023004401780250046021a008c017005e004410f805b00c2017c0d6855109e601540d98023009600b401e8049176a24142d286050b162efa030c02309e6045a02dc011005e008c02d867503662ef202ac26500a9016e017802309e6045c008821f005e15440d98023177a13cc132805500b606b202ac0251ab60c842d2813306ad00462a8802f043e018c01184f30022016c1aa849300c100464ee8551043e3a842a8802f043e00440f1854c802317042df80630046180c1b38011214a3ad417082e30202015404a800313a22eb44e34011865200c43628011156d018e011860304ca429475a82e105c6078c0318101012a000c2a6886b10da0d9c02a88770d8a2eb2031c265214a3ad40f182c102021534809805480b7017402f8c0e80972ec427b8bb8805f00bc00d8551043e13cc025813b0292309c016860517f5015e06c8b78809b0cec603402f809a155c279817b00ae00bc4f1805d1825015e2798766809b155c0a0404b9ab61682023c021003500de01b8ac28017025c00540458dde002a021c6e5001501066d9800a807b0a1c005402d8506002a015c10b00150096083800a804702cc005401d88f20382004c00b003a02cc001800b0056007406180b309e60cec01282a30a1e00b45e2800917ae02e46d8817302c61d04110815d03d602c418f8bf317a214cc0ec826f04e603cc5c34009801600f4016801d016600ac19d82a30a06030c01280ff04263004604809f0b2223d40e68bb70e262db40218bf3008216cc2718023029e05fc33f80088087002c00e833b005600b460080c3004a30241cd8045007a02cc15180ff09e6091c60281810a1a03b45c3814b01f2010a020c00b003a0cec01580b302520a8a01fc00b04de026201ec00b005a0074059803b8676300a016c00b003a02cc015833b0546143c0618025005a00ec01e8bdd1796309405c8db102e6058c3a0822103d602c45e9831f0326305c13c867307a500f601d802b016900ee005801d018600b401581a3030a2f6c1f68db100a205f406e402b803a030c1e5847b005500b67fc80e904822a5c56f81fd15f500ae00e80c3027e397200ec00b0132002c016801d02da3c3c07081b3025e0994158828300550076005802d01c202641328021025609dc097801d1d6a015c0404037890a2a82016c4c9031100ae5a680a4804b142412c800e8043008408d400d801a03aa010c02d0006002c1418103005a046408981f71c2a048c2858231009606940d080250042016c015854e805b00b42008001089500b6000800507960004225800f028e008c1a783e51f41008e2bf83b3024d0076095808a8037026400540198032235446d4019847600b2007c00b054602cc051400d877e036a005c00b023a003c081800d02ee048c1488112801b003c172800b803a002c0068019098e010200cc06900150036007800d02d6040c00c400d801a006c39c80ef02be3dfc007401b8036002c01e80cd001e056400e833b007e010200dc00f02a600dc294401984ca4282006c03d0076002c007826902b2054c29485b31b9e003400c8df5018214341128135008100360078159003a373c0a98529001a008c00d80cd02060704282850f008e0104063803f9ce62f8c7cf804c807b002c007815903062da201dc00b007311ec09640378a1e140c01c8019851e003a005c00b02d6006201ac0fd02ae04dc464400b803a002c22580350e72156c1528457074a00dc2a380ee806f007400580350ab61ce422582a508ae01ec5914035806a003c0818265052500d601d800f003a112c2df83e507ce00dc14781b1038a353401a84e08077003c00e844b020600841338f6707ee385201ac73901de115c04783808017003c00e844b0206002c01d8021004a099c1a98f6700820fe4748400b801e00fc081808d012205b41aa803d119a00d42b588b7001500f600e80410682149201dc00f020607143d3800f038a00ec147801d0896040c39c803d018a1bc475a847d001500f639c80ef1c8a023c152835500820c6422b403b801e040c00682651ecd00d65f4887f0141003e289800e805f) (ReplayFast.packedGroup 4 0xc00682b9015611ec43f867d1aa5007600181430017000c005801b003a048401083d900a1008623d8210803b000c07d800b001a008406f845f08f600742ac40218aaa3d5c79f8e04803b0034120801b003a1b8c38490530b2d00762748f5709e2134406f81a903c6013a005c00301f6011c00b80030036275c00380230015006e0018005003a006c4eb8a130d8a134c00b807122f6000c00289d71c6e438c013401b803a006c0018017139e1b140388003139e00340928ebf04ee11ec36a81f10ab1006e01582c10ba2006c00b800d05ea00b436280710fea008437486bd1c6e00a2016c00300ce3dfc43f80fb025e2e92015c0030022134c78687310dc60222013c2771179007601380030186005c0b280df09aa044420e8009001a2ebc23d816700ce035c4568b7922fe0072013c0c3001200342ac801702de2eba010c4d3002201742748ed909f5003600180d101e2003400186c500990036001801701a203c401186c5001701c401d400191ea002c47c88ef0006239c18680030002156447387b3000600042ac88e701aa3afc36a9053004d002e00180070042236c47380d511ea008c477800b00121b14015800d05f20cec682402b8006009602988e6801723c401282c1001602fa012c00311ce0c34439400d8006239c00685951a46)) (q (ReplayFast.packedGroup 3 0x83c00a4001800e0002002c003000e239c2ac87b3000a23e447786c504ee121483c815511c9001e005800708f6056a003c0030022002c0048007140e008c2ac90530026005a008c009000e008c00c800d0016281c12080a702990026008800b001a280c0048111002e006c2ac806f02ce11ec459401b800600440058a03022212a42254011801613cc0088023000e277402e8d711825004600180110ab20064005847b1eca02da008c4f30016003c0118529000a282c2e880110006002c0028a0b095200640a8801f1f3a09da007c0030676003a00cc0030016014c4e6400b801a007400d800b0172006400380230d8a) (ReplayFast.packedGroup 0 0xc0038025002e001c00080390006001c0078023001a15640b7800501c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27463 : (runProg 6 (evenMask 217) (s27463,get4 s27463 0) p27463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h107 h110 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s27463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4649 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5402 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u110 Z2173 110),(R (R Z6858 u4 4) u68 68),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4883 u76 76) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5615,Z1370,Z1370⟩,⟨Z2401,Z7055,Z2401,Z2401⟩,Z3603⟩,⟨⟨Z599,(R (R Z5130 u84 84) u100 100),Z599,Z599⟩,⟨Z1640,Z5785,Z1640,Z1640⟩,⟨Z2640,(R Z7448 u28 28),Z2640,Z2640⟩,Z3823⟩,⟨⟨(R Z805 u76 76),(R (R Z5325 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1923,(R (R Z6751 u4 4) u68 68),Z1923,Z1923⟩,⟨Z2869,(R Z7810 u52 52),Z2869,Z2869⟩,(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4746 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R Z5431 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,(R (R Z6878 u4 4) u68 68),Z2244,Z2244⟩,Z3319⟩,⟨⟨(R u71 Z362 71),(R Z4931 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5665 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2450 u107 107),(R Z7118 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3663⟩,⟨⟨(R u30 Z660 30),(R Z5167 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7523 u28 28),Z2665,Z2665⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R (R Z6782 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4794 u26 26) u76 76) u90 90),Z88,Z88⟩,⟨Z1200,(R (R Z5475 u107 107) u114 114),Z1200,Z1200⟩,⟨Z2260,Z6928,Z2260,Z2260⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R Z4985 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5716 u102 102),Z1553,Z1553⟩,⟨Z2485,Z7206,Z2485,Z2485⟩,Z3718⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5854 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2757,Z7597,Z2757,Z2757⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z961,(R (R (R Z5370 u26 26) u90 90) u102 102),Z961,Z961⟩,⟨Z2047,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2047,Z2047⟩,(R u121 Z2962 121),Z4431⟩⟩,⟨⟨⟨Z247,(R (R Z4849 u76 76) u102 102),Z247,Z247⟩,⟨(R u57 Z1250 57),Z5508,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u110 Z2322 110),Z6986,(R u110 Z2322 110),(R u110 Z2322 110)⟩,Z3500⟩,⟨⟨Z497,(R (R (R Z5075 u26 26) u84 84) u90 90),Z497,Z497⟩,⟨(R u93 Z1590 93),(R (R Z5741 u102 102) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2548 121),Z7283,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R (R Z5279 u107 107) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),(R (R Z6733 u4 4) u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2849,(R (R Z7746 u28 28) u52 52),Z2849,Z2849⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩,⟨⟨Z1056,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1056,Z1056⟩,⟨(R u57 Z2102 57),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3048 121),(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2186 u122 122),(R (R Z6862 u4 4) u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4891 u76 76) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,Z5633,Z1376,Z1376⟩,⟨Z2407,Z7069,Z2407,Z2407⟩,Z3612⟩,⟨⟨(R u93 Z628 93),(R (R Z5141 u84 84) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5796 u107 107) u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2645,Z7479,Z2645,Z2645⟩,Z3827⟩,⟨⟨(R Z809 u76 76),(R (R Z5342 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1937,(R (R Z6757 u4 4) u68 68),Z1937,Z1937⟩,⟨Z2875,Z7843,Z2875,Z2875⟩,(R (R Z4281 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4761 u76 76) u84 84),Z35,Z35⟩,⟨(R u71 Z1167 71),(R Z5449 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2248,Z2248⟩,Z3327⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1485 93),(R (R Z5673 u100 100) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2454,Z7145,Z2454,Z2454⟩,Z3672⟩,⟨⟨(R u30 Z669 30),(R Z5176 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7534,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3868⟩,⟨⟨Z864,(R (R (R Z5358 u26 26) u90 90) u100 100),Z864,Z864⟩,⟨(R u71 Z2012 71),(R (R Z6788 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2930 u118 118) u128 128),(R Z4321 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,(R Z5482 u114 114),Z1212,Z1212⟩,⟨(R (R Z2289 u100 100) u107 107),Z6940,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5022 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u29 29),(R (R Z5722 u102 102) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u110 Z2493 110),(R Z7249 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3735⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R (R Z6713 u4 4) u68 68),Z1773,Z1773⟩,⟨(R (R Z2766 u118 118) u125 125),Z7627,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z968 u84 84),(R (R Z5374 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2076,(R (R Z6813 u4 4) u68 68),Z2076,Z2076⟩,(R u57 Z3019 57),(R Z4445 u114 114)⟩⟩,⟨⟨⟨Z287,(R (R Z4856 u76 76) u102 102),Z287,Z287⟩,⟨(R u121 Z1277 121),(R Z5596 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6996 u28 28),Z2332,Z2332⟩,Z3510⟩,⟨⟨Z515,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z515,Z515⟩,⟨(R u93 Z1595 93),(R Z5750 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7297 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z771,Z5310,Z771,Z771⟩,⟨Z1879,(R (R (R Z6738 u4 4) u28 28) u68 68),Z1879,Z1879⟩,⟨Z2854,(R (R Z7757 u28 28) u52 52),Z2854,Z2854⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z1072,(R (R Z5390 u26 26) u90 90),Z1072,Z1072⟩,⟨(R Z2131 u107 107),(R (R (R Z6843 u4 4) u28 28) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3071,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4686 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,(R (R Z6866 u4 4) u68 68),Z2204,Z2204⟩,Z3255⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R Z5640 u114 114),Z1390,Z1390⟩,⟨Z2417,Z7086,Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u93 Z644 93),(R (R Z5146 u84 84) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1672 1),(R (R Z5803 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z7498,Z2652,Z2652⟩,Z3831⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z6762 u4 4) u52 52) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z7848 u52 52),Z2888,Z2888⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5454 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2252,Z6895,Z2252,Z2252⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R (R Z4945 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5696 u100 100) u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7149,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u110 Z685 110),(R (R Z5193 u26 26) u90 90),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1724,(R Z5839 u114 114),Z1724,Z1724⟩,⟨Z2731,(R Z7550 u52 52),Z2731,Z2731⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z6793 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2945 57),Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1224,Z5491,Z1224,Z1224⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6957 u52 52),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3446⟩,⟨⟨(R Z461 u26 26),Z5035,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u93 Z1581 93),(R (R Z5732 u102 102) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2507,(R (R Z7255 u28 28) u52 52),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u71 Z733 71),(R (R Z5247 u100 100) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R (R Z6723 u4 4) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,(R (R Z7695 u28 28) u52 52),Z2825,Z2825⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5378 u26 26) u90 90),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R Z2080 u102 102),(R (R Z6821 u4 4) u68 68),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u57 Z3029 57),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4863 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1355,(R (R Z5602 u102 102) u114 114),Z1355,Z1355⟩,⟨(R Z2347 u125 125),Z7022,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3521⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1606,(R Z5758 u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7347,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z779,(R (R Z5317 u26 26) u90 90),Z779,Z779⟩,⟨Z1897,(R (R Z6742 u4 4) u68 68),Z1897,Z1897⟩,⟨Z2859,(R (R Z7764 u28 28) u52 52),Z2859,Z2859⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u30 Z1081 30),(R (R Z5394 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z6847 u4 4) u28 28) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4736 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1145 7),(R (R Z5414 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R (R (R Z6872 u4 4) u52 52) u68 68),Z2212,Z2212⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4919 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R (R Z5660 u100 100) u102 102),Z1427,Z1427⟩,⟨Z2441,Z7091,Z2441,Z2441⟩,Z3653⟩,⟨⟨Z654,(R Z5154 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5811 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z7515,Z2661,Z2661⟩,Z3854⟩,⟨⟨(R u65 Z840 65),(R (R Z5350 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R (R Z6775 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2910,(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,(R Z5461 u102 102),Z1189,Z1189⟩,⟨Z2256,Z6918,Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R (R Z4949 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5712 u102 102),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7163,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u110 Z696 110),(R (R Z5198 u26 26) u90 90),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1734,Z5845,Z1734,Z1734⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7564 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5366 u26 26) u90 90) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2030,(R (R Z6799 u4 4) u68 68),Z2030,Z2030⟩,(R u121 Z2955 121),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1231 u84 84),Z5501,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6977,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5046 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,(R Z5736 u102 102),Z1585,Z1585⟩,⟨(R u57 Z2516 57),(R Z7270 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3761⟩,⟨⟨(R u71 Z742 71),(R (R Z5262 u102 102) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R (R Z6727 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2833,(R Z7738 u28 28),Z2833,Z2833⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z1046,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R (R Z6832 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57),(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4872 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5607 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7043 u28 28),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3560⟩,⟨⟨Z550,(R (R (R Z5087 u26 26) u84 84) u90 90),Z550,Z550⟩,⟨(R u30 Z1620 30),Z5772,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2633,Z7402,Z2633,Z2633⟩,Z3805⟩,⟨⟨Z794,(R (R (R Z5321 u26 26) u90 90) u114 114),Z794,Z794⟩,⟨(R Z1919 u102 102),(R (R (R Z6746 u4 4) u52 52) u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2864,Z7803,Z2864,Z2864⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩,⟨⟨Z1088,(R (R Z5398 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2164,(R (R Z6853 u4 4) u68 68),Z2164,Z2164⟩,Z3117,(R Z4618 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4650 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,(R (R (R Z5403 u26 26) u90 90) u114 114),Z1114,Z1114⟩,⟨(R u110 Z2175 110),(R (R Z6859 u4 4) u68 68),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3211⟩,⟨⟨(R u71 Z325 71),(R Z4884 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5617 u107 107),Z1372,Z1372⟩,⟨Z2402,(R Z7058 u28 28),Z2402,Z2402⟩,Z3609⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5132 u84 84) u100 100) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1649,(R (R Z5790 u107 107) u114 114),Z1649,Z1649⟩,⟨Z2642,Z7463,Z2642,Z2642⟩,Z3824⟩,⟨⟨(R Z806 u76 76),(R (R Z5326 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1925,(R (R Z6753 u4 4) u68 68),Z1925,Z1925⟩,⟨Z2872,(R Z7813 u52 52),Z2872,Z2872⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4747 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z5433,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R (R (R Z6879 u4 4) u52 52) u68 68),Z2245,Z2245⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z4937 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5669 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2451,(R Z7129 u28 28),Z2451,Z2451⟩,Z3668⟩,⟨⟨Z663,(R Z5169 u84 84),Z663,Z663⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2697,(R Z7524 u28 28),Z2697,Z2697⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1201,(R Z5476 u107 107),Z1201,Z1201⟩,⟨Z2261,Z6932,Z2261,Z2261⟩,Z3422⟩,⟨⟨(R u65 Z424 65),Z4986,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R (R Z5718 u102 102) u107 107),Z1560,Z1560⟩,⟨Z2487,Z7211,Z2487,Z2487⟩,Z3719⟩,⟨⟨(R u7 Z713 7),(R (R Z5203 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5858 u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2758,Z7601,Z2758,Z2758⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5371 u26 26) u90 90) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2052,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2052,Z2052⟩,(R u121 Z2963 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z4852 u76 76) u102 102),Z267,Z267⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5587 u100 100) u102 102),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u110 Z2323 110),(R Z6990 u52 52),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3501⟩,⟨⟨Z503,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z503,Z503⟩,⟨(R u93 Z1591 93),(R (R Z5742 u102 102) u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2550 121),(R Z7285 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R Z5286 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z6734 u4 4) u68 68),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2850,(R Z7751 u28 28),Z2850,Z2850⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2115 121),(R (R (R Z6840 u4 4) u28 28) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3055 121),(R Z4551 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4667,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5407 u26 26) u90 90) u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2194,(R (R Z6863 u4 4) u68 68),Z2194,Z2194⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4894 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1378,Z5636,Z1378,Z1378⟩,⟨Z2409,(R Z7072 u28 28),Z2409,Z2409⟩,Z3613⟩,⟨⟨(R u93 Z631 93),(R (R Z5143 u84 84) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5799 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2646,(R Z7481 u52 52),Z2646,Z2646⟩,Z3828⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6759 u4 4) u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2876,Z7845,Z2876,Z2876⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z5450 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,Z6887,Z2249,Z2249⟩,Z3335⟩,⟨⟨(R u71 Z370 71),(R (R Z4942 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1487 93),(R (R Z5678 u100 100) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2461,Z7146,Z2461,Z2461⟩,Z3675⟩,⟨⟨(R Z674 u46 46),(R (R Z5179 u84 84) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1718,Z5832,Z1718,Z1718⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7536,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3875⟩,⟨⟨Z868,(R (R (R Z5359 u26 26) u90 90) u100 100),Z868,Z868⟩,⟨(R u71 Z2013 71),(R (R Z6789 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2939 57),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1217,Z5484,Z1217,Z1217⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6942,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3428⟩,⟨⟨(R u65 Z431 65),(R (R Z5023 u107 107) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1578,(R (R Z5724 u102 102) u107 107),Z1578,Z1578⟩,⟨(R u110 Z2495 110),(R Z7252 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3737⟩,⟨⟨(R u7 Z722 7),(R (R Z5207 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R (R Z6715 u4 4) u68 68),Z1787,Z1787⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7632 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z969,(R (R Z5375 u26 26) u90 90),Z969,Z969⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6814 u4 4) u68 68),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u57 Z3020 57),Z4450⟩⟩,⟨⟨⟨Z290,(R (R Z4859 u76 76) u107 107),Z290,Z290⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5598 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,Z3512⟩,⟨⟨Z519,(R (R (R Z5080 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨Z1597,(R Z5754 u107 107),Z1597,Z1597⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7301,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z774,(R (R Z5314 u26 26) u90 90),Z774,Z774⟩,⟨Z1885,(R (R Z6739 u4 4) u68 68),Z1885,Z1885⟩,⟨Z2855,(R Z7760 u28 28),Z2855,Z2855⟩,(R Z4162 u84 84)⟩,⟨⟨Z1076,(R (R (R Z5391 u26 26) u90 90) u114 114),Z1076,Z1076⟩,⟨Z2136,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2136,Z2136⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R (R Z5411 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2207,Z2207⟩,Z3256⟩,⟨⟨(R u71 Z333 71),(R Z4908 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R Z5642 u114 114),Z1391,Z1391⟩,⟨Z2430,Z7087,Z2430,Z2430⟩,Z3633⟩,⟨⟨Z647,(R (R Z5148 u84 84) u107 107),Z647,Z647⟩,⟨(R u1 Z1674 1),(R (R Z5804 u107 107) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,(R Z7499 u52 52),Z2657,Z2657⟩,Z3833⟩,⟨⟨(R u1 Z823 1),(R (R Z5347 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,(R (R Z6764 u4 4) u68 68),Z1977,Z1977⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R (R Z5455 u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z6896,Z2253,Z2253⟩,Z3373⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5697 u100 100) u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7150 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u110 Z687 110),(R (R Z5195 u26 26) u90 90),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1726,(R Z5840 u114 114),Z1726,Z1726⟩,⟨Z2735,Z7554,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5363 u26 26) u90 90) u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2021 71),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4839 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1228,Z5492,Z1228,Z1228⟩,⟨(R (R Z2294 u76 76) u100 100),Z6968,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3447⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5037,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1582 93),(R Z5733 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2509 57),(R Z7256 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3758⟩,⟨⟨(R u71 Z736 71),(R Z5251 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6724 u4 4) u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2826,Z7708,Z2826,Z2826⟩,(R Z4038 u76 76)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5379 u26 26) u90 90),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z2081 u100 100),(R (R Z6825 u4 4) u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3030 57),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4866 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,(R Z5604 u102 102),Z1358,Z1358⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7024,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3524⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5084 u26 26) u84 84) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u30 Z1608 30),(R Z5759 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2613,(R (R Z7360 u28 28) u52 52),Z2613,Z2613⟩,Z3789⟩,⟨⟨Z780,(R (R (R Z5318 u26 26) u90 90) u107 107),Z780,Z780⟩,⟨Z1909,(R (R Z6743 u4 4) u68 68),Z1909,Z1909⟩,⟨Z2860,(R (R Z7766 u28 28) u52 52),Z2860,Z2860⟩,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨Z1082,(R (R Z5395 u26 26) u90 90),Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6848 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3105,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4740 u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R (R Z5415 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,(R (R Z6874 u4 4) u68 68),Z2213,Z2213⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z4921 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5661 u100 100) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2443,Z7094,Z2443,Z2443⟩,Z3654⟩,⟨⟨(R u30 Z655 30),(R (R Z5161 u84 84) u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1694 65),(R Z5815 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z7519,Z2662,Z2662⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R (R Z5351 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R (R (R Z6777 u4 4) u52 52) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2911,(R (R Z4300 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R Z5463 u102 102),Z1193,Z1193⟩,⟨Z2257,Z6920,Z2257,Z2257⟩,Z3386⟩,⟨⟨(R u1 Z404 1),(R (R Z4950 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5713 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u110 Z2481 110),Z7164,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3712⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5847,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7565,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3939 u107 107)⟩,⟨⟨Z926,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),Z926,Z926⟩,⟨Z2041,(R (R Z6801 u4 4) u68 68),Z2041,Z2041⟩,(R u121 Z2956 121),Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4846 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1233 u84 84),Z5502,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6979,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1586,(R Z5737 u102 102),Z1586,Z1586⟩,⟨(R u57 Z2518 57),Z7274,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R u71 Z745 71),(R Z5266 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R (R (R Z6729 u4 4) u52 52) u68 68),Z1820,Z1820⟩,⟨Z2834,(R (R Z7739 u28 28) u52 52),Z2834,Z2834⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u93 Z1051 93),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R (R Z6834 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57),(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4874 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5610,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7045,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3572⟩,⟨⟨Z553,(R Z5120 u84 84),Z553,Z553⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5776 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),Z7408,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3806⟩,⟨⟨Z798,(R (R Z5322 u26 26) u90 90),Z798,Z798⟩,⟨(R Z1920 u102 102),(R (R Z6747 u4 4) u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2865,Z7804,Z2865,Z2865⟩,(R (R (R Z4267 u26 26) u90 90) u100 100)⟩,⟨⟨(R u30 Z1093 30),(R (R Z5399 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u110 Z2167 110),(R (R (R Z6854 u4 4) u52 52) u68 68),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R (R Z3118 u122 122) u128 128),(R Z4619 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5404 u26 26) u90 90) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,(R (R Z6860 u4 4) u68 68),Z2177,Z2177⟩,Z3231⟩,⟨⟨(R u71 Z326 71),(R Z4886 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z5626 u114 114),Z1373,Z1373⟩,⟨Z2404,Z7064,Z2404,Z2404⟩,Z3610⟩,⟨⟨Z621,(R (R Z5134 u84 84) u100 100),Z621,Z621⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5792 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2643,Z7464,Z2643,Z2643⟩,Z3825⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1928,(R (R (R Z6754 u4 4) u28 28) u68 68),Z1928,Z1928⟩,⟨Z2873,Z7814,Z2873,Z2873⟩,(R (R Z4276 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z5435,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2246,(R (R Z6880 u4 4) u68 68),Z2246,Z2246⟩,Z3323⟩,⟨⟨(R u71 Z364 71),(R (R Z4939 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5670 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u107 107),(R Z7132 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3670⟩,⟨⟨(R u30 Z664 30),(R Z5170 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1703 65),(R Z5825 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z7529 u28 28) u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3863⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R (R Z6785 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,(R Z5479 u107 107),Z1203,Z1203⟩,⟨Z2262,Z6934,Z2262,Z2262⟩,Z3424⟩,⟨⟨(R u65 Z427 65),(R Z5010 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R (R (R Z5719 u102 102) u107 107) u114 114),Z1571,Z1571⟩,⟨Z2489,Z7212,Z2489,Z2489⟩,Z3722⟩,⟨⟨(R u7 Z716 7),(R (R Z5204 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5859 u114 114),Z1765,Z1765⟩,⟨Z2761,Z7608,Z2761,Z2761⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2053,(R (R Z6810 u4 4) u68 68),Z2053,Z2053⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4439⟩⟩,⟨⟨⟨Z268,(R (R (R Z4853 u76 76) u102 102) u114 114),Z268,Z268⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5588 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u110 Z2325 110),(R Z6993 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3505⟩,⟨⟨Z509,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z509,Z509⟩,⟨(R u93 Z1592 93),(R Z5744 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2551 121),Z7287,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z6735 u4 4) u68 68),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2852,(R (R Z7752 u28 28) u52 52),Z2852,Z2852⟩,(R Z4130 u84 84)⟩,⟨⟨(R u93 Z1064 93),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2117 121),(R (R (R Z6841 u4 4) u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3057 121),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5408 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2196,(R (R Z6864 u4 4) u68 68),Z2196,Z2196⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4897 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z5637,Z1388,Z1388⟩,⟨Z2411,Z7078,Z2411,Z2411⟩,Z3618⟩,⟨⟨(R u93 Z635 93),(R (R Z5144 u84 84) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1663 1),(R Z5800 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z7483,Z2647,Z2647⟩,Z3829⟩,⟨⟨Z811,(R (R Z5344 u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6760 u4 4) u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2877,(R Z7846 u52 52),Z2877,Z2877⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4775 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z5451 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z6891 u28 28),Z2250,Z2250⟩,Z3337⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u93 Z1490 93),(R (R Z5679 u100 100) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2463,Z7147,Z2463,Z2463⟩,Z3677⟩,⟨⟨Z680,(R Z5183 u84 84),Z680,Z680⟩,⟨Z1720,Z5837,Z1720,Z1720⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z7537 u52 52),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3880⟩,⟨⟨Z877,(R (R (R Z5360 u26 26) u90 90) u100 100),Z877,Z877⟩,⟨(R u71 Z2016 71),(R (R Z6790 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57),(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4833 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6949 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3439⟩,⟨⟨Z440,Z5029,Z440,Z440⟩,⟨(R Z1579 u29 29),(R Z5725 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2498,(R Z7253 u28 28),Z2498,Z2498⟩,Z3738⟩,⟨⟨(R u7 Z723 7),(R Z5210 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R Z6716 u4 4) u68 68),Z1791,Z1791⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7641 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4022 u76 76)⟩,⟨⟨Z971,(R (R (R Z5376 u26 26) u90 90) u114 114),Z971,Z971⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6815 u4 4) u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u57 Z3021 57),Z4455⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4861 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5599 u102 102) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,Z7012,Z2336,Z2336⟩,Z3515⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1598,(R (R Z5755 u107 107) u114 114),Z1598,Z1598⟩,⟨(R (R Z2584 u52 52) u58 58),Z7303,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3784⟩,⟨⟨Z776,(R (R (R Z5315 u26 26) u90 90) u100 100),Z776,Z776⟩,⟨Z1893,(R (R Z6740 u4 4) u68 68),Z1893,Z1893⟩,⟨Z2856,(R (R Z7761 u28 28) u52 52),Z2856,Z2856⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z5392 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2151,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2151,Z2151⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5412 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,(R (R Z6869 u4 4) u68 68),Z2209,Z2209⟩,Z3257⟩,⟨⟨(R u7 Z336 7),(R (R Z4909 u84 84) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R (R Z5653 u100 100) u102 102),Z1392,Z1392⟩,⟨Z2435,Z7088,Z2435,Z2435⟩,Z3644⟩,⟨⟨Z652,(R Z5149 u84 84),Z652,Z652⟩,⟨(R u1 Z1675 1),(R (R Z5806 u107 107) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,(R Z7510 u52 52),Z2658,Z2658⟩,Z3835⟩,⟨⟨(R u1 Z825 1),(R (R Z5348 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R Z5457 u102 102),Z1177,Z1177⟩,⟨Z2254,Z6897,Z2254,Z2254⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R (R Z4947 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5705 u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7154,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u110 Z691 110),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1729,(R Z5842 u114 114),Z1729,Z1729⟩,⟨Z2738,(R Z7559 u52 52),Z2738,Z2738⟩,Z3884⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2022 71),(R (R Z6797 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2947 57),Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5496 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6973,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R Z488 u76 76),Z5041,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5734 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2512 57),Z7261,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3759⟩,⟨⟨(R u71 Z739 71),(R (R Z5252 u100 100) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6725 u4 4) u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2827,(R Z7710 u52 52),Z2827,Z2827⟩,(R Z4042 u76 76)⟩,⟨⟨Z1023,(R (R Z5380 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u57 Z3031 57),(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4869 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,(R Z5605 u102 102),Z1361,Z1361⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7026,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3545⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u30 Z1609 30),Z5766,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2629,Z7388,Z2629,Z2629⟩,Z3801⟩,⟨⟨Z783,(R (R Z5319 u26 26) u90 90),Z783,Z783⟩,⟨Z1911,(R (R Z6744 u4 4) u68 68),Z1911,Z1911⟩,⟨Z2862,(R (R Z7768 u28 28) u52 52),Z2862,Z2862⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u30 Z1084 30),(R (R Z5396 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6849 u4 4) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3106,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4742 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R (R Z5416 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z6875 u4 4) u68 68),Z2242,Z2242⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4926 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5662 u100 100) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z7103,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3656⟩,⟨⟨Z657,(R (R Z5163 u84 84) u107 107),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5816 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,(R Z7520 u52 52),Z2663,Z2663⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),(R (R Z6779 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2914,(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R Z5473 u107 107),Z1195,Z1195⟩,⟨Z2258,(R Z6922 u28 28),Z2258,Z2258⟩,Z3388⟩,⟨⟨(R u65 Z415 65),(R (R Z4951 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5714 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u110 Z2482 110),Z7167,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3713⟩,⟨⟨Z705,(R (R Z5200 u26 26) u90 90),Z705,Z705⟩,⟨(R (R Z1760 u100 100) u102 102),Z5850,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7594 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z938,(R (R (R Z5368 u26 26) u90 90) u102 102),Z938,Z938⟩,⟨Z2042,(R (R Z6802 u4 4) u68 68),Z2042,Z2042⟩,(R u121 Z2957 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4847 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1234 u84 84),Z5505,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6980 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5071 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1588,(R (R Z5738 u102 102) u114 114),Z1588,Z1588⟩,⟨(R u121 Z2544 121),Z7279,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3763⟩,⟨⟨(R u71 Z746 71),(R Z5267 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,(R (R Z6731 u4 4) u68 68),Z1823,Z1823⟩,⟨Z2836,(R Z7742 u28 28),Z2836,Z2836⟩,Z4083⟩,⟨⟨Z1053,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z1053,Z1053⟩,⟨(R u57 Z2095 57),(R (R Z6835 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3045 121),(R (R Z4531 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4875 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),Z5612,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7049,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3575⟩,⟨⟨Z559,(R (R (R Z5127 u84 84) u100 100) u102 102),Z559,Z559⟩,⟨Z1637,(R Z5777 u114 114),Z1637,Z1637⟩,⟨(R Z2635 u52 52),(R Z7409 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3808⟩,⟨⟨Z800,(R (R Z5323 u26 26) u90 90),Z800,Z800⟩,⟨(R Z1921 u102 102),(R (R Z6749 u4 4) u68 68),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2866,Z7808,Z2866,Z2866⟩,(R (R (R Z4268 u26 26) u90 90) u100 100)⟩,⟨⟨Z1103,(R (R Z5400 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u110 Z2169 110),(R (R Z6856 u4 4) u68 68),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R (R Z3119 u122 122) u128 128),Z4623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4662,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5405 u26 26) u90 90) u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 Z2180 110),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4888 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5627,Z1375,Z1375⟩,⟨Z2405,Z7068,Z2405,Z2405⟩,Z3611⟩,⟨⟨(R Z625 u29 29),(R (R Z5138 u84 84) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5794 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2644,(R Z7466 u52 52),Z2644,Z2644⟩,Z3826⟩,⟨⟨Z808,(R (R (R Z5341 u26 26) u90 90) u102 102),Z808,Z808⟩,⟨Z1931,(R (R Z6756 u4 4) u68 68),Z1931,Z1931⟩,⟨Z2874,(R Z7825 u52 52),Z2874,Z2874⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4755 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),(R (R Z5443 u100 100) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2247,(R (R (R Z6881 u4 4) u52 52) u68 68),Z2247,Z2247⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1484 93),(R Z5671 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2453 u107 107),(R Z7136 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3671⟩,⟨⟨(R u30 Z666 30),(R Z5174 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1704 65),(R Z5827 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7530 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3866⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),(R (R Z6786 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2929 u128 128),Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1210,Z5481,Z1210,Z1210⟩,⟨Z2280,(R Z6936 u28 28),Z2280,Z2280⟩,Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5011 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1572,(R (R Z5721 u102 102) u107 107),Z1572,Z1572⟩,⟨(R u110 Z2491 110),Z7244,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3733⟩,⟨⟨(R u7 Z719 7),(R (R Z5205 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,(R Z5861 u114 114),Z1770,Z1770⟩,⟨Z2764,(R Z7625 u52 52),Z2764,Z2764⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2064,(R (R Z6811 u4 4) u68 68),Z2064,Z2064⟩,Z3018,Z4443⟩⟩,⟨⟨⟨Z269,(R (R Z4854 u76 76) u102 102),Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z5591 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2330 110),(R Z6995 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3509⟩,⟨⟨Z514,(R (R (R Z5078 u26 26) u84 84) u90 90),Z514,Z514⟩,⟨(R u93 Z1594 93),(R Z5746 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2556 u114 114),Z7293,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3780⟩,⟨⟨Z770,(R Z5302 u114 114),Z770,Z770⟩,⟨Z1871,(R (R Z6737 u4 4) u68 68),Z1871,Z1871⟩,⟨Z2853,(R Z7754 u28 28),Z2853,Z2853⟩,(R Z4138 u84 84)⟩,⟨⟨(R u93 Z1067 93),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2119 121),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3059 121),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R (R Z5409 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2198,(R (R Z6865 u4 4) u68 68),Z2198,Z2198⟩,Z3254⟩,⟨⟨(R u71 Z331 71),(R Z4903 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z5639 u114 114),Z1389,Z1389⟩,⟨Z2413,Z7082,Z2413,Z2413⟩,Z3619⟩,⟨⟨(R u93 Z641 93),(R (R Z5145 u84 84) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),(R (R Z5802 u107 107) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,(R Z7491 u28 28),Z2649,Z2649⟩,Z3830⟩,⟨⟨(R u1 Z814 1),(R (R Z5345 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6761 u4 4) u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z7847,Z2878,Z2878⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z5453 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2251,Z6893,Z2251,Z2251⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R (R Z4944 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5691 u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2472,Z7148,Z2472,Z2472⟩,Z3689⟩,⟨⟨(R u110 Z682 110),(R Z5187 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1723,(R Z5838 u114 114),Z1723,Z1723⟩,⟨Z2719,Z7549,Z2719,Z2719⟩,Z3881⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2018 71),(R (R (R Z6791 u4 4) u52 52) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2941 57),(R Z4327 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4837 u76 76),Z194,Z194⟩,⟨Z1223,Z5489,Z1223,Z1223⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6956,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3443⟩,⟨⟨Z453,(R Z5030 u114 114),Z453,Z453⟩,⟨(R u93 Z1580 93),(R (R Z5726 u102 102) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2505 u128 128),(R Z7254 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3739⟩,⟨⟨(R u7 Z725 7),Z5221,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7650 u28 28) u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4023 u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5377 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z6816 u4 4) u52 52) u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u57 Z3022 57),(R (R Z4469 u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4862 u76 76) u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,(R Z5601 u102 102),Z1341,Z1341⟩,⟨Z2339,Z7019,Z2339,Z2339⟩,Z3519⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1604,(R Z5757 u107 107),Z1604,Z1604⟩,⟨(R (R Z2585 u54 54) u58 58),Z7337,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩,⟨⟨Z777,(R (R (R Z5316 u26 26) u90 90) u102 102),Z777,Z777⟩,⟨Z1894,(R (R Z6741 u4 4) u68 68),Z1894,Z1894⟩,⟨Z2857,(R Z7763 u28 28),Z2857,Z2857⟩,(R Z4219 u107 107)⟩,⟨⟨Z1079,(R (R Z5393 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R (R Z6870 u4 4) u68 68),Z2210,Z2210⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4914 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R (R Z5656 u100 100) u102 102),Z1393,Z1393⟩,⟨Z2437,Z7090,Z2437,Z2437⟩,Z3645⟩,⟨⟨Z653,(R Z5153 u84 84),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5809 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R Z7512 u28 28),Z2660,Z2660⟩,Z3837⟩,⟨⟨(R u1 Z827 1),(R (R Z5349 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),(R (R Z6772 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4298 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5458 u102 102) u114 114),Z1182,Z1182⟩,⟨Z2255,Z6913,Z2255,Z2255⟩,Z3384⟩,⟨⟨(R u1 Z401 1),(R (R Z4948 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5708 u102 102) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2479 u64 64),Z7158,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3708⟩,⟨⟨(R u110 Z693 110),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1732,Z5844,Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),Z7560,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3885⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5365 u26 26) u90 90) u102 102),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2023 71),(R (R Z6798 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4842 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1230 u84 84),(R Z5498 u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3454⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5042 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1584,(R Z5735 u102 102),Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z7268,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3760⟩,⟨⟨(R u71 Z740 71),(R Z5257 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1817 u107 107),(R (R Z6726 u4 4) u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2830,Z7727,Z2830,Z2830⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5381 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2083,(R (R Z6831 u4 4) u68 68),Z2083,Z2083⟩,(R u57 Z3032 57),(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),(R Z5606 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7035,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3546⟩,⟨⟨Z547,(R (R (R Z5086 u26 26) u84 84) u90 90),Z547,Z547⟩,⟨Z1614,(R Z5768 u114 114),Z1614,Z1614⟩,⟨Z2632,(R Z7401 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨Z787,(R (R Z5320 u26 26) u90 90),Z787,Z787⟩,⟨Z1914,(R (R Z6745 u4 4) u68 68),Z1914,Z1914⟩,⟨Z2863,(R Z7774 u52 52),Z2863,Z2863⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u30 Z1087 30),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u110 Z2163 110),(R (R Z6852 u4 4) u68 68),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3107,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4743 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R (R (R Z6876 u4 4) u52 52) u68 68),Z2243,Z2243⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z344 7),Z4927,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5663 u100 100) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2449 u107 107),(R Z7105 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3658⟩,⟨⟨(R u30 Z658 30),(R Z5165 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1698 65),(R Z5817 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,(R Z7522 u28 28),Z2664,Z2664⟩,Z3860⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),(R (R Z6780 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2923,(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R Z5474 u107 107),Z1197,Z1197⟩,⟨Z2259,Z6926,Z2259,Z2259⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R Z4982 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R Z5715 u102 102),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R u110 Z2484 110),(R Z7205 u28 28),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3716⟩,⟨⟨(R u7 Z707 7),(R (R Z5201 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5852,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R Z2745 u61 61),(R (R Z7595 u28 28) u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨Z943,(R (R (R Z5369 u26 26) u90 90) u102 102),Z943,Z943⟩,⟨Z2044,(R (R Z6803 u4 4) u68 68),Z2044,Z2044⟩,(R u121 Z2961 121),(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4848 u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5506,Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6981,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩,⟨⟨Z493,(R (R (R Z5073 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1589,(R (R Z5740 u102 102) u114 114),Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z7280,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3764⟩,⟨⟨(R u71 Z748 71),(R Z5271 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R (R Z6732 u4 4) u68 68),Z1829,Z1829⟩,⟨Z2848,(R Z7743 u28 28),Z2848,Z2848⟩,(R Z4124 u84 84)⟩,⟨⟨(R u93 Z1054 93),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2099 57),(R (R (R Z6837 u4 4) u52 52) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3046 121),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4881 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5614,Z1369,Z1369⟩,⟨(R u110 (R Z2396 u102 102) 110),Z7054,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3577⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z5128 u84 84) u100 100),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1638,(R Z5778 u114 114),Z1638,Z1638⟩,⟨(R Z2637 u52 52),Z7410,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3822⟩,⟨⟨Z804,(R (R Z5324 u26 26) u90 90),Z804,Z804⟩,⟨(R Z1922 u102 102),(R (R Z6750 u4 4) u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2868,Z7809,Z2868,Z2868⟩,(R (R (R Z4269 u26 26) u90 90) u102 102)⟩,⟨⟨Z1105,(R (R Z5401 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2171,(R (R Z6857 u4 4) u68 68),Z2171,Z2171⟩,(R (R Z3120 u122 122) u128 128),Z4647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27463 ok27463)
