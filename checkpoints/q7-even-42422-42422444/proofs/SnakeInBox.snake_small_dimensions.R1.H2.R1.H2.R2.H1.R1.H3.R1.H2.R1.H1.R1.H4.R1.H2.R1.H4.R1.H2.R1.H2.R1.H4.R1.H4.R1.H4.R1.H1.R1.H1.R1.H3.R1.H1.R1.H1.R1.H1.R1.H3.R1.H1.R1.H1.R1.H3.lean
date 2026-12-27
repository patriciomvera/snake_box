import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38799 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961818288152) (lf 972881985465417790) (lf 90117)) (node (lf 10847144912192639614982) (lf 8855274923874838855732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 119860189937736) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 94568470126724) (lf 136347495612440) (lf 972886378143219782) (lf 94568470126724)) (node (lf 4228243499) (lf 9372026952319524274228) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 139652204838996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260675) (lf 999900282278887444) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 10469507100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 9150620988537844842550) (lf 105015642841239) (lf 105015642841239)) (node (lf 1576312102422495310) (lf 136354743648356) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3309873) (lf 7010510433512864399392) (lf 3309873) (lf 3309873))) (node (node (lf 1564827) (lf 9371765739143089799212) (lf 1564827) (lf 1564827)) (node (lf 1017928978064261315) (lf 1117002666804314176) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 66528037642341) (lf 909828288926007304) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080962874132037643) (lf 8191210142822503530532) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 1597587) (lf 1116992771199516696) (lf 936859785516154954) (lf 1597587)) (node (lf 12416491657) (lf 8855337974269622157364) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 9371981927318366765128) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 101164465553420) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1053968763756265496) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1026920777310011446) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 14630469718) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 828752501456273430) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 116558702215196) (lf 18143619751945) (lf 18143619751945)) (node (lf 34088820293674) (lf 109963645616186) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 8191147090228696973344) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 9150485875051465343020) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 128649974693952) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962059) (lf 7969930263337716285448) (lf 131407411962059) (lf 131407411962059)) (node (lf 14227767303) (lf 101166210678822) (lf 14227767303) (lf 14227767303)))) (node (node (node (lf 11074084997) (lf 126450682822680) (lf 972881979022803006) (lf 11074084997)) (node (lf 102815948431523) (lf 981883680853770292) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1080976068271849548) (lf 6376005711) (lf 6376005711)) (node (lf 8121139304) (lf 8781541968785162420236) (lf 8121139304) (lf 8121139304))) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9150503894947532996662) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 1080990361923141718) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293463) (lf 101165136936982) (lf 3293463) (lf 3293463))) (node (node (lf 12550643867) (lf 126454307012636) (lf 12550643867) (lf 12550643867)) (node (lf 35738356211759) (lf 981886979388653626) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369781412) (lf 7969624018563054534664) (lf 15369781412) (lf 15369781412)) (node (lf 3342681) (lf 891800691847757856) (lf 3342681) (lf 3342681))) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1053967664244621376) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324303) (lf 7674512144379207122956) (lf 69826438324303) (lf 69826438324303)) (node (lf 17046683655) (lf 792726999885283370) (lf 17046683655) (lf 17046683655)))) (node (node (node (lf 13422895236) (lf 1026932871938015256) (lf 8781623061066245931070) (lf 13422895236)) (node (lf 24741830492172) (lf 128654940913716) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027423944) (lf 9150621000632472748108) (lf 14027423944) (lf 14027423944)) (node (lf 17114718431) (lf 828750302298767380) (lf 17114718431) (lf 17114718431))) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 1144014369366655030) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51683154083914) (lf 8634103167064992415834) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309861) (lf 6272613645666841002010) (lf 3309861) (lf 3309861))) (node (node (lf 15944663597068) (lf 9372026939125384740892) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 8855464078357723643962) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941383) (lf 720650711733633032) (lf 135805726941383) (lf 135805726941383)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565667) (lf 9371981911925203976236) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 9371864833728054919240) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 7010456379322219577356) (lf 62129856913489) (lf 62129856913489)) (node (lf 1080949679992307736) (lf 936849889374634032) (lf 1080949679992307736) (lf 1080949679992307736))))) (node (node (node (node (lf 155655) (lf 1080962874132037656) (lf 108863999754308) (lf 155655)) (node (lf 15503515811) (lf 954862082686713908) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 128656283091016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651))) (node (node (lf 918828892453707908) (lf 1117012562409111576) (lf 8191327257303536304202) (lf 918828892453707908)) (node (lf 7449600047) (lf 7822257256844736544822) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 972858890352525332) (lf 3350935) (lf 3350935))) (node (node (lf 10256632912558071889926) (lf 1144000075715313692) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17047478490) (lf 136354877866086) (lf 17047478490) (lf 17047478490)) (node (lf 3244351) (lf 7674593220167616217120) (lf 3244351) (lf 3244351))) (node (node (lf 1827007) (lf 9150422824656682041388) (lf 1827007) (lf 1827007)) (node (lf 55530505183301) (lf 1117004865827602496) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044900) (lf 101164197412872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 12214255623) (lf 8191327236412815376420) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 872488965) (lf 102260353220632) (lf 972891881070067792) (lf 872488965)) (node (lf 96768164659336) (lf 918833285802065972) (lf 96768164659336) (lf 96768164659336)) (node (lf 43985633099788) (lf 9372026963314640552008) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986798647) (lf 999900281742016524) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1080992560946429976) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 7822320307239519846454) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1144034160575987798) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 396334361072549908) (lf 8855392004271011168284) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 105015911276715) (lf 9371846811632964010042) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 9372026978707803340900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 891813892027105312) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 954857684774584364) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821732469624815622) (lf 14630469696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857656139978) (lf 5534689831825006821388) (lf 130857656139978) (lf 130857656139978)) (node (lf 139646433148935) (lf 7969849215037097885734) (lf 139646433148935) (lf 139646433148935)))) (node (node (node (lf 738671712145571973) (lf 139646432968728) (lf 7674737351848366751806) (lf 738671712145571973)) (node (lf 102266125508770) (lf 1053941275965440052) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 8781559983183671934988) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 7822230220953321111580) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 1117021358502264918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244315) (lf 7969849206241004863510) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 139648446742556) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 1116994970223034426) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273482279) (lf 7969660047360073564168) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342687) (lf 7674737335355692335136) (lf 3342687) (lf 3342687))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 1080990361923141696) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 8781316788803793485836) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1144046255204073483) (lf 999900283755282474) (lf 1144046255204073483) (lf 1144046255204073483)))) (node (node (node (lf 614411) (lf 116554004594712) (lf 936857579513495620) (lf 614411)) (node (lf 95119232770189) (lf 8486529193584326639668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 7453205263087864905748) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980732527781374738436) (lf 8855256896282189807644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680295) (lf 125356540198966) (lf 34638307680295) (lf 34638307680295)) (node (lf 423388398255423514) (lf 8855473103149164445786) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 810742496698466348) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8855473085556978401338) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846534) (lf 8191075019440519381000) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 11543085063) (lf 828759099465662500) (lf 11543085063) (lf 11543085063))) (node (node (lf 12148056197) (lf 6863008549512073887796) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125705) (lf 8486457146985404858440) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129789796432) (lf 6051252709085342334988) (lf 62129789796432) (lf 62129789796432)) (node (lf 819749693805658136) (lf 7969849220534656024624) (lf 819749693805658136) (lf 819749693805658136))))) (node (node (node (node (lf 286739) (lf 900819985864507416) (lf 122058139484228) (lf 286739)) (node (lf 11879637157) (lf 1080962874132135988) (lf 11879637157) (lf 11879637157)) (node (lf 129207314768067) (lf 8486529204579442917448) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 765688909446594572) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 16107044888) (lf 999913473465630800) (lf 647185)) (node (lf 35737416605713) (lf 8486340043499488362550) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216432660) (lf 9150621005030519259220) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260681) (lf 6125039690877872898070) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 8486403079600620503068) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 102260353269818) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806339) (lf 139653681234026) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 7010528447911373914144) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732817) (lf 94563771875372) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505150469) (lf 1026937269984591936) (lf 55530505150469) (lf 55530505150469)) (node (lf 13282196226605860028488) (lf 891787497708224520) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1080966172666970119) (lf 8781442903887011250214) (lf 1080966172666970119) (lf 1080966172666970119)))) (node (node (node (lf 1409392645) (lf 1053944574500093976) (lf 999917876880851032) (lf 1409392645)) (node (lf 1400875) (lf 954862082821095476) (lf 1400875) (lf 1400875)) (node (lf 13960323274) (lf 8412670172889455689804) (lf 13960323274) (lf 13960323274)) (node (lf 16712130743) (lf 7453340366678639755276) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 1144046255204073496) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 8486403093894271664182) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 16107044950) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7969786155846221561878) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 1026906483659030556) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 9371864826031473524794) (lf 104466155454618) (lf 104466155454618)) (node (lf 55531981545509) (lf 9150666050922397696102) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 101165808025632) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 13423403202) (lf 1144034160575987776) (lf 13423403202) (lf 13423403202)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999)) (node (lf 15301640199) (lf 7969885243834116915238) (lf 15301640199) (lf 15301640199)))) (node (node (node (lf 581639) (lf 13422362648) (lf 8781541996272953114686) (lf 581639)) (node (lf 128655344099490) (lf 119858847760436) (lf 128655344099490) (lf 128655344099490)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 69826975227999) (lf 7674521155976508391444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7748434236364146507923) (lf 8486313007608072929308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 8855392018564662329398) (lf 29140413874196) (lf 29140413874196)) (node (lf 14564360392) (lf 1144050653250650198) (lf 14564360392) (lf 14564360392)) (node (lf 3178785) (lf 82470351962134) (lf 3178785) (lf 3178785))) (node (node (lf 981886983818403986) (lf 9150611967044938924060) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732696719070832541742) (lf 9150566947541339553850) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309929) (lf 8191264183819008819232) (lf 3309929) (lf 3309929))) (node (node (lf 10773348927599370608674) (lf 136350985551916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 1144042956669141056) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735787) (lf 6493929530858903093260) (lf 140203907735787) (lf 140203907735787)) (node (lf 900805692213133336) (lf 8191210146121038413866) (lf 900805692213133336) (lf 900805692213133336)))) (node (node (node (lf 80999653353768227677749252) (lf 1080980466318344216) (lf 114356189265988) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 9371972909123995729972) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 1144030862041071700) (lf 6107619411) (lf 6107619411)) (node (lf 2089209) (lf 720657311219318804) (lf 2089209) (lf 2089209))) (node (node (lf 99516339626117) (lf 7527109337371195686940) (lf 99516339626117) (lf 99516339626117)) (node (lf 531458844581576726) (lf 136351656640566) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122060489244826) (lf 9150639022727563657306) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 936849887898239002) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575436) (lf 9150395803058917769260) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 9150666026733141884986) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 828753600028393480) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1116987273641295879) (lf 936849888569327652) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792520) (lf 9371900862525073948744) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175194321) (lf 720652910756888588) (lf 16175194321) (lf 16175194321)) (node (lf 94563771711512) (lf 8191291214212866113584) (lf 94563771711512) (lf 94563771711512))))) (node (node (node (node (lf 1204357) (lf 1026920777309929496) (lf 972886383511928902) (lf 1204357)) (node (lf 11879637129) (lf 900818887292551220) (lf 11879637129) (lf 11879637129)) (node (lf 1053962173263995074) (lf 9371972920119112007752) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523817079) (lf 7453277316283856453644) (lf 8523817079) (lf 8523817079))) (node (node (lf 385031) (lf 1053967664244621336) (lf 1071978764487688286) (lf 385031)) (node (lf 11216124826914795126800) (lf 918834384642506806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551708308) (lf 9371999948313946046548) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195149) (lf 8191075027137100775446) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 8412634117704157593628) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 1080966172667019322) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 8634112179761805312100) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 828759099197227040) (lf 3342661) (lf 3342661))) (node (node (lf 1297071879269580816) (lf 1144008871808335916) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 97926681115941660810297348) (lf 1117009263874179136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 60480320978986) (lf 7674737322161552801800) (lf 60480320978986) (lf 60480320978986)) (node (lf 524299) (lf 909828290939273254) (lf 524299) (lf 524299)))) (node (node (node (lf 4630683653) (lf 116553870213144) (lf 1071978769453793374) (lf 4630683653)) (node (lf 58827831861283) (lf 8634031088580233429044) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758972044) (lf 9371900864724097204300) (lf 13758972044) (lf 13758972044)) (node (lf 1144050661371723958) (lf 972854491232108556) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3422724115) (lf 7822194192156302082076) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 9371846809433940754486) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 1053967664244621398) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 909828289865531414) (lf 3162391) (lf 3162391))) (node (node (lf 10404368996933625331722) (lf 1144000075715493916) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 8486457139288823463994) (lf 1564735) (lf 1564735)) (node (lf 55531914428452) (lf 9372063010803357253738) (lf 55531914428452) (lf 55531914428452)) (node (lf 3342673) (lf 7969849211738563002400) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 981879282807259180) (lf 15235080355) (lf 15235080355)) (node (lf 15436669122) (lf 16107044928) (lf 15436669122) (lf 15436669122)) (node (lf 62129856929839) (lf 7010429357724455305228) (lf 62129856929839) (lf 62129856929839)) (node (lf 15704342539) (lf 972868785957175334) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 9740205138888510980100) (lf 1117002666804314136) (lf 8191291221909447508030) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 9150566944242804670516) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826907979838) (lf 828747003763834900) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 46732801122323) (lf 6863008536317934354460) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 1026920777310191670) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006204616) (lf 131956025983066) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326241) (lf 8191327228716233981974) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 8855491083462813499420) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 131953878499386) (lf 17114325175) (lf 17114325175)) (node (lf 4353927054535982596134) (lf 828747002958528520) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 3309935) (lf 972865487422292000) (lf 3309935) (lf 3309935))) (node (node (lf 11611185315) (lf 9150611975841031946284) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 112163608428616) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654084813034) (lf 675616916899020812) (lf 139654084813034) (lf 139654084813034)) (node (lf 10469212184) (lf 8191327239711350259754) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 95118293049477) (lf 704536) (lf 8191264204709729747014) (lf 95118293049477)) (node (lf 3288719399) (lf 8855491096656953032756) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 126458065109076) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 101165002424340) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 8855274910680699322396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 8855464076158700388406) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 9372063002007264231514) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 828752502127362080) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 7822239236948668891180) (lf 1319063) (lf 1319063)) (node (lf 14161600707) (lf 109956934729792) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 7969786148149640167432) (lf 57731273498697) (lf 57731273498697)) (node (lf 900818886352863243) (lf 1071957877390688292) (lf 900818886352863243) (lf 900818886352863243))) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1053952271081717832) (lf 1663051) (lf 1663051)) (node (lf 132507124760752) (lf 828752500785184780) (lf 132507124760752) (lf 132507124760752)) (node (lf 1144008871808172056) (lf 1071953475720249392) (lf 1144008871808172056) (lf 1144008871808172056)))))) (node (node (node (node (node (lf 155653) (lf 12080021528) (lf 999903583229689918) (lf 155653)) (node (lf 10847144912193109417990) (lf 9150422829054728552500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 9150566955237920948296) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7453232280287582666764) (lf 811059) (lf 811059))) (node (node (lf 112160656171140) (lf 139646433148952) (lf 999907975907491910) (lf 112160656171140)) (node (lf 7449468971) (lf 9372062981116543303732) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 101165002719252) (lf 3293443) (lf 3293443))) (node (node (lf 954862087519248516) (lf 1026906483658850332) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 100617327796375) (lf 9371981917422762115126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1576329145188302926) (lf 139653278580836) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3277107) (lf 747685503637438496) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 837764092986343468) (lf 1826971) (lf 1826971)) (node (lf 55530505150531) (lf 1144024264971190336) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 936849886690279432) (lf 62129454227529) (lf 62129454227529)) (node (lf 1144013269854748679) (lf 855774096133701668) (lf 1144013269854748679) (lf 1144013269854748679)))) (node (node (node (lf 1597603) (lf 1144014369366392856) (lf 972888582535184458) (lf 1597603)) (node (lf 12416589961) (lf 9150485879449511854132) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 8855491107652069310536) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 909828289194442764) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1080990361923141656) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1035927976698970166) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1035947767908483158) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 8412670146501176623132) (lf 48930482233365) (lf 48930482233365)) (node (lf 34088820293658) (lf 8486403096093294919738) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 8781442900588476366880) (lf 3293511) (lf 3293511))) (node (node (lf 3422855203) (lf 9371846803936382615596) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 131948912230464) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962027) (lf 936823496263729160) (lf 131407411962027) (lf 131407411962027)) (node (lf 14227767307) (lf 1071957877524906022) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 10000375941) (lf 128649974513688) (lf 999903577189679166) (lf 10000375941)) (node (lf 129204227498147) (lf 12080300084) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1117004865827684428) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 7969903243938975268876) (lf 8121139288) (lf 8121139288))) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 9371864823832450269238) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1117019159478976598) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 1071957876451164182) (lf 3326231) (lf 3326231))) (node (node (lf 14698127515) (lf 128653330300956) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 12482953274) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369781412) (lf 5903624711100845686792) (lf 15369781412) (lf 15369781412)) (node (lf 3162463) (lf 936836688792551456) (lf 3162463) (lf 3162463))) (node (node (lf 55528357404707) (lf 8412697176895033917484) (lf 55528357404707) (lf 55528357404707)) (node (lf 40136939708425) (lf 1080989262411497536) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 7969660049559096819724) (lf 69826438324271) (lf 69826438324271)) (node (lf 17046683659) (lf 855785095679164458) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 106507) (lf 1035940071326973976) (lf 999903577860980798) (lf 106507)) (node (lf 26391299260428) (lf 131953475846196) (lf 26391299260428) (lf 26391299260428)) (node (lf 131955422757064) (lf 9371981929517390020684) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114718399) (lf 7010483405318030360596) (lf 17114718399) (lf 17114718399))) (node (node (lf 46732801187861) (lf 8412535038512355262492) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 119858981978166) (lf 99517749035156) (lf 99517749035156)) (node (lf 51683154083866) (lf 8855464095949909688410) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326245) (lf 828750302701420570) (lf 3326245) (lf 3326245))) (node (node (lf 17594132365324) (lf 9372062967922403770396) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 9150611983537613340730) (lf 4362584096) (lf 4362584096)) (node (lf 135805726941351) (lf 7305631303900850290696) (lf 135805726941351) (lf 135805726941351)) (node (lf 196619) (lf 7010510435711887654948) (lf 196619) (lf 196619))) (node (node (lf 12148121765) (lf 9150638997438796218412) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 954873077937373256) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 7453178237092054122508) (lf 62129856913457) (lf 62129856913457)) (node (lf 1116978477548142616) (lf 972878686393663536) (lf 1116978477548142616) (lf 1116978477548142616))))) (node (node (node (node (lf 155659) (lf 1116991671687872536) (lf 111063023042628) (lf 155659)) (node (lf 15503646887) (lf 12080119860) (lf 15503646887) (lf 15503646887)) (node (lf 120410282221763) (lf 131954818023496) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 7305676342096147333132) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 15301640216) (lf 972888577166475338) (lf 139275)) (node (lf 1450033) (lf 837769592020877366) (lf 1450033) (lf 1450033)) (node (lf 48384216547396) (lf 9371972926716181774420) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 6272586621870053474326) (lf 3178761) (lf 3178761))) (node (node (lf 10256777027746147745798) (lf 7822320292945868685340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925142) (lf 900822184887844922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 139653412798566) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 8191102054232423186464) (lf 3277119) (lf 3277119))) (node (node (lf 999903581619568790) (lf 9371783753541599313964) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042054213) (lf 1144026463994478656) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 1071957875511640072) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 12214255627) (lf 972867686445547556) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 1409359877) (lf 12482723864) (lf 999913478834339920) (lf 1409359877)) (node (lf 101166211170440) (lf 112162266251316) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336164282380) (lf 9372062992111659581512) (lf 42336164282380) (lf 42336164282380)) (node (lf 7986667575) (lf 101164465848332) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1117021358502264856) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 900819986804178998) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773126) (lf 15301640278) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3293455) (lf 8781415873493153955862) (lf 3293455) (lf 3293455))) (node (node (lf 396330512580509704) (lf 9150539909450900865052) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 105015911211163) (lf 7822338323837052616762) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 936849888300892192) (lf 3244363) (lf 3244363))) (node (node (lf 3615787041520735256611) (lf 116559775957036) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 98531217821735768226848774) (lf 1026940568519524416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857656139946) (lf 5682263784414951669772) (lf 130857656139946) (lf 130857656139946)) (node (lf 139646433148939) (lf 8191210143922015158310) (lf 139646433148939) (lf 139646433148939)))) (node (node (node (lf 73735) (lf 918844280247222296) (lf 7969885257028256448574) (lf 73735)) (node (lf 128654404575394) (lf 1080962874132316212) (lf 128654404575394) (lf 128654404575394)) (node (lf 6375989319) (lf 125358016593996) (lf 6375989319) (lf 6375989319)) (node (lf 16711884985) (lf 972854492306014220) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161207443) (lf 810733700605444124) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 8412670160794827784246) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601361141784) (lf 1144042956669141078) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 12550627475) (lf 8486529180390187106332) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 1144016568389910586) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178857) (lf 8191246169420499304480) (lf 3178857) (lf 3178857))) (node (node (lf 55528357404677) (lf 126455380754476) (lf 55528357404677) (lf 55528357404677)) (node (lf 57730333745223) (lf 1117019159478976576) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361578709332299202606) (lf 5903633720499123699724) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 774704900767711256) (lf 1071957877793341482) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 1155085) (lf 14227767320) (lf 972886377069330500) (lf 1155085)) (node (lf 97318390243469) (lf 8634103146174271488052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 14227783764) (lf 5839167571) (lf 5839167571)) (node (lf 140204310257855) (lf 7674566191972782178324) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339626131) (lf 9150404801462079504412) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 9150621008329054142554) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 765696603612069914) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 98967589650476) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 720650714149552136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 11543085067) (lf 7010555471708161441828) (lf 11543085067) (lf 11543085067))) (node (node (lf 15369412773) (lf 7379517383576880857140) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013001) (lf 8634031099575349706824) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129789796400) (lf 6125039685380314759180) (lf 62129789796400) (lf 62129789796400)) (node (lf 837764092583575576) (lf 972874282441408560) (lf 837764092583575576) (lf 837764092583575576))))) (node (node (node (node (lf 548883) (lf 954863182198259736) (lf 12348883012) (lf 548883)) (node (lf 12416508069) (lf 1116991671687970868) (lf 12416508069) (lf 12416508069)) (node (lf 119860459299010) (lf 8634103157169387765832) (lf 119860459299010) (lf 119860459299010)) (node (lf 1728691) (lf 8781415867995595816972) (lf 1728691) (lf 1728691))) (node (node (lf 90119) (lf 16643981336) (lf 8781650092559614853200) (lf 90119)) (node (lf 62126769446957) (lf 8855274924974350483510) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 9371981933915436531796) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 828750302432985110) (lf 3293449) (lf 3293449))) (node (node (lf 12215050386) (lf 9150485866255372320796) (lf 12215050386) (lf 12215050386)) (node (lf 12416639157) (lf 12482773050) (lf 12416639157) (lf 12416639157)) (node (lf 6778806307) (lf 136355548954736) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 7969759139746015428640) (lf 3195205) (lf 3195205))) (node (node (lf 35736342700049) (lf 11543248940) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021381) (lf 1035944469373550656) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 936823494653018120) (lf 1925227) (lf 1925227)) (node (lf 1080966172666970123) (lf 855785095410728998) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 2483134469) (lf 1080966172666970136) (lf 118759604682840) (lf 2483134469)) (node (lf 58826892337187) (lf 116560312827956) (lf 58826892337187) (lf 58826892337187)) (node (lf 114362968260748) (lf 8486457149184428113996) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114783975) (lf 8191210129628363997196) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 1144050653250650136) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 8633977046484216512566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106603593) (lf 16643981398) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 855785094336987158) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 1053928081825906716) (lf 50029725442067) (lf 50029725442067)) (node (lf 104466155389082) (lf 954865381355978810) (lf 104466155389082) (lf 104466155389082)) (node (lf 57731139018789) (lf 9372026979807314968678) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 1071957877122252832) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 8855392013067104190508) (lf 15235063971) (lf 15235063971)) (node (lf 126457260597442) (lf 15301640256) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129856929895) (lf 6272559594774731063308) (lf 62129856929895) (lf 62129856929895)) (node (lf 15301640203) (lf 8191246172719034187814) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1122313) (lf 1026930672914726936) (lf 7969903271426765963326) (lf 1122313)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 8486529206778466173004) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438225983) (lf 7969669061156398088212) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 8633886960198017777692) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 9150539923744552026166) (lf 3557064724) (lf 3557064724)) (node (lf 16644776148) (lf 125358956118106) (lf 16644776148) (lf 16644776148)) (node (lf 3211553) (lf 8191246163922941165590) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 9371972895929856196636) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 125356808634426) (lf 12819325111) (lf 12819325111)) (node (lf 65428391780423) (lf 7674521149379438624776) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342697) (lf 8191291205416773091360) (lf 3342697) (lf 3342697))) (node (node (lf 10773348923200854310916) (lf 139649520484396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1117024657037197376) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485287) (lf 7010438364923710062604) (lf 140203773485287) (lf 140203773485287)) (node (lf 918820090991050776) (lf 855777394668585002) (lf 918820090991050776) (lf 918820090991050776)))) (node (node (node (lf 81000833945388945089052676) (lf 1117009263874179096) (lf 999917870841004100) (lf 81000833945388945089052676)) (node (lf 95119165653132) (lf 8855473082258443518004) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107586627) (lf 119860995244116) (lf 6107586627) (lf 6107586627)) (node (lf 2089201) (lf 828753600833699860) (lf 2089201) (lf 2089201))) (node (node (lf 117108525670533) (lf 837755298369716252) (lf 117108525670533) (lf 117108525670533)) (node (lf 531454995955236886) (lf 139650191573046) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122060489179290) (lf 9371999951612480929882) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 972878684917268506) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 9371756731943835041836) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570650179) (lf 9372026955618059157562) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 7969741112153366380552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1144008871808172043) (lf 972878685588357156) (lf 1144008871808172043) (lf 1144008871808172043))) (node (node (lf 125905692565637) (lf 8412535051706494795828) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746303624) (lf 13422477384) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194289) (lf 7969714092754625363980) (lf 16175194289) (lf 16175194289)) (node (lf 11543085080) (lf 972874283515314224) (lf 11543085080) (lf 11543085080))))) (node (node (node (node (lf 1335429) (lf 1035927976698888216) (lf 999907981276201030) (lf 1335429)) (node (lf 12416508041) (lf 109963242962996) (lf 12416508041) (lf 12416508041)) (node (lf 128657491845314) (lf 8634112164368642523208) (lf 128657491845314) (lf 128657491845314)) (node (lf 8121147495) (lf 7674638245168773726220) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 1080989262411497496) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 954863182198341686) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295908500) (lf 9150666041026793046100) (lf 14295908500) (lf 14295908500)) (node (lf 3244301) (lf 720658410730946582) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 8633995046589074866204) (lf 18143619768329) (lf 18143619768329)) (node (lf 136351858475188) (lf 1116994970222854202) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369789635) (lf 8855473108646722584676) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7010555469509138186272) (lf 3162439) (lf 3162439))) (node (node (lf 1319068) (lf 7822320301741961707564) (lf 1319068) (lf 1319068)) (node (lf 97926681115943860034904068) (lf 1144030862041055296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 60480320782378) (lf 7969885227341442498568) (lf 60480320782378) (lf 60480320782378)) (node (lf 954873077803057159) (lf 936849888703545382) (lf 954873077803057159) (lf 954873077803057159)))) (node (node (node (lf 4630814725) (lf 5771886616) (lf 130854232637544) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8855392017465150701620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13960323212) (lf 981896874993303628) (lf 13960323212) (lf 13960323212)) (node (lf 2039929) (lf 76972793823244) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 94568469331996) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 7822338321638029361206) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 1117018059967332438) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 936849887629803542) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426366930954) (lf 119857237147676) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356244535) (lf 8855392020763685584954) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383196708) (lf 9372063014101892137072) (lf 57181383196708) (lf 57181383196708)) (node (lf 3178841) (lf 8191210140623480274976) (lf 3178841) (lf 3178841))) (node (node (lf 12013887651) (lf 11543429164) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 16643981376) (lf 1646665) (lf 1646665)) (node (lf 69826572574823) (lf 666609715228344332) (lf 69826572574823) (lf 69826572574823)) (node (lf 16107044875) (lf 999890383721447462) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 9740205143286557491204) (lf 1144024264971190296) (lf 936853183077679166) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 9371927873127721943092) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 9371972922318135263308) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 572022031244836926) (lf 7010456383720266088468) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 29139004497941) (lf 819740898383806492) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1035927976699150390) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 136354072559706) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 972859989864153110) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044470) (lf 136351925076026) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143526599) (lf 7969687068957837836296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342703) (lf 999887085186564128) (lf 3342703) (lf 3342703))) (node (node (lf 12148056227) (lf 9371972904725949218860) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 8412634141893413404744) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654084813030) (lf 8781325796003048243212) (lf 139654084813030) (lf 139654084813030)) (node (lf 1026906483658555416) (lf 855785096081817648) (lf 1026906483658555416) (lf 1026906483658555416)))) (node (node (node (lf 112710479093893) (lf 125351037157400) (lf 7969930297422576746566) (lf 112710479093893)) (node (lf 4228259887) (lf 9150639001836842729524) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 128657088397396) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 9150422815860589019164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 9150611981338590085174) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 126459138850916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 7969732118148251156512) (lf 3178801) (lf 3178801))) (node (node (lf 1564833) (lf 100067101294636) (lf 1564833) (lf 1564833)) (node (lf 15235342531) (lf 13422362688) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 855785093397463048) (lf 66528037642343) (lf 66528037642343)) (node (lf 12080021511) (lf 855774093717782564) (lf 12080021511) (lf 12080021511))) (node (node (lf 30239724199971) (lf 7379535397975390371892) (lf 30239724199971) (lf 30239724199971)) (node (lf 50033081294923) (lf 1080973869248593992) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947)) (node (lf 900818886352863256) (lf 104465953226814) (lf 900818886352863256) (lf 900818886352863256)))))) (node (node (node (node (node (lf 286725) (lf 1026919677798285336) (lf 104465953521726) (lf 286725)) (node (lf 88859811120685952352403462) (lf 9371783757939645825076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 125357748158536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 8191102043237306908684) (lf 679987) (lf 679987))) (node (node (lf 112161729912964) (lf 14630469656) (lf 8781650087062056714310) (lf 112161729912964)) (node (lf 4228243495) (lf 7379535399074901999670) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 8634103163766457532500) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 891794097059708948) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1080949679992602652) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9150639002936354357302) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576329145188270158) (lf 128658296356966) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3162431) (lf 7305658338692754096160) (lf 3162431) (lf 3162431))) (node (node (lf 1564823) (lf 837764094462738476) (lf 1564823) (lf 1564823)) (node (lf 55531042021443) (lf 954875276826345536) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 972878683709308936) (lf 66527500738633) (lf 66527500738633)) (node (lf 1144013269854748683) (lf 8781505953182282924068) (lf 1144013269854748683) (lf 1144013269854748683)))) (node (node (node (lf 106663500726404) (lf 102258876825624) (lf 999910180299456586) (lf 106663500726404)) (node (lf 828759099600830600) (lf 9371846808334429126708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 9371999941716876279880) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 936849886958714892) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 1117019159478976536) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1116992771199598646) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1080983764853276758) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 8486457122796149047324) (lf 48929945329673) (lf 48929945329673)) (node (lf 34088820228122) (lf 8633977048683239768122) (lf 34088820228122) (lf 34088820228122)) (node (lf 15772442819) (lf 9371999957110039068772) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 855785095008075808) (lf 3342663) (lf 3342663))) (node (node (lf 6644080675) (lf 112161729380396) (lf 6644080675) (lf 6644080675)) (node (lf 98530627489893313900199942) (lf 136347495612480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 8191327221019652587528) (lf 131407411765419) (lf 131407411765419)) (node (lf 704523) (lf 855775193229410342) (lf 704523) (lf 704523)))) (node (node (node (lf 11074117765) (lf 131948912050200) (lf 104460584517694) (lf 11074117765)) (node (lf 129205167038635) (lf 1026919677798563892) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 1144026463994560588) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 8191264172823892541452) (lf 8121024600) (lf 8121024600))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 954863182332723254) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1144040757645852758) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 7305766419586253045782) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 131951865233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956079) (lf 1026922976333447226) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876132) (lf 828743704423596040) (lf 1876132) (lf 1876132)) (node (lf 3277151) (lf 972865486348386336) (lf 3277151) (lf 3277151))) (node (node (lf 55528894275619) (lf 8486484153190006341676) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 1117018059967332416) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 8191020978444014092300) (lf 69826438291535) (lf 69826438291535)) (node (lf 1080989262411497483) (lf 936849888971980842) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 221195) (lf 1080976068271767576) (lf 8781650082664010203198) (lf 221195)) (node (lf 97318390292645) (lf 136351522422836) (lf 97318390292645) (lf 97318390292645)) (node (lf 16107839692) (lf 9150639015030982262860) (lf 16107839692) (lf 16107839692)) (node (lf 17114587327) (lf 720657308803399700) (lf 17114587327) (lf 17114587327))) (node (node (lf 46732801122309) (lf 8486322014807327686684) (lf 46732801122309) (lf 46732801122309)) (node (lf 101167217803412) (lf 8412697182392592056374) (lf 101167217803412) (lf 101167217803412)) (node (lf 51683154018330) (lf 9150612001129799385178) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 7379508371979579588652) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738289045536) (lf 9371972912422530613306) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407143297191) (lf 7674566185375712411656) (lf 131407143297191) (lf 131407143297191)) (node (lf 10469212171) (lf 828755800930730020) (lf 10469212171) (lf 10469212171))) (node (node (lf 11611185285) (lf 9150666019036560490540) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013063) (lf 116561655005256) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856716849) (lf 8191048000041778364428) (lf 62129856716849) (lf 62129856716849)) (node (lf 1144000075715018776) (lf 101166881767472) (lf 1144000075715018776) (lf 1144000075715018776))))) (node (node (node (node (lf 286731) (lf 837769590141796376) (lf 114361557975108) (lf 286731)) (node (lf 127005875298467) (lf 1026919677798383668) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 136352864600136) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 139271) (lf 15435874328) (lf 8191327260602071187536) (lf 139271)) (node (lf 35737416622125) (lf 102266795671606) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547348) (lf 8634112170965712289876) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 828747003898052630) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238889312262) (lf 109961632350236) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 918836583665762362) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 131957099724906) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 747685506053357600) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 900814488306450476) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 116554004594752) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004680) (lf 7969849198544423469064) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 102260353220619) (lf 828755801064947750) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 2483101701) (lf 1026922976333217816) (lf 114361558171728) (lf 2483101701)) (node (lf 101166882275464) (lf 8633995059783214399540) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633050636) (lf 954875276960628812) (lf 43985633050636) (lf 43985633050636)) (node (lf 17114800375) (lf 855760899578249228) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 1144042956669141016) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (node (lf 4353827965996922093590) (lf 15435874390) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3326223) (lf 828759098526138390) (lf 3326223) (lf 3326223))) (node (node (lf 396334361072549896) (lf 9371900838335818137628) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 102816351084699) (lf 112162668904506) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139264581) (lf 8855491124144743727206) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293515) (lf 972878685319921696) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1080983764853276736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857655943338) (lf 5903624713299868942348) (lf 130857655943338) (lf 130857655943338)) (node (lf 14630469643) (lf 855775195645329446) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 188423) (lf 954873077803057176) (lf 8191246185913173721150) (lf 188423)) (node (lf 128655344107691) (lf 1116991671688151092) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449731143) (lf 128656551526476) (lf 7449731143) (lf 7449731143)) (node (lf 136905708208312) (lf 8781650055176219508748) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 8486457137089800208438) (lf 3557179428) (lf 3557179428)) (node (lf 136903762026697) (lf 1117024657037197398) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 855766399552307222) (lf 3293467) (lf 3293467))) (node (node (lf 14698373275) (lf 8634103132980131954716) (lf 14698373275) (lf 14698373275)) (node (lf 11732417495893935570990) (lf 8412697184591615311930) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211625) (lf 891800694129475616) (lf 3211625) (lf 3211625))) (node (node (lf 55528894275589) (lf 128654404042796) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964745) (lf 1144040757645852736) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 6051207673089068548108) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 819740897712504856) (lf 855777392252665898) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 42333143932933) (lf 1026937269984591896) (lf 108858631045188) (lf 42333143932933)) (node (lf 96768634470564) (lf 8855464075059188760628) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 1035944469373567060) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 7969714097152671875092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 9371765730346996776988) (lf 117108525670547) (lf 117108525670547)) (node (lf 279253416822489110) (lf 128655075131446) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 120410684874907) (lf 9371981937213971415130) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 765696606027989018) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 8486313016404165951532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 9371981919621785370682) (lf 5033730115) (lf 5033730115)) (node (lf 1071983720075411622) (lf 828752500516749320) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1026915279751708683) (lf 792723701350400036) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 15369281669) (lf 7527091336166825705524) (lf 15369281669) (lf 15369281669)) (node (lf 118761216090310) (lf 8855392028460266979400) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129789599792) (lf 828750301761896460) (lf 62129789599792) (lf 62129789599792)) (node (lf 94562295316504) (lf 8781541988576371720240) (lf 94562295316504) (lf 94562295316504))))) (node (node (node (node (lf 548899) (lf 100061329932312) (lf 130854232637508) (lf 548899)) (node (lf 11208532105) (lf 1144013269854847028) (lf 11208532105) (lf 11208532105)) (node (lf 128656552321218) (lf 8855464086054305038408) (lf 128656552321218) (lf 128656552321218)) (node (lf 135255098540210) (lf 828759097855049740) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 385035) (lf 17046683672) (lf 999917871512141912) (lf 385035)) (node (lf 62126769446929) (lf 9150422830154240180278) (lf 62126769446929) (lf 62126769446929)) (node (lf 14497259730) (lf 8855491114249139077204) (lf 14497259730) (lf 14497259730)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 9371846795140289593372) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297269) (lf 1026922976333267002) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181492323) (lf 139654083887216) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 765699904562872352) (lf 3227973) (lf 3227973))) (node (node (lf 10625612834976674545680) (lf 1035922479140831276) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 97926090784102505085681668) (lf 1053958868151468096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 972852292208853000) (lf 61030076604459) (lf 61030076604459)) (node (lf 1144016568389681163) (lf 101166210383910) (lf 1144016568389681163) (lf 1144016568389681163)))) (node (node (node (lf 4630618117) (lf 1116994970222805016) (lf 1071975470918910040) (lf 4630618117)) (node (lf 58827831877675) (lf 8412670159695316156468) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260748) (lf 8634031101774372962380) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114783927) (lf 855760901994168332) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 17046683734) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 101165136642070) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 1080949679992782876) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 116560715481146) (lf 102816283967642) (lf 102816283967642)) (node (lf 57181383442500) (lf 9372063008604333998182) (lf 57181383442500) (lf 57181383442500)) (node (lf 3244369) (lf 7305766425083811184672) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 126457260597442) (lf 15435874368) (lf 126457260597442) (lf 126457260597442)) (node (lf 69826572574827) (lf 6493920523659648335884) (lf 69826572574827) (lf 69826572574827)) (node (lf 15435874311) (lf 7969930279830390702118) (lf 15435874311) (lf 15435874311)))) (node (node (node (lf 9739988966106397196292) (lf 1035937872303685656) (lf 909831585313407038) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 8486484157588052852788) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 8634103159368411021388) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826908110942) (lf 675621314945531924) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 29138736029715) (lf 8855247889082935050268) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973740197) (lf 9371900852629469298742) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006204616) (lf 126458467762266) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244321) (lf 891795196571336726) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 8855473069064303984668) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866551) (lf 126456320278586) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 8781587015776552484896) (lf 3244399) (lf 3244399))) (node (node (lf 10773348927598900822020) (lf 8486529189186280128556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 1144046255204073536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788374758) (lf 7453160222693544607756) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 954848888546885656) (lf 8781505956480817807402) (lf 954848888546885656) (lf 954848888546885656)))) (node (node (node (lf 81000834017446539126980612) (lf 1144030862041055256) (lf 118754235842628) (lf 81000834017446539126980612)) (node (lf 96768634421388) (lf 9150620987438333214772) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 8412697198885266473044) (lf 6107586579) (lf 6107586579)) (node (lf 2040049) (lf 828759098391920660) (lf 2040049) (lf 2040049))) (node (node (lf 117110136348821) (lf 8043618171436002656284) (lf 117110136348821) (lf 117110136348821)) (node (lf 531458844581478422) (lf 8486529194683838267446) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 120410617757850) (lf 9150666044325327929434) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 999900282681540634) (lf 3244331) (lf 3244331))) (node (node (lf 87971467526284) (lf 6863008545114027376684) (lf 87971467526284) (lf 87971467526284)) (node (lf 6644392003) (lf 9372062984415078187066) (lf 6644392003) (lf 6644392003)) (node (lf 62129454243941) (lf 8781415865796572561416) (lf 62129454243941) (lf 62129454243941)) (node (lf 819754091852234763) (lf 999900283352629284) (lf 819754091852234763) (lf 819754091852234763))) (node (node (lf 125906229436549) (lf 8486322028001467220020) (lf 125906229436549) (lf 125906229436549)) (node (lf 972891882211819656) (lf 1026930672914841672) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507191877809) (lf 8191075021639542636556) (lf 132507191877809) (lf 132507191877809)) (node (lf 1026915279751708696) (lf 999895881279586352) (lf 1026915279751708696) (lf 1026915279751708696))))) (node (node (node (node (lf 1597573) (lf 1053942375476805656) (lf 108864000032838) (lf 1597573)) (node (lf 12416589989) (lf 8412616116499787612212) (lf 12416589989) (lf 12416589989)) (node (lf 1679437) (lf 8855473093253559795784) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 792710507210866700) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105863934033926) (lf 1117018059967332376) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16174686381) (lf 100061330014262) (lf 16174686381) (lf 16174686381)) (node (lf 14497259668) (lf 9372026969911710318676) (lf 14497259668) (lf 14497259668)) (node (lf 3260685) (lf 6272631657866327261206) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 8855355975473992138780) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 1144016568389730362) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7674638256163890004000) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 900814489246040108) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 704576) (lf 1630279) (lf 1630279)) (node (lf 58830449360938) (lf 8191246156226359771144) (lf 58830449360938) (lf 58830449360938)) (node (lf 1026930672914726923) (lf 972878685722574886) (lf 1026930672914726923) (lf 1026930672914726923)))) (node (node (node (lf 9463472261) (lf 524312) (lf 891817184522174526) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9150539922645040398388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 13690912844) (lf 5436465227) (lf 5436465227)) (node (lf 66528440295513) (lf 7453376395475658784780) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812127763) (lf 8412490002516081475612) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 112162400469046) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1144039658134208598) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 10404369013426299748362) (lf 8855419025868775440412) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356244527) (lf 9150539925943575281722) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876194) (lf 5460866824533992112136) (lf 1876194) (lf 1876194)) (node (lf 3211609) (lf 855771897110446112) (lf 3211609) (lf 3211609))) (node (node (lf 15235113123) (lf 1116987273641639980) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 17046683712) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856897071) (lf 7305577262904345001996) (lf 62129856897071) (lf 62129856897071)) (node (lf 16643981319) (lf 8781650069469870669862) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 9740205143287027277830) (lf 954875276826345496) (lf 8191327250706466537534) (lf 9740205143287027277830)) (node (lf 26391299309604) (lf 125356405981236) (lf 26391299309604) (lf 26391299309604)) (node (lf 132505178579145) (lf 8634112166567665778764) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114783967) (lf 6125039689778361270292) (lf 17114783967) (lf 17114783967))) (node (node (lf 46731190542357) (lf 7527091322972686172188) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167217918116) (lf 1080963973643943990) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232909840411) (lf 139652607492186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 8781650060673777647638) (lf 3195173) (lf 3195173))) (node (node (lf 17594132414484) (lf 9371999917527620468764) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356162593) (lf 139650460008506) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 6051252706886319079432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 8781650066171335786528) (lf 3252619) (lf 3252619))) (node (node (lf 15369281699) (lf 8855473077860397006892) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 8633995070778330677320) (lf 57730333810761) (lf 57730333810761)) (node (lf 139654017663206) (lf 6272586616372495335436) (lf 139654017663206) (lf 139654017663206)) (node (lf 1035913683047514136) (lf 101166881472560) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 112711552835717) (lf 126450683002904) (lf 936857581124190278) (lf 112711552835717)) (node (lf 7449485359) (lf 9371999930721760002100) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 131955623329876) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 9371783744745506291740) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 128658162139236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 8191093047033168429088) (lf 3211569) (lf 3211569))) (node (node (lf 1826977) (lf 8855256905078282829868) (lf 1826977) (lf 1826977)) (node (lf 14161633475) (lf 1026930672914726976) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 101164197117960) (lf 62129454243913) (lf 62129454243913)) (node (lf 12080021515) (lf 7305766427282834440228) (lf 12080021515) (lf 12080021515))) (node (node (lf 10846928735012479320070) (lf 837768492509249588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060803) (lf 1117002666804428872) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 7453223273088327909388) (lf 974931) (lf 974931)) (node (lf 918833285130780696) (lf 891817192172601406) (lf 918833285130780696) (lf 918833285130780696)))))) (node (node (node (node (node (lf 548869) (lf 1035926877187244056) (lf 1071961177267748926) (lf 548869)) (node (lf 12282290339) (lf 900818886352961588) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 126457259802696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 64877763379250) (lf 828755799320117260) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112161730035853) (lf 1080983764853276696) (lf 8191291228506517274698) (lf 112161730035853)) (node (lf 7449468967) (lf 7527109351664846848054) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 8855464092651374805076) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 7674755343157132083220) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 1116978477548437532) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 9150666024534118629430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587355) (lf 131956831289446) (lf 17114587355) (lf 17114587355)) (node (lf 3211583) (lf 7453232291282698944544) (lf 3211583) (lf 3211583))) (node (node (lf 1826967) (lf 102266124582956) (lf 1826967) (lf 1826967)) (node (lf 46734412161093) (lf 13690830912) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 999900281473581064) (lf 66528037642313) (lf 66528037642313)) (node (lf 837769590141796363) (lf 972867685371641892) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 1089541) (lf 900822184887795736) (lf 111063023288394) (lf 1089541)) (node (lf 101166882275492) (lf 7822338320538517733428) (lf 101166882275492) (lf 101166882275492)) (node (lf 43985633099844) (lf 9150666034429723279432) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798679) (lf 972878683977744396) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 1144040757645852696) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 1144014369366474806) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 1117012562409111638) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 747680008495218710) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 8634031075386093895708) (lf 48930482233353) (lf 48930482233353)) (node (lf 32438948806682) (lf 9150485882748046737466) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772442787) (lf 9150666049822886068324) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 101165807730720) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 139646433148992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 972852293282758664) (lf 129207851638955) (lf 129207851638955)) (node (lf 136347495612423) (lf 7305766428382346068006) (lf 136347495612423) (lf 136347495612423)))) (node (node (node (lf 11074183301) (lf 136347495432216) (lf 1071961172301348926) (lf 11074183301)) (node (lf 129205167022243) (lf 1035926877187522612) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 119860458373196) (lf 6375989323) (lf 6375989323)) (node (lf 16712130777) (lf 909804097522712588) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403111059) (lf 7527082315773431414812) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 8043735279319965663286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691760790363645214744) (lf 1080992560946430038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195163) (lf 7674701301061115166742) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 136349911810076) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 1080966172667199546) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 999887084515262496) (lf 3318163) (lf 3318163))) (node (node (lf 29140078338053) (lf 9150566939844758159404) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874311) (lf 1144039658134208576) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291503) (lf 666609717644263436) (lf 69826438291503) (lf 69826438291503)) (node (lf 1144039658134208523) (lf 972878685991010346) (lf 1144039658134208523) (lf 1144039658134208523)))) (node (node (node (lf 352267) (lf 1117004865827602456) (lf 1071961172301643838) (lf 352267)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107839688) (lf 9150666036628746534988) (lf 16107839688) (lf 16107839688)) (node (lf 140204310388959) (lf 7305631310497920057364) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83417800140907063963435012) (lf 8633895967397272535068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 9150566945342316298294) (lf 1499191) (lf 1499191)) (node (lf 50033282596890) (lf 9371972930014716657754) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211559) (lf 8191075029336124031002) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 7822230229749414133804) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362469408) (lf 8634112156672061128762) (lf 4362469408) (lf 4362469408)) (node (lf 135805189808295) (lf 7969714090555602108424) (lf 135805189808295) (lf 135805189808295)) (node (lf 900814488306286599) (lf 765702103586127908) (lf 900814488306286599) (lf 900814488306286599))) (node (node (lf 15369347237) (lf 9372062976718496792620) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 8412670170690432434248) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454063665) (lf 8781343810401557757964) (lf 62129454063665) (lf 62129454063665)) (node (lf 810742494416699416) (lf 1071957878195994672) (lf 810742494416699416) (lf 810742494416699416))))) (node (node (node (node (lf 548875) (lf 100059853537304) (lf 118759604551748) (lf 548875)) (node (lf 126456052375714) (lf 1035926877187342388) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 139651399532616) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 8191120057635816423436) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 15704342552) (lf 972891875701358672) (lf 385041)) (node (lf 62126769446959) (lf 8412553067204515938358) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734747664404) (lf 8855473099850629562452) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 6051252714582900473878) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238822162438) (lf 8412616103305648078876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 954865381221597242) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 136355146301546) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 8781397864592202580000) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 954857684640202796) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412128261) (lf 14227767360) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860044872) (lf 8191210127429340741640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1026922976333217803) (lf 828759099599880230) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 4630585349) (lf 1035930175722176536) (lf 1071971072872398928) (lf 4630585349)) (node (lf 101166882259080) (lf 8855355988668131672116) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 116561923440716) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 1117024657037197336) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 8412616117599299239990) (lf 3691405331) (lf 3691405331)) (node (lf 4353854987594686316566) (lf 15704342614) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3178773) (lf 7010555464011580047382) (lf 3178773) (lf 3178773))) (node (node (lf 396334361072533512) (lf 10469687324) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 104466155454634) (lf 9150503897146556252218) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731139264549) (lf 9150639029324633423974) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342667) (lf 999900283084193824) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 1117012562409111616) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207784521898) (lf 6051198665889813790732) (lf 129207784521898) (lf 129207784521898)) (node (lf 1026940568519524359) (lf 8781505954281794551846) (lf 1026940568519524359) (lf 1026940568519524359)))) (node (node (node (lf 319495) (lf 109956934729752) (lf 891817186803892286) (lf 319495)) (node (lf 1053944578930204834) (lf 1144013269855027252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449862223) (lf 136353133035596) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 828744804740546580) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 8412526031313100505116) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 8634031089679745056822) (lf 3557179412) (lf 3557179412)) (node (lf 136354006204616) (lf 1144046255204073558) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326235) (lf 972859988790247446) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 8855464061865049227292) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732696719620923899950) (lf 8855419042361449857082) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 65427989127207) (lf 6493929528659879837704) (lf 65427989127207) (lf 65427989127207)) (node (lf 3228009) (lf 8781541979780278698016) (lf 3228009) (lf 3228009))) (node (node (lf 10773132750418740527108) (lf 131952938975276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 1117021358502264896) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090855) (lf 6272568601973985820684) (lf 132507192090855) (lf 132507192090855)) (node (lf 85766202163224) (lf 7969849217236121141290) (lf 85766202163224) (lf 85766202163224)))) (node (node (node (lf 42334217805837) (lf 1035944469373550616) (lf 972891874627551300) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150611980239078457396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 1117009263874195540) (lf 5704933395) (lf 5704933395)) (node (lf 1148553160883421374) (lf 8191075026037589147668) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136283283) (lf 837755296893321244) (lf 117110136283283) (lf 117110136283283)) (node (lf 531458844581576742) (lf 131953610063926) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122060489244874) (lf 8855491117547673960538) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 101165405077530) (lf 3326247) (lf 3326247))) (node (node (lf 87971467575444) (lf 8633886968994110799916) (lf 87971467575444) (lf 87971467575444)) (node (lf 5570601027) (lf 9150639005135377612858) (lf 5570601027) (lf 5570601027)) (node (lf 1108012517094375590) (lf 7969732104954111623176) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1080958476085461003) (lf 855785095276511268) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 99517413499013) (lf 819754093999734836) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211819656) (lf 9150539933640156676168) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129386946608) (lf 7010483400919983849484) (lf 62129386946608) (lf 62129386946608)) (node (lf 954857684640038936) (lf 7969930285327948841008) (lf 954857684640038936) (lf 954857684640038936))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255640) (lf 936857586492899398) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 7822320306140008218676) (lf 12416589991) (lf 12416589991)) (node (lf 128657491853515) (lf 9150611991234194735176) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023543) (lf 7010555458514021908492) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 1035953265466703896) (lf 8781650096957661364312) (lf 647179)) (node (lf 11215908654132681342992) (lf 900819985864589366) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118761551708308) (lf 9150639019429028773972) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178765) (lf 7969714098252183502870) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 7822338307344378200092) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 1035930175722225722) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 139654620758136) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 8781415878990712094752) (lf 3260741) (lf 3260741))) (node (node (lf 1297054836503805968) (lf 1116987273641459756) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681079912863791333380) (lf 1080980466318344256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 60480320979018) (lf 74773770567688) (lf 60480320979018) (lf 60480320979018)) (node (lf 5771886603) (lf 891813892429758502) (lf 5771886603) (lf 5771886603)))) (node (node (node (lf 2483200005) (lf 1144016568389681176) (lf 122058139566174) (lf 2483200005)) (node (lf 32438747488291) (lf 8486457135990288580660) (lf 32438747488291) (lf 32438747488291)) (node (lf 114362968260748) (lf 9150539935839179931724) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781943) (lf 909804095509397516) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 6715389547731715719196) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9150485880549023481910) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 1035953265466703958) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326229) (lf 891813891356016662) (lf 3326229) (lf 3326229))) (node (node (lf 10404224881745549475850) (lf 1116978477548617756) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 855786745484361882) (lf 8412670162993851039802) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57181383442468) (lf 9150666053121420951658) (lf 57181383442468) (lf 57181383442468)) (node (lf 3260753) (lf 7674701306558673305632) (lf 3260753) (lf 3260753))) (node (node (lf 12013854883) (lf 9371900847131911159852) (lf 12013854883) (lf 12013854883)) (node (lf 15436677319) (lf 15704342592) (lf 15436677319) (lf 15436677319)) (node (lf 62129856929871) (lf 828743704692031500) (lf 62129856929871) (lf 62129856929871)) (node (lf 15435874315) (lf 8191327237512327004198) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 79791760533807327459983364) (lf 1080973869248479256) (lf 7969930293024530235454) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 8855419039062914973748) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 8855464088253328293964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826908110910) (lf 5903651739295679725588) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 29139004465171) (lf 9150395794262824747036) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 12214517814) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644776136) (lf 128657491050586) (lf 16644776136) (lf 16644776136)) (node (lf 3277089) (lf 7969930271034297679894) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 128655343566906) (lf 17114325179) (lf 17114325179)) (node (lf 4353927054535982596166) (lf 675614717875765256) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3285391) (lf 8191327234213792120864) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927599370608644) (lf 8855464070661142249516) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 57730333745221) (lf 1144050653250650176) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436268774) (lf 7969669056758351577100) (lf 131957436268774) (lf 131957436268774)) (node (lf 981870486713761816) (lf 972870983906525226) (lf 981870486713761816) (lf 981870486713761816)))) (node (node (node (lf 81000834017453136196747268) (lf 119852807929880) (lf 7674755370644922777670) (lf 81000834017453136196747268)) (node (lf 3288719403) (lf 9371981916323250487348) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 125358553464916) (lf 14698586323) (lf 14698586323)) (node (lf 17047683312) (lf 855785094202769428) (lf 17047683312) (lf 17047683312))) (node (node (lf 117110136283269) (lf 102265050841116) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091763) (lf 8634103147273783115830) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 9372026973210245202010) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7969930273233320935450) (lf 3260715) (lf 3260715))) (node (node (lf 1319067) (lf 819749694476828716) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 954873077803057216) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 828759097586614280) (lf 66527500755045) (lf 66527500755045)) (node (lf 900818886352863239) (lf 101166076461092) (lf 900818886352863239) (lf 900818886352863239))) (node (node (lf 8412526040113556504708) (lf 9150404814656219037748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761216090248) (lf 1035937872303800392) (lf 118761216090248) (lf 118761216090248)) (node (lf 16174948529) (lf 720652913172807692) (lf 16174948529) (lf 16174948529)) (node (lf 1116987273641295896) (lf 8781650074967428808752) (lf 1116987273641295896) (lf 1116987273641295896))))) (node (node (node (node (lf 1335443) (lf 1080963973643681816) (lf 1071965575314260038) (lf 1335443)) (node (lf 11879620745) (lf 8486403092794760036404) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 855785093665898508) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1144039658134208536) (lf 1140957193) (lf 1140957193)) (node (lf 16107577516) (lf 12214337590) (lf 16107577516) (lf 16107577516)) (node (lf 52232775721031) (lf 9372062998708729348180) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 6493992586751244533782) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 9150503880653881835548) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 900822185827434554) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7969786161343779700768) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 125351037157440) (lf 56630687899719) (lf 56630687899719)) (node (lf 495454789460115498) (lf 891787499989942280) (lf 495454789460115498) (lf 495454789460115498)) (node (lf 13690830859) (lf 999900283486847014) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 10000343173) (lf 125351036977176) (lf 936853181466968126) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9371900851529957670964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1035940071327055948) (lf 5436465223) (lf 5436465223)) (node (lf 66528373178456) (lf 8191246158425383026700) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10134659219) (lf 8633850931400998748188) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 1053968763756265558) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079))) (node (node (lf 10537361555) (lf 125354795368476) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956091) (lf 9371900854828492554298) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369781412) (lf 7453115184498247565320) (lf 15369781412) (lf 15369781412)) (node (lf 3277145) (lf 8781505950983259668512) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 1144008871808516140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1035953265466703936) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327)) (node (lf 16643981323) (lf 828759099868315690) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 13490004101) (lf 13690830872) (lf 972881980096708670) (lf 13490004101)) (node (lf 26391299309580) (lf 126455917625396) (lf 26391299309580) (lf 26391299309580)) (node (lf 131955422757064) (lf 8855473095452583051340) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114783935) (lf 6272613642368306118676) (lf 17114783935) (lf 17114783935))) (node (node (lf 29138736029701) (lf 7822239228152575868956) (lf 29138736029701) (lf 29138736029701)) (node (lf 101167217918100) (lf 1116992771199778870) (lf 101167217918100) (lf 101167217918100)) (node (lf 50033349713947) (lf 8486529214475047567450) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 6125039693076896153626) (lf 3227941) (lf 3227941))) (node (node (lf 17594132414476) (lf 9150666010240467468316) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738289045536) (lf 8486529196882861523002) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 828750301493461000) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 1071944679627227168) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 9150620983040286703660) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 828747003226963980) (lf 1974385) (lf 1974385)) (node (lf 1053928081825431576) (lf 891813893100847152) (lf 1053928081825431576) (lf 1053928081825431576)))) (node (node (node (lf 112711552966797) (lf 131948912230424) (lf 8191327255104513048646) (lf 112711552966797)) (node (lf 3154468903) (lf 9150666023434607001652) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 136353669906516) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 972878684514615316) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 954848888547180572) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 8855473083357955145782) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 131956697071716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 828753601639006240) (lf 3244337) (lf 3244337))) (node (node (lf 1269911) (lf 9150404810258172526636) (lf 1269911) (lf 1269911)) (node (lf 15235375299) (lf 1053952271081603136) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 891813890416492552) (lf 66527500755017) (lf 66527500755017)) (node (lf 1026919677798285323) (lf 7969849213937586257956) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 10847144907794593103878) (lf 102266661453876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829040083011) (lf 1144024264971305032) (lf 58829040083011) (lf 58829040083011)) (node (lf 974899) (lf 738667311682322444) (lf 974899) (lf 974899)) (node (lf 954862082686615576) (lf 936853188446388286) (lf 954862082686615576) (lf 954862082686615576)))))))
set_option maxRecDepth 524288 in
private def p38799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e60328138827b019409e43a980a20ea21d3c051074d01c60318070880f01a420343a580a20e921d6c05107590eae02883aa8277019409d4201809e0802102c04f0409080e0278202821f0134087410b809a042a086c04d02191016034840480e7018c039423f80ce08fa204c069081119fe3ae867e8e9f1d743a746df8eba1b7a359c75d0d651d463af91988cf31d7c33c47278ebe1c9a387c70f0eb51d2638787528e8f1c3c3a447418e1e1d0239cc70f0e711c6638787188e8b1d1c3ac473f8e8e1d42370c7470dc10ace3ab82b28e271d5c3a247038eae1cfa36bc7570dad19f63b0867c8dbb1d8438946878ec21b72159c7030565005e34380168d071a0c00b46818d02005a33fc67f002d19f633e80168cf319e400b5143809e450a8e9c0bd0213013408450e7808e439a8e8c37707611bc6378823ca39f18a430351cd824e065a8e5c065016e055409b51c98a4a00928e3c0bf0225471613d80ad06ba0a5a365c067063e1b2c09b518b809e0bac8c5468f8d1e1d7436a81968e1713ec27c870b06a1447e0b5819a8def0f9423346cb847e1bdc365470da2921c263a3870c8dd30a1418f911f06a21ba43ae87088e5f1c3c39751c388ba10c2362c75f0d8945fe03180a304b600cc03846ed802e45fc37651c1816a045408451bf854a181a8dec41f18991bce379823ea377188c32b51198776116a04ec09d0bca446226fc4df0c0d07fe02781fe8d531aa404e51b9809e0bac8a051b788e2430261dc4a9187546d68ad807491df23641a188ee8d6b1d5c35a51b38bca11628d8c35d032946be38d868aa35b1b1c38e51aba30e06628a0d1410139450e13f911e8e531d8439446a380960274351875f0d16016400291208e3f02748a1810a8d4f027435186a70ebe1d74345871f00ae001c1d251a987aa115a8d3c065234d44c61759130a34f02f41759166a34b18ac30351a3805201d28d0c73108b1449e893809c8d5b1ab404e519f813a1a8c3af868b00b14676025811b0215466e8b58734a3331a8c04e5119a2320a6a5d8c65306ba13745d85121a24207fa385c70b013946560259194a32f45ac37f405d809601728cac02d00a9464e025913aa323012c01783db00ad463e1ae829aa263012c8a487470dda07f400880052261452602586930d8245228a0d14104051c2e35487570e1544d600b809d226a19f237cc7470df11c563ae87148e4b1c3c392515ba2b60272352c6a5013944de18f809d226e04da864c09d08b64324351518da2d61a6a8c5c0bd021108ee18f823aa313019c11d51878d7a1b5237bc7570ded461639c870f0d41460e37c87470d3d458e1359162a30308f41fe86f9002e45fe3a38682a2fb11b4261848c8d571aac04e50dd854a0b3a378c6f121ba0a5a8bdc5770c8145e6155834906451ac635887610d1945de1528322a2eb11b43035111a222271a8b9c2a5059945c611e86f3813a44d4379516f8eba1ba28b6c6d522d71d74347516982aa06528b3c04d013a450c08751458de6451414c5165807e018234cc7610d31446e88d8298a2c70114040514f80ce013c0d3914f047a1b9c8b0c7610de545068a086e8a2bf013c8a7515d82ae0274039915b8d461d7c34b5159807a02028abc03d007e05ca344c725013a1a2435651558d4e02728a9c75d0e3d454637687470e45453e0d381fea29b08d45b4514b86e212a41d6514980aa000c08451478d3245163b086fc8e031c0404e46bd8eba1af28a1c6bd22831d7435347018d52435c08446858d0a1c024b6c5bf12d944fe0b591148d731d7c35c513d809a00b4053811b2277015488bc09d222e1a2a896c7570d951b9689686e4a2731d7c37246c78ec21b1a38dc75f0e3544de36391358ec21a92893d1270d5519ee04e86a30cf644ce36881968d7f1afc3ab86eaa263042402a912f8d7244b63af868aa2571b4c894c7610d61449e0fe91258d0a1bb2891c50f0b2d4486376809d0d0a1aaa88fc1a703f9447614b911b813a446637d91178ebe1a8a88ac0430101444e30c8656a22313ec4de510f8c42195a886c4510861442e30c8640837306dc0dc8614a21304d40ae51078c321962882c28b06c1440e15a82dea20306cc01250ff8c4a196287ec47109c543ee08382f0a1f30cc419982c3049543de30a90f5803e008429450f3837a092a0c9c29503260d9a23ac46d08ea0e5400b87110ebe19e2878c40f086143be312834305dd3fae235848a9c7338e412d8feaa1db06c40d78334a1d70cd4874c1af0495439e16c80c301f143961bb8412a1c70ddc20d4c57817e03e2629cc5318ae15d42c08c6098af319c2bb8c5e98a7316462b857b18a543868708da1078e366a870d0db1b460f2c6cc50df85321b9486ec75f0df5434e869864c8e0b1d7c38250db87ba0f146cf50d98e42435e3ab86bea1ab0adc16e41b3836206cc30a50d38c5a1422868c3eb00c1433e0628480a19b18bc32647438ebe1d0a865c0bf01f543263af8730a18f07ac2a250c587ce0eca861c3e70761430620084e0a17f06d412450bd8802166a85dc4fd09d2112432a50b98802139a85bc565214542d630e90b3897a190a858cc7d096a32c2857c61f0c8542b623c847b004942ae32190a98bfe0b32853c2930bdd4296155833b0641428e0da820ea14311c4270509f973a12e45bd509d8526097284dc455189d) (ReplayFast.packedGroup 6 0x189c944535f8d221c841e483a5000e015a9aec5a50b4e15a29adc27922414d663078613037d4d5e1289355857a0cc29a9c36b077e0e929a8c19f269f0a1c0ff534d807a01829a5c01d00464ab685684988e5b1c5439546f9880e17243a2872c8d3b0c7c12b869d026e000c00892ac8d3b1b3489686f90d3a08ec0028070a693137409e52ad84ee4ab29a3c0bd021d4d161bf8614a68713ac87252eda5da17229a0c0470a854cfe2d0933d86fe105299dd33b267a1f6c0708922a67b036c071886ca677201446780dd14694ce60378162a66f186c31f53358b02442a999c3b907e54cc62668494a65f0e2c996c50f0a694cae2fe848ca6530e242c28534a64f1604992c5370bf61902991c6190c7d4c8630084870a714c7e2078438a63b145c29e531b857603bc17153198b6614542cb531780fe09c298ac34306c54c4e14585eaa62335c47ca83c31f2d4c3e0f182e4a41f483c02c530d81ba4ba2985c6290a2a181a984c2ab06924b4a703c25b1c0d4c1e22a85e8a60b0dc489a53038516098a980c5810c814bfe307853ea5230d2494852fd8b62195a97dc1eb0a7d39667308e5902ae36da97cc0e1059d4bde2c092f58c3e1902979c2a325dd4bc615182cea5df036c16752ed8e8a1aaa7b5c1c922e50ff61fd83fd2269385e12c82551c2d37ee6fd82571ed54bae2878536a1f718ac87d52e988d612dc24652e782e64b9606982cea5c7143c11a922788021672772c445244d396e7728e5aa5bb187c1784ee5a5ba398c0ac8dee9cb7396c772518d8052015c8c68758a5c30aac16752df88da123272dce5b02b6378296ec15502ae36e296dc68907494b668c892d7a25e042296ac5bf221d4b4e11a8320837706ec0de8614a5a3013c0cf8678a59f02f438f52cd80d2111c3a852cb850a4552964c19f039d4b1e02192c584ce0212961d00f07aa40a2960c265257f06bc12452bd8082018295dc5850b02307295cc57b0afe15dc60a52b788da138a95ac50f0a714ace1498360a43b48741d242f59b86047c6d442ed85da17fc17a52b189ba1012956c25725594abe02380fea55b01c48c19188a557159410752a9817a04da8eec03923b94a9e0548054a54b122426346b187b212243588056a54702d405e8daa8d631ac407452a18cfa1a3238fc04d0e3d4a7e0d0825923114a7629086370c294a6e226854b074d451e8a38298a5330cac124529780de10b294ac59925270ce4118832ea52308d42da8fd4a51f0af4197528d89fa170432a528b80fe05d2944c50d0c0d4a1e2868536a50b0c6416f410383c60b7207ec103003203f2941c5b50cad49a69348494a5030c54185527f88ee125293ec377076549ee03f8274a4f3180c29c52778c22150a93ac477092d13a627d84e8a4e711dc24d5271867e0c92937c06300ce491a936c1eb05c949ae151834305e149a6307853ca4cf07740125265848a0cd2931c4b5091949862da859aa4bf14642d4525d881e13ba92dc14909e1496630c8642a4af12342fe8642a4ab17ec29a525381e6126a928c51d0a360092927c47709dd493630e8642a49712c4321524981ea0b8a923c29304bd49160718160a48712d4321524183d60b7291fc2450b5548f628c853ea47709141975239854a0c9a91bc06900ce48ca91ac6170c8519ae3358330a467143c2ce523188da139a917c04f0e46454c8929155001a07fa916c06908921d42915c31f06a148a634c871c9c3702ac04f80a91c35489e1b883cf074e48968d78058a447056c038434d84f60d741a65221805e02a41ed8058a43f147c2d4521da35e015a90dc03d010548662fa85d6a42f18540d980250a3607da90ac2eb0211484e0528035084a01d28e4c25503424512893c065009e0a1489350878942043a17cc3e502260be41d850798a4e472283bd0790882112c83b5079a10e10fc83c455b8042030c06283b90ab6158430a51438c4611c4255423f834e09fc18f823f0dea45bc175914285ff0ee41f842f985f20bfc908c37b06f2185289bc067050244da379c06705020c7c379520f8dca07fa8c5c2eb23161afc0fe520d88da13828a8d1510401482e15a82dca4130fa4030520780520f54212920580ae480e8c68072a40317cc14f51ff8a3214f28fec5f5053d47ee2868538a3f3136c09e51f7863e04da8fac2bd066947ce07d810301860b728f8c5db0bb2147c2d751ef86d60e928f6c1ff002a0e9a8a8d151075547ae03880e723d31acc34d466d8cda176a8f3c42500e5479608590d70d01478e1528320a3c30aac19151878942065c8c3810aa1bf09e42a685e321be07fa8efc4a9021d46863a891a0a3bb122407451db863a04da8ecc1b303ed475e2a891d586d60e9a8a2c277228a08f28dac01f01920b7c0fb51a98056469e3478054a347054c8ac46f180ce09540d086f0a333015489791d2a31f0a8c166515d839e1b7c37a430f8236474a183c3070c1a0c3a8a7c203229745441d346f184ee1bc28a0c063236944860279120a1b7013c8a0447581424572239c47308e91b2e14086ca8dd3013c374423b80ce08ea84fc0ab23511d8613d918e8ebf0a148d3475d888e452a3add09f17751d6603191a28eaf09fc8a7475387be436a02cc04b00b10156025805480b7012c02d40578096015a09bc065026d07f602781fc80eb018c03a407780c601da11ec0670479)) (q (ReplayFast.packedGroup 6 0x33ce66e8d17196a51944a4495d99e611b44ae5439990e106c1bf853d190e19d411883f928725214919948118ed521663d89432907335c6879465195d5206669893f1a0232aca32c46d28c951fe2359464a5874b0c6c2547da462334aa3dd233172151ce9198a5c990f321c03f9473028605cc278847f04a2006c07f547380fe51860a4817109e2184ca1bc17b0661321ea1b9461190d51c6930859b28db16cc6494a39947228fc9308a3a990f13c43078c8704620fe463d947128d95186a1b947328c12d1e19f8b46a8f30cfc5b15477a64618fca3ac61d149d51ce64384f10c1e08c41fc947328e2514aa39c3f909e2183c643823128e250e2a30d43709e2321c530947328c22edaa38d46304a15186118947092bb25740719460a7d74fac6115471a8e22d5c19f8d10a8e729842348671195e250ca328d0ea8e3478c5ab5463835e14fa643c4f108fe184c3078331190e518aa37c4b5249951960719262a8c3332c9318d38990f0904118946106ae102c1fc946f18f65194643546fa8c20d5c20583f928de5194a2c546f9286038c1a992f115d951b69198c76a8d7038c97854618cea102c1fc802528c20d4ca34923318ee519e6558ae928ce3402a34cc7b195e343c5769467896a42baa32d4610049518e278824108fe183c1188a6108160fe4919802514ba51860f98542a8bf180c167545d8c02122aa28c5bb221d50de098823107f20534a2f945d286e48e42ce94511669517e1fc823113fe29842ce8603064d517691c8b56a8b7117421d5459a46633fc9308d02a8af08c4a2ac3f92871514e919859d18ee24fca28c603289f038c167543f8a1a50faa26c0e101c61f62a25c53d0a161672a24c0e305a5511e930931914ed167e2df85150b3d511619f8362a887079c2a24c87a466322c9308c86a883079c29f532f8b064cbaa1fc46b279d50f60da8250a8770f942b6543994ba48cc5305437a47223daa1aca35246628e2a19c48d2863181416749f98c32187c4fc53ef950629fc9308a7a8df3112437c469d84f61a728dac0bf23694d7e2bb93d09c2f02ac9af4dfb9c2e37ea965c04f2595473605391cc8a0b1104282522b850248aa8c5c28523154ee622893eea76302dc9dc53a180664ec29c6c3cf27194e4e9d09392a59300b496452bb8aee4aea8f3c0a523cd488e018922289d311c42745207814a481a11dc28104751d8605687608ebb01443ae53df887a4f7a9ddc031277550be2ba9286a38301348e04759813e1d62a16c2b7065d43ce2d190f2a84b5094042542b808a07daa14c417082a008c1be925b049d509e11185f8a84b006c12554238c02139aa10c14909e5507e0a4941d89e2184c19a541b80ca019c91c54198b62166aa0bc5150b3950560e48260a82705249f15411857a0c22a07c0e125d150362c08644a817188c32a46a78d4e0004007921ca81318442b74571823615c2a03c613061950168978056a8070adc198540184aa47129ffc5a50bad4ff61c692b4a7f70e3494b53f98c4e18743118d34a7ef226c432838d10e14fd694385370a1e31729f9c4fb236d4fc62c1857d0b0e34729f7c3c91e854fb69f58c210b6630929f5c5bb0b6a306a9cdc5170ad14e3e42c857b10a943869c790e08ea74e3c6d187531b4d287650e8be701c6243a9c7d39b271d4fa6648838d18c1307e2ba85830b02307a95ccc17257230429f3c19f050a07f29f2c9c9071a26aa9f1c47709e14f862918024a7bf0db420f8404a7bb06d412553db80760f4c2998396a7b3149420685a8a54f00ac95353d7971e12d45dd41ad835a083a9eac24504d9432613d80b10bce43229e9c4b7097a31fa9e8c61b0c814f3e1518606a69f15549a753cd82ce020a9e5c46d09154f262e7856ca78f02b438f53c58c16184c18853c38d2e01ca9e0c4a902154efe14983669e873d0c1ea83db20f94ef624184d0a34f029c8d353bb82b6028403953b98062056407453b78d661b229dac42300e547a601880a123d1358e307849a9ac335846b283bd1ac54e361e3938ca34f046c8d353b38d1601529d8c25b00e93d0e7a19068a75f14043a386c2a75b067c0fe53ab846a42929d4c5bb0686443a9d3c467274b19d426c43cd879a35fc1ec9008879b0f341df8d7ca7470f2c1eb8d90a7274e4c83583e320d94e4e1ec9392a7430f0c1e783cd20e94e7e0d39120a73b0724169539b879a0f3c1e4908ea2bf09fc8af46fd8d0e1bf29cccd9f077e365a9cbcd9b1b2a0f046d3539582924d527a1c3e120d93d067a083c91e854e4e1ed9080a72317fc167538fa71e0f7c1f09080a71f41ec1f1907ca71b0f046c9538b8a2e14fa23ac06508e915c614291308adb15c4304856ca7133ad408d8f26a70f17dc11651e982b647a29c2c4d721014e0e30285ff09554e0630c8654a6ff103c2d4537d80fe10ea9bdc19f26b54de619f9106a6ef0dc420251e980e647a40745375805e015c9b9c39726e31b74346536f8a1a14d29b6c6230cb14dae7518d6f02363bea9b4c6210b7619529b3cd85023a354284cc1151aa1354e6a9811b0242393a6a9ce61022e3a4a087c2050d7e043a6a3cd53022a351a842c67508cd3ef608d8f2e9f77361c75f81171d013ece8418fbb1f66152c7de5083a132420c2a69084a13315442aa9098a6cb0d0c87f4e518236048472841f183e24d8e93b82dca6c3) (q (ReplayFast.packedGroup 6 0x542e0e09509851609b2a83d2f115e154164f989f5266f15dc99b4cc19982495aa81c20b0add53e6a67947f29f154060e08544a8ff0a74a3f54f9a99e5334a6983f929f233f44a18c4d14c20e340719430a9fb181424754f9a9fa3404a7c8c4ea9fb53f446694ffa9b253eaa7ed4fd01c60b4c16781c1054209cc19a806b02624912a7eca5d145653e61c6842b29f24ad2a7dc6430bfa186432290ab091614cc4a954f9838201ac13954f786720d82a7ac1c1059953ce11794f1a43609d2a77c47f029e13c2498c4b5126153b60358274a9d729aca0b8a68a86350c424754e98cea325aa73c38d092153960719256a9c711aca6fc38d0915533ea67814d29bd53861bb8414a9bf13c4a6ec6130661533ea66832b299d535625a8caf246632aaa69c149299f13c41be8414a99b167ca0f8cf399e6533420d837f288151fe0f3826c99e719d42cf94cd0ce6535c6798a3318f631cc63b8c7f19022b24635850f0c3251a6151946788e2181a679c59f299a533c21d806b29ae19cc33a94d528d2534c0c08335054233cca3f846d28ce143c30394db8c321894578547f92763284a3f8cdaa9a70ccc09894d319e61864321924529b312d449754698b3e51a4a6bc2bd06a60cbaa34c67528d15356a6686730cea167ca6b833914ce299452894d51485535e3398675065e0af45058a6714ca27c45288a430c320d0ca5254d589f6441aa69d245128d53460c0832ea99f10bc2fb8270a99b167ca65c14d2839532603e8270a98f125423c84770835531631c8614a987063c44554c188f2106aa5fc67508ba135aa5ec0ed004952ee27d84e0a96b188ca52c4fb0cb1321ea2c90ad190d52668568494a92718c418b864ca90713144454c87990e008420d538189f64e02a2cc01d083551562588494a88f030407c542384d2099c1124c8781f2126a2cfcc870b3e2572973c6270c0d45f6098923898eb526453d4acf8b7e337a2cfc59f190e52948be8acf28b201fc11883f9198e4b9c63a517da2fa2b3c11883f9198e48cc2ce85fb296945f66638acf28b201fc11883f922fa511c973c59d0c06508c09892e6a2fb438c11883f90ce2520ca1c917d2632167428585fb0c06143c57d8d1d0c664fbc33781f906720bba8bed2331a4d2b3ea2a917d159e331c6424acf992a160499a86411932187ca419439159d45f6663945928aa335ca4994bb297a45f499a8898a97b34942c08645098622b2a5dd17d1151524ea2a9483287233f468692f715d95156a2c945519ae524c63d54b786721962a57c18d06c5524e23683f929263442a2ac07f07f219c4a418cf1192e50e458282a328aa0b3aa52cc8704620fe46638673294a52b4a5794b718ee52e61189232a96f18641fc9233296b190ca59c4b5195545f6070917ca96348cc64554af87f248cc68154ad87f248cca55c6751a0152a69198d2a98eb48cc63a54a58ce6529463d54a7826248c2a52d4a31a2218646608642a94719d468754a18c0a0b32a4fc29d04e95276312949b8686195aa4cd23314dd520e03f93ff083618cc010801d06fa0dfca41832d0c29520e07f8172a8e3082c2b654638042007407f5459998e515aa2ad23101a604c40b9544b86fe106aa1cc3552871167e643859f12b932962358ca4a88f48cc671926119cd50e631a866ea847508c2ce53ef8c6615ca524ca4904a1331e20d8a7986fe14f2524c1bd28c5257612889598046106a2cfd439190e516453c8cc704620fe44ac859f12ba292498e9470949332649ab931d191928e62bd864092bb325c9308c9e8b3f08c41fc8c95193a167c98e8c8e92b328e4a1c8c8728b229e4663823107f229244ac944b12ba4c7430c8643096a32fc9abc57b2215498e25f8c08998312d4657495987f22564931931d0c32190c25a859f1981498e67b896108da038c9318cce9493090411883f914924d5c930859d12c6142c30180e329054d5e69c8cf112b64d5c98e8d2ea6af16ec31080e325e22c14918813126ae29f619c865694930fe469b8d3b0b3e4c746984a39990e50e4a2c8a79198e08c41fc8a3907f208c4a1c9459190e29e466393ef149229f498e944694fb2a0430c8643096a292a524c3f90462331c9f78a7d14924962921c17f0615331e66390e304620fe49218c7d0b3616742d885b30a16515463c5243998e438c11883f9248625142cd859d0b6216cc28594551281490e1fc8231198e490c071859d0a16180ca41c2d1283307042a05243998e438c11883f92906490c51d859b0b3a16c42d9850b28aa28da921d4190c2e490c521541987f208c48719499283219bc19c835513e2298c30f83610b36178c32054999422166c2ce85b10b66142ca2a8a0ea90716742cd850b0a2a16c453a94558c6615a2663cc7b1286520c5304a79a8b250e4a2a495994f2325467789591a6e11b49318cc6926712d44994a49896a2922a2ac23107f25154a298c7b1286038c6878cfd1a1a1604a4bd3910c81506611883f928315166a1c8c8728865162a4ac13106615166338823107f2516463d8d1119ae11b4a49c4e109f632baa48c50d0aea14d2a45d48b1929523e1168265045552363178568a91716ec646495992b2038c64a4c1d8b6a16fc60e54898b6a16fc68354878b6a16fc6474cf399e63202a42d0cf0c29520627d9364a1c30a742fc4753a1c21d4aa32c4fb1959) (ReplayFast.packedGroup 6 0xd9c4ad8262956f0fe4535853d0a2e31e2504c3392209249e33a892692b7056c169492787f24f5c03685c11902249c4ad898f17320fe463d8c7703924bac2c28b7708ba2e440e491230b622adc2fc495b87f24f5c03685c119022824493ca3318f6249c4d584b102a6256c64481c925d64ad41eb8c3917dd256e30c864112b6289e63b858517c9256e22e895b06ce0a2c2fc85b1224631da4adc18f10d5249e92c8c7e8b8319d49eb806d0b824914a778927144e25244ad9259097e24324adc3f912b629ac98e8956a48b0524278860f0c2643ac2a14c83857a30c631b830c944f320c51386751775289e92280e327ae320c2e083f9144e19d41fc8d0f25e229ac5788c311a11289e0718d1113a64bc457982bd144d499e23484f0a48b4a7c641cc8301c64f5c03694ef0b82249c92b8cc1896a12fc5f94c83a7ae01b4a7785c1124e102c5338a1b097e4c8c2bf8a5f271607b4933492788ba14f430889269873117421d915907ed30d6308853c98630af46184c338c6e540a618c517271618dc8758beb89da1852493c43b0a7a15143078609008a485a2e0c5c1124e528a55bc43b051601ac13149278b82249ca554a3f95e224c44e84a3581c21f42493c3f9246608c4a6545c18b82249c4a1814909e2184c198817b02de034c6604927924e17041fc8a3529fe52e4a0f4a35927e0524278861329660cc40bd951302dd249e53085c107f22974287859d0462507c46645c1a7ae249c2e08a35147e2adc0e49448956f19d44f14a3f8cea348a51ac0e3198117069eb806d124e0fe42e08a35147e48cc11880e30cea507498181310392491495a82d100d60e2c151843b08ba2ada51fca3501c64bc433a8afa946b0fe445f94aa944f038c16982cf0c061674118825904aa49141b0813106720cda4d8c2d3059e18142ff848f0a6619022e0c3f927ae249c07185c112e64bc49ce897a92e7038c9788ae88b83038c2ef82bd12e648cc891806704620a0ca0e832f273a04c419c924502ba02844c980e3273a274c3b483610b82446a4b9c0e32966495a493c92714c125b60c68366924f249c33a8a6513e224b4857494d831e200a499c96d12e524b625a8a42924f0fe4464ca5d117f48cc2cdc23129ad01b6339806c885318a48bd406d8b36507c0368429125a232445f94d3124522fe1fc892714d62494a7091230b6215b40fc820b11fe246c46f4429a9a64f5c03688bf136230d40378c9929c20fe4642842b08520e242288beb29d2186432184b107d922fea6988be923329ac63c48bf80da4f5c45f48d3808a022245fc3f929c222fc48c83f9126625340e491230b62289c037842911a6098a513c675186d253633a8c88926719d44da49198cea28f245fc8bf123218645358933129a01bc215842908a2289c0e4912304c6233e2d888ce944f190c32084b107ae0fb45f3494d986230cc0e49123059a16c4151856d04162aea499ca6b135a26bc89185b10ada263c0fc820b12f2246e15190ee923330e44db8c8b00de0724891842904c616c4469c451119f0a2c2fc48bf92ce289c51f8a3500de143c89185b10b7e28dc214932908a2285c2fc856d04320fc2036c59b283e4f5c03688cf11a6246c45f891929a6253248cc1c9071a246433a895a923314e430089330915234ea6993d70b36507c03688cf07f2234c48c83f9190625bc33a8950a68b16c4a4e4c838cea247a48cc6751181234ea0f891911a524c60e4918e923324644b7893129f5246648c81c9273a53ec626c4892569234ea0f88ba919f22d4a6983f911a6231c467896f871a48cc215825927f901b62cd93d700da25bc4e6941d189a04c40379244945b0df49a2496f87f225bc6418a2c80db534c036515d8ada08442fc406d80da166c9eb915ca60719d44e8515da2ba5074098924500de038c16981c9189545764d280e3059e4f94a7e406da7ae4574036529f8cea29928aec96b19070fe4515806f0852114429e8545267e070498185f894d714542df859680db0fe4a39831d14ba28ac1c69123050610ac9fe806f00da06848ae929e8b374f5ca698a6b0b3631ec11883f9246650a4491459b94d64f5ca698231282e320c9ee823129c20fe42cd541787f208c4a698a6b2869320e4d88c352a2232122cdd233282e166c64185b10ad931d631b941094d74f5ca69942527ba08c4a7083f90cea31d4535945712b63194691814902e60e3427880d308d2123aa2bd2330b3a166c4a8850b0a2a16c40a494571a3929ae63a93d729a650949ee8231295a53540a4817314d6544e0699256a9ab5354a7d54ada9c20fe4a5688d3029205cc2788a6b01a653ae234848ca95b166c2ce92330b62142c46794eb0292515e2b9860b09e131d69eb94570cea534c11894e107f231d4a5689e318ca544469154ad846252b263acc75145a48cc2cd859d29d616c4285948caa230724a87c06f04c1515ea69945701c6495ca6ac23114d70fe4a6a4a2d92de29ac516838d29f301bc21554d394f21052a67c04501054f5e33a867327ad533615194f4a7af53e463d94cd29a653e449094cd29f2533c5198c7f2a1e2e6c30c864327ae2e32a87d4d30bbe0fe4a3f950f05420af416681c104da0a2c1b08c8106862b22a87c253065e0ce41b0836319021e843d1945318ee441c0c882772246113c88d550d853a09b2a7cc67329f1)))) (q (q (ReplayFast.packedGroup 6 0x2022a9ec3312a7705ec0b745878b0e287aa9cc53d2a6f183c28e851b2a6b126c07680f3004954cea958330aa6354ac0128145294d54bea9784bd098a2fcaa97c851097221e2a96c141299554ae16182c5004954a6a918642aa4f190c30f861d1539549620d8438aa070a8ca8155238c3a187c56b552187020092a8fc0e92256065aa8ed413029243e294ac5150b7e4a54887551b8c6e082c28b856aa92b5254271551989621272972c4690c0a4b92a82c40114d5249e30e8926a97b52f424d540b89f6502aa7fc131217124ce2da9519080253fc49986252a0a2e72a8ccb87293a2af2a69c40124c208c4197833929a5545666b8bb7195e188c27d93650cb254545765517876215ba87cc18921f1545619c94fcaa2708542b6550589f61952972d2e50935540ea7a8542a9ff2bbc57185b524c2534c2cb82310672180419994d58262139a499d26129a608c419c893329a952ee23894baa9fb0af4a7dc141066153a62da91baa9ab0d0c57184e915ad534e2da85970bf6195a4adc29312b5532e15e83550661530615e8355065d52fe2d885eaa9730a4c2f654ad88ce10eaa51c25b05a54c9e0e49326a8eb1274a2cc4b10c894c8e30e8640a4af273467e8c8792622bb2036c673083201b492b8d110cea343ca6086750c3251546434cf989ae1252663c5dd0bf1321e3218d0e883319d420c42d183920b422e0c1071b95106620c85c114c925665738baf068633e245fc6cd24651706036841924ae1704a6088bf0936034ca8348bf87f222fa464c4fb1965170620c9257198e340220cc6732946495c2e08419003a008c0369499096251d22e0c67324ae25642e04783a7ba0cba2e0c06d24ae1704a2c878300fe5264a5f843a8f0701b492b8c868b8301b4a5192571192331c99194ad14ba52c485694990962143c66387830b8152b622e85f7083600740fb831b00c208ba3c1d25321c60fe421d849b01da05a4012837f0f0616c42cb47838f06529a991c2bd2646529ca5690ad296301ec21d54ad887605a424d54a784960cd2991d4bf298d232603694a324ae2324a60806d198e2974a5394c708ba12c453393230b0a42bc4f548c987f2528c92b8cc7119151d6321861928e9528e03692572982528aa55c181066952a6a548332a4f342b493c54a984621672a53c43b222a126aa51c495093612c40699390a0d3456421d43cb87ba0f5c1e59068a8fb18441975417887645641f842d1a82e0b42a3dc51d03ba14fa9c8d3910c8551ce92c86430c36342a0f0c51d03c214faa2bd1d10ad9514ea0b82d2a86b18dc1058310a853082429181bea84b212485a8ba6a83b496485581c913a5201640290b51489505e069849aa7cb515492c53d7815a4dea994c2a309620b3c0699274a4c74bc493190aea4f35154321526381a612c424b525780da11dc0a684f0a48b11dc099c047093501b6099806d18f5289e1a1836080db19d40364919857a18c430a406d8ce601b498e8a2702660fe448c4a2782663202036c13300da491420b8a2718fd47d615e8336944f47d422e8c81144e442a8fac3f921c647d489185b11902496488584b1144e17e42b6821907e949160998c7692db0a2c4b651f5a6be31e2099c6730265473e236846b194d31d628793cf12f51e0e3068568826719d4099459f871a0e2c5ee4133826601b42cf8cc70f052e5629686068f0733f46888a611a1e273430c8b950392190c2448745a4f20b32099c67502651b3609882310669194630d8642890b16fc3108654826704cc0368cc6859713ec6554233841631d2099c59f026601b41fc86cd0e8a121423682cb1a02143c8919233046213849188651026208cc30342cb88da18643c1850f13620b2c92c4783a9664962242d0e307f212144e38d010392448c2d885bf19d6463c2b6820b15cd121630c8cd30a1e26c492c84850597181c24482cb25691d165288a6508da186452e850f0b3a181c11882a10f051b361fc8a6719ba1b3469589e729520724118918f24622c2409891f48d9b11b42ef831d1a06448c91989b1050603642709231089e04dc366874526be172a679c1c92155296e150832e8b3f01b420b8cf30b3e296a61cc4b5196929e6070925694b70a7498b413380da04cc52d91cf14f2106433a8a611a1e038c0a99257096230e493151cf8266296c53080e319fa2e569ce89cc94b701b40a98cf3082d24ce0988332826701b4663893302a6296c679813300da0fe407186751a0248cc11889d103920b441508335026248c466d497383924baa499c06d0266038c4d88cc707f225cc15e893304620cd4098947c94b701b420b493382a6514a099c133253d1e0ea53833484670a8419a413382a601b4871831d07f2473c20b8cf32466448c2d8813304660ace30686110ad108ce1188335026248c45284133a24624cc5ca92330466019c2878a5b0f0629dc23692310c3615dc214860702664bac99682b303960e1434051cf80da331c52e4b9594d6297a55bc4a91b8901b6339806c924f12e432148ff8546473a2e0d0af2a0901b69eb85c1124e01b4922892080db19d41fc85c1124e01b45ca88ff283e08c4a3d406d8b8231ec1fc85c1124e01b44908149283e13c4118861306620ce40bd835302e210bca58836105162adc981c5b10bf12ade32b949d0c322b4a493c9270b82320455b8c7a92b7) (q (ReplayFast.packedGroup 6 0x2994156958b81ea30f4171535b89620724169928d81a6127220cc45d083210c2767c1c928a530f60f481db12df42b424d459b83b607a4012458f8c6e082c29083af0add10ce1fc84e0855b54c432d8d010cb60ab44e88a650866072415e918f15e110ce32d89d1055a29940e48d0f2822345cac5815317764bac9fe918f15e24a5495a838b0726166c0e49415213a09742c780a300e61a643a642af8c265722156c65b1a1e143c4e894111a2e0adcac58bbb187a336cab0896f252a0ab457895cb038243ac95a8131071648c460683f90866470c68942ad8f7e18941a1949d0c0e4a341b094b506c6170c15682af05224d6c176871f022a04742464c3d856e052487590d50626196c15b814921d6224ca0181852b162bc46598c3d09a6041c7678ea30a663b6aae5c31321a9562e32d8c7ea8235044a98958b18ee51bc65555b38c3a187c56c5595a15e56369268ad8ab175044a98865b1a0131369ce8c4d2155562621e9134aaef461422b5567880e54a63938696aa2b4bac2f582552b8d53a605885e504fa446aa34c2310b621662a08d4110cb651a4a7495152a5a51bc4dd893115ad5456a08865b28d25624a7454fda15e27c2a74c65b1a1e32cc53294e92a5a2bc2a74c46b0a1e4692a34cc7f18d618749809468a9a7072495a848905a55206098958aa82319cca08496f9a1e336c4e8896f189d5046a0894812a5a54a4a53c4c3096a21e2a40d4110cb627445dd8d13277e196c65982b709a654b444994a7187a4ba4090811501a6355475e822105c55046a0894698ce631f2a08c65b18fe1604635865b09a654b443594a715924f4c0838eda987b130c25b8cb297b357944e74933871a0e2c5ec465baa6224cc33a8cff2b96334c61e8ae9126654c467e952d1a0616d465594fd09f6188c19c865aa7870c54aee4c3d926654c45d9867519fe33f433895a11a0524ce49989cd187a29840e493c319ae463c576952d1a2232bc94294fca78730f4ab35285867252d261ec9332b6619c4a8a8d108a031aa438985008f070af43c194109267572c33894e912660af4a7e8339117e4a14a5a8c3d29a619d465852858cea4f0a45fccdd196a31442388401117d24ce49986712b96143ca349577250a27044dd948112f54a16ae5893329d2143c33894692aee56340e49285231e2af49f98ad6ab1b56545285577ab1a274aa74c9330ce2572cabb94fd067255dc15e86752bce4f0ca7494b519624acc4dd54e993a632d4a748471117f22fc27355e7977a2ea4a5a8b9caaef19d4abb95ef2bca4a14ac685b5293a502c56b559593e25204521558d95e624c45335577977a2ea45ce8bb9153e13ecac75469977a2ea45ce8a0b153e188ca3454e994ce34540e48432a787328466c94e919b94a16528893115c524ce15b92852786572cabb95eb126555de4e089a52bce26aa499d5cb2786563433886752bd24accaf689332aee3202ac6d595171d4f0e33a86712b965634af593c32bdf274c4bd95a1139d57ae1a994fca787572c33886752b1a57aca168231278557b6571834319b94f0e20e850f02a61674ae395e9277e16d42dc909d248e1f040e580a1245a4f0aaf5c67506724accaf4cd1515de3364a408cb0ab1b2ef45d48b9d1772188c27d958cabcf26ec3f984b7279556565ce9595096e20f2af2caef1262298aacacba927962e1aa44d4892b2a34528d2c2a32349578e0e4942eabc313dc32c55df880248caa53c17f0226007c16294a692df10044b755dd81ea0b7aaedc13109c557660709432abaf0ce495955d581c20b4aae9c3190c9910ce1fc829304c601ac84e8595086652e2ae8c6230c4a2b62ae7c3f924655736205952aab9756ccab3d5c908ee559aae4c14921f2496aa50d4a109c54a1607a92848867114421955c78a1e1662ad9c2b7029256caae2ca2d0835570e0e482ccab8315e494355bf81c24bc2adec1492a7956ee0e493fcab730a8c23891a4ab6f48441dc53cb871a4f2aadac38d265956ce875831921a956c60b781712b5f010c07f55a5ab4a2fcc25b8850ab5b032c089510d87f24432abbc9d31a220a4cabb813129ee500aad5c1310672500aad4d1290e39569e15b94ab2859569625984c110f107d607881f505c5568e00d801f01fd559e0a49566ab4316d4a4e559f8c422fdaacec5b32b370a4c2f555678c2611fca53801b2acd566630584f4ab2f0a84a7a55958b66342aac9c4fb187955de628957719b95646a0c909cab1f16d43128654ab1b16d432a558b81a605baac4d46f1485561e104856eab0b068433f86f52311560e32185ff2a020b3253cc4c314f15606857957fa4b22bcaabec4b5187904de05b8137225a1a02abdc0e110b155e60428172aaef11b485c55758c8617f424555738802109aab8d10b190154c6a98956f83da1512ab6c61f0c362b32ab5c6250cad55a6151861f05dd559e07f953caacb186c53b5563993e325c96a8c90aac3336caafc46d18fd55765328a1b097e28caaadcac9097e2ab2aabd52b065d3306aad8cc12aad556e6358c7f09722f92aacc3b10ad9555e60684b3196555562bd93d0aaa7186430f861b1605554628d853caa9f119c21855318a7a147428d9530aa9b14542d98598aa9754a453255498c3e18744f755478bb215a2aa2c4cd24d151dea3b9543900612f4521554188ca0fc2a9fca4b216a) (ReplayFast.packedGroup 6 0x15a70bc11b1c2e0f2486b919d0026000c90e54a3a9460d9ab33c29d03c608bab30c1e72715596636392a886cb0a4c1b254bd854a4bbaa25c46d272f037424652178a2e4bea7e3ce7f1b0a045c75e423f847e07ac591c53f0c221be60fa9616847f485c11f807f03ce527a367c33f0cad08feab7947b047e554429e860f297908fe26c96552ade51ec98e85450a7a1844304851b0a32093c1d986cf19820094ab28147030e177411f81892cc908fe18d835b201e40cc7e3901920020f04779831f047e2c8c59485bf20691b3e90b931d0a7a146c1d9965528f6146412785452ade10742ef852b2a4a009409f944b09b24d346608fd90a1202cc0a986f9201e361480c903120463bcc017836b09ba04e41cb87190d9d3f669c993968df3084c2848cc109b217747ec86f8a89714f428c944a9fb3596466096608df33f647db827f0df15966b2c8d16accb0c2c1098310847f0c6c1ad820f1de63f1c8008ebd047e3e72b31c21506191be67ec907f212e42547db90890aa20dc437c5661a4b258ba90bd443242d556e31b820b2a2d1a76051869c93f70cfc4fd5217a8f6556cab790ad0a8a14f424d86110c1203b490b565f842e0c42b2bc6110c120c2ab25c207037d556e8ff931d2c9614f430486110a8a084410e960b0a8a070498e96552ab558ce363868caab7556cb2b95532c6553f630c94fcacbb158c30a565b867e2032b2cccc50c85595e3219632aabb18dc2b7555baaba463caad5655a3fe0ab2b29d52f24b1588ea959622aab7556c578565182f606040b85623ac460092b27c5cf04a159360ba817101824abab25c461198d58b6b168bd6ac9305ec0b653f9804a0514a994cc5a7f23312b23c25104e559169698cc8ac870a8416f5641846a49c284cc23504b9354e6a98d5f21323512b1fc39f19a158f612a83609f7f11e424d4f658b9e16aa703cfbf1c0e3d92b1dcffb2022194c80a563983060624198497586860cfc4ba4323867e0c8aab2c1472ac950467b98e2704b63f8a8f3c03523cd394e15b82de994f329ca088cc89acf2c8425f8b3488eb108423a4d499ace39b46a4811b1ca558de085800b0ea158d605a810a9acf359c6aa81211d2d359e08a81171acd41de223907694f729ec4b8423d8b2a08f2b19ca652c6345cc5ad437d86fa104ab17c8c919b553f69fc94fcac3b58744f3526b8c4a49aa967c4a9259d58b65ba833b161158ae2058430ac53400481886532069589e0a184f0ac4b0cfc597562381da0514a9e560d8c6e583c30a55f3abe65832542c33f15091be62ca86f8ac432e6419f8b3cac3f0c34065861494f7280c11a8a7aac3b34e411a8b74ac370f1c1f08d7eac3309242d756178a7e184428d851d05c658560758024ac270ae415d8024ac23554c321560f857e0b04012560d96360d24552560b861258260c2830cac0f2dbc2df8b6aac0b40bc3298ffeac0703d41725601a15a00940768496abff01fc21b55fd8c260c22545c33f06862a2aafdd0011fc60d747964837867620da639cc6b09f631caafcc8852bef13ec43c46a780a21a9aafacb0f06922a6aaf9c343067e2a52af8c14309e957be19f8320abcf18c4af355eb8186031430a55e785820c22ae6c17d02dd572619f9450aacb11fc2784cc58c363312aa5c641221655925c6c519288120ee5c684b5171a130c41d4b8d971a12f441c5531993622bc25b8ccc90d312fc43447f1935612d426187f09337266c25f84b51339266e4d484b9133521a62628868aa47184c24a54d38c26494c0a494d2aa3b15dc2c08a72a9f708c4a7d55158c161252a7ec621198553ee1fc859ca9a7184cae684f4a96f081c1865495845a4af4113541d8af234c2a08c401188532962368ca4a6b7029c02c48bf871a22fa7c3c9e5039229fa71cce391f0d45d666494e318c9321e394873298eb0d0c9594bdf86ae53ea45fc38b17bd196e2ba85b32a290ab61569531117e196c68089cd995612f444548bf855a54c432d8d01249a32aa20cd25914e10b46857925915f90abe0698496855b106415b82ad14c2273415e8c86855b106430982ad28aa31d415782ad08320af4150861305a222fa63ac419056e0abc15e94fc855f196c20c82b714ca184c15689d105420b42156d17526b60ab420c82bd055e50444d5897b1382187c2368c74a823534cae45175855a143c20c82bd056e0a844f88a330c3e0abc8ba8a50a6b70ab4a088419057a5602157c2af0831495e2f3911a99af02140b848bf937622fc4bd4a3faa46190220cd54b08325074a8e8cd72a6232bc92b952d1a2213eca4a4419947e10644dd90b50fe5106651f954b083250749ad925897b3183c23c9516917f42bc25e87f2883328fca0e951d2a960b245ec8509117e32d430e86412602161468a8419181d2f66aa58a3f059254b4a9186410b0219cc5ec53e18a424f8251fc65b283a547466d954b147e196ca968d170cb6232465994fb0c4652daa4ac471296a0ce4a4a55c992622b22a0ed41d2bca0ab2ac3c5232b0d5076a0882ad283a552eaf395c92a86552aaf3d5e701ea0b8c0a090eaabd3052419855e7ab92552caf2d4a718d612f4435554baa964964ae4558b897a2252aa5d54b2b92562caa184b12bbb03d424e558baa965724a088c3998723202aa5d5dd2b16299c32d952d2a955776ae494112b97493465a55c98cb6))) (q (ReplayFast.packedGroup 6 0x4006920e978f36a417a913096db084c6db4b6585ba440c02380fa962f0aac9694b15853a5d3a288c5111cb12a86a3c8bc495232c5c5b6833b16052a3e57e8bc706762d924c5c98b15420d2458a498b86860cfc5474977962e0d0c19f8a9092eb25d44bb8983069226624bac97513020cec4c54837ac5a20dc424565b835a08bab16d65b10453a7e7968d5f023e3a4a6e8d5f32c593736bbe8a9f12cf0d2458948b5916a096412a8dd0916b373412b8e9e8fcf2e6448380e314251f2e3e587e71172038445a47e781b603744b347cb8fde1f2c07187e6a7134e246be4e87af1e3a1c2118dc0af1f109420f8dbeaf1b0dac94d578ba7d23472bc4c0b50e01463604f918c8203010c08056bd883e5af2bc3c2870d455e161c68c3ea30b461422c5783ac7201b2bc0c14d28055ace2e796b2924b004c1d248d1a9a20cd23eec7dd124a0384468565bacb6203abbfc9f112f60724574577d867e0d0c5464be78a662f9a542c34315092e9e56a8b3f06762e6a5a5cb4b15c20cec5d3559f8c46567abbdc3c9077a365abbcc3d320f55dde105822caeeb0c4c8815773aa020b4abb8c3b907d9490618982b5248146be01491af26cd5dbe28a85b3046a1662bb6cf2502363acabb5c1171ced3d0e1e78f4286bf063c1af5305888a4c127f6c21b0add3e467c885511fd950263069408aed336bc2998dbaa69318dc8d6c20b0ade1844184475d8eba46b49a457058c66147cb825767899a1272bb2c02300420b1abb1c46909355d86114975fa69a09d2baec47d2e155d6e13394aaaeb34cc423c9524aeaf00940a79532aeab102c21c5753848a5d460418272ae9f078c13653078b064c1aba6c2a901ae0b3aa8ec26722b129b62bb88a294d35474534857b14d95d2e0cf8200ae93180c16657478e361ceaba2d71911195d0e8d7805aae831c6c388573fa6a210c2b9ec69900e54876055921cae77251c0718c7eae7315ec44d57379016072444e573589862232b99c92b01c2235ab98ca4d01c22202b97c8a501c229d2b48c0392d215cb6afc8894813b02c404e572b8c6e0c42b94c6250692195ab93c51f0b555ae62d996b926315c9628f85d30b555c8e1368a0928595c8619d90a506c254261189508ae334c744458673112219c444985812e321902b8ec355057a5c72b8fc5b12b8d5c76a65971b82fe0c42b8cc61d10f15c5e1f483b0ae2b0cec1b05677851659dab89c23521395c46af58024ae1f082cb86c5d30a3e18cc2b5570b89ea5c260c184eeae0f072499257058ba615a2b81c04301115c061dd952ea843103ca1056ff8636089a8cbd1972329252e2c0894aaa3f02d4a8f472d86da101c3968396adfb00f404256f386920aac1904f658b6a16625f5cbeb06693ac602390e701f2053c1984ea38a3e3d92288d6f31d463ac2003c25b002a001c37386990d0e4d3c0e98511070614d2b7dc42f00860212b7cc0c1018a13c2b7bc31324155bd62e7921eade7056c75856f19ffa15447c956ef9986229425b8c90addb0a1410156eb88160e02afec60b2bf93bb62a88285229d2f3603380651dd92c5e5e68b1706922a8ab74c5a504955b9e251966aa6e700bc1b6842326e64d9e04f80588d5b02bc3564ee38416089a5d1c3890a692d1e5d18b47199d3ac66f681551bbd3a8e0ac8ee28d3f1b8434f4d6fa6ce049c08d8ebc9a9f353c093811b1d61353e6b78d4e9a9b35340938ea29adf04746bc4d4d9ade04746a656e5803e03e2b71c0bd02155b86af580f8adbf02f409c41958236065272ac11b1ca95b760dd8248a32f465c14b56db86e211141d356d98052015ab6bc4a3109d5b561fc84eeada7019c0328ddcada31b1c369409d84fa0272378cdb51b5e1bc46d951aba3560422b67c1151b6d4476033827704aa4472350c7190d415b36b6685511efa14cc81e56cd9ec614cc7d256cb815e065ab64c17902dd5b1e01f8c56ad8b00fc07f56c382260064030535186ee0ee2917c54d26a21bbc3a4858a801f48bc1d3800f002a4482b60cbbd1292063c44a56bf881e13d2b5ec43d08b15aee18c81eb26c54cf6307933d09e94f0e15a93c2ad73107c2f456b784165ad631b96b38a3e15aa27fc4ff0d515ac611891e2ad5f104427754d9a9b22482b56c9470fb242d449756aba146089ab54c0b108824472b3bc50f2cee14dab53c42f08c95a96a9980c700495a8e26e8ee8ad4315542a6901ca36702c48d9569f8e4a005a8cfc04b233d58ce01580b702aa029c09c963300ad5a7620f93daad371284b1a569988964d4ab4bc44506e20e92b4ac0b7027148161ec842324095a4e21780870106007402293d508291ac601586b0ad230dac1df848907295a3e2d285d8ad1b10bc041801d08255a2e28c85aa8ba317442d54ea382363a8ab44cf9d05d64002b43c0d321b95a1628f923e8cd7183430581490cd6496ab41c4d31a913ef675f8fbd1b0d452e226819f22950656053819522da015ab40c3c320e159fe08b81151ad559f6308860906194a869508058acf712a470b567985560cec1775677ab8e0704118826caceb020c13a56738c6e55743088310ace30914a16566f9ac6150ab36d23f048a51f2376c19f0dda4f9ab35c1152c6941de27b9076acd301fc21c53a18b4a25729a7c0a32741488e050922287fb01a41fe4701809a1c028a5c55522964d3a90ec3d5005e) (q (ReplayFast.packedGroup 6 0x37241b9827f04f236cc6da85a509f248621b9c5cb052e36c4027913b00ca36ac0bf818106e515c61438e5889f3151c6dd83e51b860eeca7090e3083a4c7427c81af2ed21634a59839a89f3136c128831d029a36ac278813d0c2602f419881851b5106ee0dd8250869b147c2d2856a81375e8404d8dc9012210b46e2844b1b7a0d3434584471b7e017435385ca885b0a5c6d88187031205f46d4842d1b71026e048809b052e36c4227870d1b8a061c0c48373978e36e2101c09b052e36c42a8844b040637140c381891b520bac6dc434da2721b1435c809b052e36c41a6854722be07fc1018db3033a00441b98da905d636e40bd81891b5a37148ce8447094236fc8e883e51b850dce0bf81871b5637142238dbf06ee1694128841b063a47e21a6c091052e36c41b98db9069a37140c3817d1b5210b62b88dac86e706246e2834d888e0bd69a88dbe852f0a5c1a68dad0e4605e40bb817d02f634f417a8dab1b8a36e42c580651b9236dc10b82131b8e36d46d780a904f600b41b983e108590d3638482970236162c2e580a71b5237246db818502fe061c10982171b7236ac6e28dc71b5e36d413d8065005a0d341b9cdc106e636f41e7844b233d0dce2b2834f87ca0eda1a6c04b07c2110486442978de20a5c05680a9061f36b43918d3c852f3b946db821b042634f46e38daf00961bdc1b986931b8a1a1455b8db904f64b346df82971b5205e46d6835d280247145b68db304a637240da96e8852f36dc10d8ab71b7209ec69e86f70d261a146e383731b8a45ac025830f042636bc77286c50d720d3c1a68dc91b5a05dc27c92a3052e4f0412a8dbd216e36ca55bcee50d720c3c0c28181223a36a49518dbd069e042c6e48ab7255513e60bc817702f6153c6d48dab254636e41a0833b0216019409e84f922a944760c28181031236a495193c11b893b9634586f70e112db613e97ac8def371c37892211b750c3e5b6830e8d835e8402d430f9b5e0c3c378454f82f205dc6d491d31b550c3e3608d3d005a0b9c05480550d161ae41878db705fa371c6d49199069a4e7c6d5430f82f606140c08dad061e36a22a4c3e1015610b6220919e86e7061c0c4817d1b520d346d642e99b86172c69e87231b5a04746d48db702fe086c11182211b5636c46e38db51b5e01940278285033e0d74056979f2242449c88e86a50db61bec2a3854f0a920ba46d987290ec2177c2f38575059e175c9ff860703aa164c6df8373007610b420346eb82f236b46db81271a7a05fc6d58065030e37142278dc70436088c1108db11b6a36bc2a693d68b97370c17a812702f236b22c5c5cb0b16371a2e5c44f0e1a37140c382f48b17162c6d882870a9a3b946d482f5023636b40bb817d02f636ac9518dc51b72019432982eb0406436c37586ef0156435c3878dc123be172c6de85df0ded3b9614381791b5a029cbd08e588b17012c029834f0b165eac6d48db902fe05e46d58dad00ca029c3a88db70df65eba386c44d088611246de8dc11b7e1a9e1f291d0869f1a9c0bd8dad069e046c384c6c11a791a9e3608d3d0e1201946d581771b5a046c35347099a7a36e41448709023636dc6d68217042605f46da8dc71b5e3714054802d089e5e848cf47099a7a36e414486a71b5a05dc0be8dab1b8a113c384802d1b5e0844bc880a91b691c260be8dc5089e0a24026913b01521bc63868db48d4f0d346e3434f8d8206246e2844f030236ac69e80a72f52162c6e3434d8e1a0d32187c30f1b550d368ca8dc91a7a029c6dc8db504f60d7477282e7069e452432787090d0a0d348e2829b063a094c2ef90bf0bb617646d985650b260c7c6de86f11b561a9c0c18dc49dcb34f46dc835d04f6029c5b68daf005a465c12982551b6606d485b90a3049636f42a385a51dca36fa8cacd3d014e36e43868db50bc61d8437f8b6d22d646546d7470d842e36da1a7c0a706ba1c341a746a7814e0f3c254844b0d4e09ec1088db4af5f085c6da835d2f5b178c14d579180ca5e448c957ab82f606140c08dad1b5236ac053811b2f51162e69e808f05060a2413e8db31b7236d40da817b030a06040c48dad1b5236ac9518dc5023608446d7802d00aa4664345869305ce1ae439f820f233a4f042a384a11b7a370c2af8dbb0a825da41ed88530b160f942f08dc0af530194bcd9192a767012c143854d22421d4400293b2af4702ac8cf4ab7af46159455b57a380460ee455bcab71b795e4601697a2a8f310f41b684068e470804360c21b1b6d08066d886c104025e4237ec5e72d7908066d88dc70aa236ec1e0836b02fa371422583a70e46449439090d704020bac0bd8db88403080400891de8d831b046de41a7834e09fc6dd8daf2ed200ec12a94790dfa074abd0c3db1b75421e1b6969c8d8305ec6dc8179050a05f40bb8da91b8a0bac95190870d8244949d697a0a10f421c6e197a787d25e96030801d0761043e02682eb021e45548b3916f00220812087c00b001a043a372c6e500b15e8e6db82131b5d5e868988daeac6f1cd439886bd2c6d5e7e13d8750af3b0ddc861579b805e36eabccc67509ad5e5e2a88dc6956f062455b5795802207f2bc9c0ab00b15e460bc8da8af1f36d4bc3c2231b6d116e05885e708b55d3e1de8dbaa8f3095414c539f82ee36b2907c067273d39662a68e592f0d44c61108db69cb3) (ReplayFast.packedGroup 6 0x24a606e80e11199235649480dd01c22352494c92901b628ea61dd3d31876130c6354d45ae6a31e22c4c5891c3a37fc12a8e109a7b257c06d8a7e98774f4c6594c279d7639f408b8d82983f307c84885e31fe1307e2f085e51fe92ade55b8892978f029c96c4b6d9f8e2db472781251aa12db608f81191a892adea53886a906f182c309830a8f3b1004272427f84fe483a3afcd6f1d3d1c2615e86ea8dcb182c38493e50dc91c8e156870d854653d491e47098c2e190c38494a718d51c2630b8643096a42d4435470185e2128487f46f787f259a2378c4bd24b11bbe25a94e28dd758e492d46e58c6632d4ac58637215e2bca360c2450b5d1aa620785ae8d4707bc07b82e28d0b020421c45cbac5a20dc1a183491049168601f92088b17137461d45898b123f0412c8f6c8b13096c12b8f668a9f0604b2444f9a5724aec60f8c268993029cb3d4463856e0b8a22dc02f07aa5e4a216c41d080d0eaeba5802d0dc90ea613c843f078e154422d873522a645bc8f6437386f2126a187c43f077a475217cc3cf25350bd62d28250852f0bac0fe423d8b42080e278841a84031574b2e419988860a248aa410f814e049c02b409b850608f2007c00f1a7a043c1dd809b2f4a36f2007c10f001e37041ea8dba821f003c6e082f5021e11046e28199085a34f20ccc00f1b82043c21e8dbf013636f40cc8dc3034f0fa48e84199852e36c40078dc1021e11046e281891b72061c6d482eb02fa36b40c192a305ea04741b991aa821f003c6e082f5052e36c410182011b5a0be469e810f033236e40c28181031236a49518dc5034e0c3c6e184a10e3e042c14386c30e821d1c26491130a090c3e17c8d3d01365e9c6de41a7821e003c6e082f5013636f414b8db1023a5b3c6e183e9257a088c6d7937b1b6906660078dc105ea080c17c8d3d021e08046d6809b1b7a0a5c6d8804f050a1aa436b830f1b520dcc0cc97a7034d0dce1ae978e834f069c6e1430f852e36c40078dc105ea043c14291b8821f003c6e082f5013636f414b8db100d2019404a8dbf1b560ddc0bf8181030636a46dc8dc5021e12841d883e91b850be61008dad001e370417a82971b620be40328001001636ac0bf81811b5236e408d940524290be61008dad001e370417a8203052e36c4351828504f236e4378805d0d221b5c1b081988403003c6e082f504060a5c6d8820102ee05ec69e8dab1b72019414286a285eb02ac057830e8407151c04d8dbd1b8e36ec101809b1b7a4d440078dc1052e36c40278dbf1d0e0db422b87350e661cc438a87290ea25a74203827f04f236bc2c98db31b6a0a6e0d782650495080e03482f48137003c6e0809b1b5205e46d680af087e05fc6d58065052e36c40c28db9050a080c69e83c92f36467a101c2971b62013c0078dc1013636a40bc8dad015e10fc0bf8dab00ca06146dc828522aa45bc14d820305ce5b0a174c3bd23dd0a6e0078dc1087e026c6d4817f1b56019414b8db1009e05e46d680af030a36e4142915522a60a6a0d3c2e90dd6372204dc00f1b8210fc14b8db1009e026c6d680af034e12a46e28189030636e46d592a3050a0bac03291550e02454c8b7811b1a7a080c14dc3bb1b8e475c6dd4203852e36c495e82f8834f003c6e0809b1b5a02bc21f82971b62013c1018db9030236ac032829b034e45548a9974f0755069e14b8db104f236d40078dc1013636b421f80af1c2e069a14dc2972f2e36c2101c00f1b82026c6d6843f015e0a5c6d882852f2e043a04dc00f1b8210fc14b8db1040205dc0be817b1a7a36ac6e28db9015612a43af400f801e36d404d81a7af0e34f2007cdc7013634f43918dad052e36c413c80ad034e0eec1f583e71b8636f46dd855106d6003c101844b0dde371439281870752128c6d441a7834e118c14b8db104f2371c04d8d3d00c24af4bb48545003600740138daf033e0a6c0ff86e70d0e074c12982551b66092c21c85a51b9255642f18d1a8537151c2a88372834f026c69e87231b5a02b414b8db104f2371c02785df226236bc0d3819f00c25da42a2801d0f3a214c14d86ff0df645bc3a881ff0406151c1b9d0c51b790a6e6d680ad052e36c413c8761053636e40c7818102da243a0d3c5df1b8e5da414b8db11b5e067c1458227013634f43918dad015a09e46e38dbb034e00ec1e08db31b7a018400d801d218a151c0ff86e70dde45bc34387490dfe074c0ea85890ec2094c164863b1b7209241a9831a85f34f9c6d7409b9b8e0a5c6d882f9014e36b40bc817702f636a46d58db905d6026c2a7918b21ae001434886c081370a5c6d8809b05f2029c6d681791b5205f46e2817b1b720dcc6de80a91b6a162c2e58dc907ca15c21b9c2eb0aa20f3c2548eed002a454217cc09b052e36c417c8dbd0aa20f3c00782851b721bc488e912f00b90be614b8db101360dcc6df806909f21a142e586f11b721bdc6d483b100420be46db46f7850a0bac86d8547076d1bc60bd81851b5a046c6d4468589f20dcc6df8069052e36c42168dc501364ecc6e48685232236ea342c2971b62013c34592cd04f236d42b8c5f508cd13e61b98dbf00d20a5c6d8842d1b8a026c1dd83e51b86172c02e868b22d61ae49658db9030a06046d484a12546042a1b9c2971b6210b404d91d107760f942e58dbb00ba00bc345868d0d261b1436e873f0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x5a0483e5559adba16ba9dcd3b92ab2367abe5c2ab054a27c2738c18f1ce15e5e2d997970bd13f4e83390550b2a3f4a264d037203a112c80e8f31205a3b042648d88af9324ec49784fb12915f1e218921aaf8b50f413657c396e2160c593579baf36294204ec44301395f06be08e2501623852be0c0a3014a3f8212ac2551bf15de61e09778af7f41d484083bd211d5ef66398b9aaf7702c40578f189bc7018c0348de2af733cbc71481571de9587e30e961e956f30ec55b52cf80ca4b3abdbd7b70952128482557b7a09a128c82e57b5875e0aca915c4891ecd1c1e915831f0e0e1b1c09d57b3891200e41cc57b18c2a5ebe23f847d00495eb65838bd306762dc28f5c031024647aa7afcf5f1e9a15547865531a16254c2bd5c4d724fd5ea629382430b555daebb58d7aaf4f091413857a3a9123432914c14f01a311fc06846fd81620f4c37e521385d248a490957a180ca1d42477c4a12dc523b647788ed11f95e6e53384fb14850b2e1658d02af2f107c2cb579580da493a753c04d009e3a9abc8c03f2e215a8681d96a11f415e3e729910306b5202646a87e101c62022bc6d78d2f1e208425a8814af1f12dc2618adeaf1b204c56284bd15a55e1e69a8d3b0aea34aabbdc9df13ca15d44ec51eb816e05648f5576d888a4082bb4c35b1ffd015601580a702420152ba7c3c32e9d5d7626983eca33354bc6064d319a624662ba7d1ef005e5d0a705c06700c6382aba4c61308f211ec2cd92489d8b127c2508ec4ae8f1834308856aae6b01fca92564b8486149cb25573388f603e297fd2ff09295c261218527037d5ba609a92f8adb32a1459456d38cf21b6c0e956cf920a284406d8844a2f304d48bc569d8bc60d82b4dd21b04dd27a64f4853cad3308c475149e9a4a207cc2a248d993d223640718a8891df23b44774a3d89f240ca280c06509ba111c280490983b2079401248ed91da24241a488da90170eec02c47e38fc65ccc06e80db14791f8e43987e301c6202ab4acb590af62d52b3dc33f0cb217fc1914d3d9a7a22bab2ecec11d4214cc75a52f986764782476c33f067623b27aac2a525f13c8e738967f1d353c767918f1d0bc63d52791c5e70bc23c8ab2dcd091a1e121468b56499cee3c9408a8eb2852f0a141408f8c800f067c003829692872edc4a1818f111d58ce17b835a951f0554a22498b93162a3a8afc33f22ed1afe8f083212dc61afc8af562f8c1a184c0dd40cd819a0542b16c47109f612aab0fc61f0c322b82ad2d4db0c562c22623c455188d3a7e0178e9e852f0a1414b5559878e5deaa90c40b2eb946ce22191b2a6ef11149bb54fd87ca1182a74c41f28f10ba621f82e8a99315942eb54b3813e5b629b3c02926cd529e08c969aa93f127cb4c541d82aa5a52a03c64f29f9331631d8cc4a80b05ac6e4540187d645929ffc0632da54b3e22592cea7e30b04b0f53e5888653a29ebc62f0ad546d600c91b4998b186466253afa75e58d29e9d65b045944060239100a76749fc07e4c87888e107c9ef8c87213d4e7e0108112a42b1af48b7979524294e5e275841aa6e316948745187823a461a8a3c0a3228e01c28a7c287229d4c161e0978ca597182ca0352bb8c1218446e252b981e603b49f04c1b8aee306a147c28f0b7a17aa958c33b23f139b606e8e6ca54716ec2f4432d865a5324a95520f89a60fda905c4cd24fd47e615590faa3db082c2eb51d78c6a532c15e83552485475609a84e2a3a7160c85351cd867e52d28e2c46b272d2e8e2bc850d174546e6b3c8757214946ae06e933899ef33dc09a89609a6346ac69885bf1a6d46ae2da85bb1a5d466669a8d3b0b6634e2343d76d1af5001e0cf804f04b600cc03186e7000e1a64343867d22fe5d340e7514f889a15548a7519780de098a8cac5d3243d462e31a8359061145c628f852304a145b6207970b08fe03ec021931e97c7176c2d4486997c612e44344be3a2da12f42618be2a2db213425a884ea2a356945f2886b097631aa74ec06722e122d674e88b51b9d452612381bea2773bfc752811b1ae10c5618a920aa263063c884512b887e1162350c035072a1a840395127ae9214da890c6a90c1e5afa88ec3f9249d1a260288688a1b73d847b782eb1d4128de1e98a36a18b160c2c08c2aa16f03cca905091823604746a04ff5824647727f8c1212c653f1e51d852921ea006c07c4ea9ae12054274ec06b116a3a7412d8ea89f8301ac12b8e069edb48441d84bdb8036007c07d4a37884a14cc5ed480781e203ac9f047dd8fba28dc06e80e3100d28de43780db146d0eb622584a907593d9e225849f074a5d1c2634eed86760d245c14ee58a66016c9b883989d3f0f648e6916d021d3a1e09196cb22564772358c0b70d61396614297a29c9f111c9584e1d82e2010c0b74e17808e01140b94e1180d24c126ffc3190205372602180829b8f0c548814dc5a4220ed26e1d6c103363cb26e0d6130c2936fe5458a9c9b7b58bc68b44f989f24fc46de85850afe346a6ded3f11a4e14ac9f8941c9b77008c1244689af1a11343444db99df614cc7a24541a4a21502673c24504e52b3e6738acf19c135be0788d6e9b6f0794a4f4db588f2556a6d9d6f51d4643949ae4db18a7a55bc9284daf8b9e5a126d6d61305c536ae0c783629b53078cb7b4d6f83de118a6a8c61d194128ee010801d01f1) (ReplayFast.packedGroup 6 0x57ac07d49918c8649342ff8ba116224b4c4c840cb81960c2a510c045008e05d24b4d0ab14c2190c2fd861d0b3227f411a89688b0f28842bd8586944328842bf8a72b0db61443215865857a4a52b6aca6b09ee5b52c31d0e307d951ce85a947b1b620064c3990ad28e6598e076849aa8e761cc85a8db1003251ec8569663218e618c24c84b1263a51cab31d865216a30d46d88021263a61b4b315873b09a18ec55b9472acc7151499982210a7a151499986092cc561c64c9806f170d61be4ff833f141561b62589472b0d7494429e5869ae5a40c2c32d84d2a5e4964c328c0eb0cf25040c7888cb0cb15fc6855863817e03e4c30c0470a89617ea678270b09b4c7485a4a7998da291c53c887c968b43d4af5482d968a12f44165105b09a32aa430c7db10c201bc3fa50b5a16a19cc88242af8c36194430382cf09620abaa0bd351282d4416882983cb0bb02dc09e585b853a4f52882d1050aee342c2bb9105111a496425e8cacb0b31964c29c2cb19a5613e7e396e0b08b11dcb85572bad8a0fda62dd0ad0c291f2e99d81c90f95276e4a989db00de316ab8dc4770c295bb609a90b8aca742b4b06560987ee00fc24e558b80fa5492a12c0f7309d23d60c184f491e723cc27d88f4a7033aec08d8d82a4870af49218330a6f358540ba52fd8be608a2427c84f0b0a21ea8d6c92d0ffe12f45185105a16a19cc8828b9d235a4414378883ca35b5094882d1052ca644148d68cbd0b0a2ffa8d6d1052a5e4932882c63b235a18f455b935b220a21e49bc833925fa36ac49752fda5fa614a9bcc879041618dc9bc892f031e5114b8d8b42a6f3082c31b971b30a62d0c2d886cea20b46b49ad863b156e18f42589105097a4de417b935b0c762adc25e84b12702562a9bcc20b26f220acae5c2bd30894de69bc958ba4fe22129add58b196946b692c95caa20b42d431b820b220a12c4b05858f04165d1cb07805f2eee0fdc14e91fca20b163c31d8637041646b419c910500be583cb0451ad8b1e082c31b91ad2bfa0c249ad84d307d2126cc2a90e7045544168829776a6b7082c7ce858f077618dc2a382e720020c2418396ed2c1e44e4013805f02f21a2c6c2935b1e5951c60608150a70313ec238820b270219642d8833928e25cac1ce8105095d4de627d9378b0af4d441f850b5b07a16046588581216a2242c2ac61324a6583a5cac46b1729614e10586370ad64ae630792b90935614665884bd1121613e0778024b09b12f425a886ca3ab11c427d91d4b097082c31b82b530930c4cb05571b857a5c6c198539586aa4e52106c20d2ab903460a380d0b08f03b44b75845866205fcb955843a5662722c20d3e12f6160fe05f830cb07b32ac85a888ab07707a4c1cd0eb1ca660de06080fab06b103434257df831e4c52a8fc1152a3d55eebef81891add288eabd8a22b067300460658319262268a600caad233242ba5f9cc0109f62fcab6cc07f02e1487e1a490ff09ee487c8f054d589f643fa90fc13127c52c2e90f8b0b29aa160442b86f117f5535690f8b0b10a61bc45fa521fa216602c55c8b0b25e943162da96769ddb034ca6a4b0bb01630648628c28950b2a1454b8a851dda2c2a542d6d906762a1455c45738ae6487a940c355250260be0bf9402b05b1004238813509cd0abe23482aeb01719ccc05551981a65462bf3c811216a2aaa747c63327c21852711c49b2fce11ec23c81ef03be00926aec6330ba619ba6a6cd4d1aba3bec08f8e8e9abb35346ae4421b05a388c210841f1c41388e80584251c4560b6712902108464032c15c2771f195fdebfb8172b053135c24e47fb94461fec25e8a18b04f305c42984bd17e9609607a8e52b04705fca1a4d4f9a9e3c7ac05c6713015607eb07830cb017607c602980b2d01607e8cc981eb0432c9c86e8a22b03f1914606581d84124d62c0ad8151445606e030822ab03305fcb64581781ea5dd26dac60f1b6960560e489a0aa770604a9d4a35b02228d2c09cbdb05c54a0615b862d06aa4a02c08c0e301ba1fea4b6d18f25e20704069927b12da4a2a2b9d1d10ae5603e03f928b02ee05caa6ac07f2cd205cc1fc94d4b01b0724893580b8b02302ac04c07f04e559deb3b85eaa4ab495432046bf85560cec30f9679215e51bc17884c30d7d601e035816cb00b5c148729194a6c311ac9b05803871a5242a3ec18924b95086122947d0d8119b620786a90b5a147c336525b8292508492d80f12fa16006207818109e522fe5f788bf182d5abebd796af0049508623182b70292508470b92652af15ffe83c8614aff3174cb424d6f9ade5fe2bfec5d32e0a5fee8e8921eaff3507c92d82412f5d5fde0bb81748203526408057f582d6460e07c80fd018a125211dc03304b2068403891830475484e2549212ac2b03c4b0a57f3848a1b0430888d0afe30dac1ca57ef88d61232bf6c47125115f9ebf382e28b1710942c54f4987863d22bf5c0f509355fa626d8412afcf184c24d57e5810a05b2bdbc1e3249141460f5923c9f5f419c7d7855120a158f619d963d21493b2ebdb8ecaafc714349e757e1a25e5b8a5cacb9509155a26b448ebcafbf0adcaf457dd81ea5f6e24d97d98c260b7abebc4b1215d4fbe28f85d327dd5f569bf860f24b95f4ebdb8ec8afa3184cbd797cf848e0cd2be6c24503120ccab40cc0d0b06344a9dcd3b91b46)) (q (ReplayFast.packedGroup 6 0x26b49d58b908aff186c2bf416191ce0584a9c863c83eb07d40f59616919f205c2618ac88833519466a416182c2233c48888e71246106425895dd125a15dc6928ab514e124b649689e0919f239c49181dd02c2554c15684190962259c46795dd133226c4069927530b126c652e90dd16a526662bb89cb1262297a491c1611332248c20c499982c2210c92c498588ba10c4b1590e307e1259e0ee898b0aee25da496cd1f126229da491c9230aee322c261889e9247324c26188a691cf07740b0955311ce4d6c321491183ba2bf42bb8b0291cf18f492c84b124d2058446788e70aee33f42df949d1765239e5da834311bb619c1b148cf83ba2bac2bb8ae891871174a0b91c2908735142bb9104905b0b14914463d8c762adc20cc1dd2c2205863398161083229e425895dd083229e40b0931d26b60ab4258863d03ba550c41690dd22e6034c93a849708d246fc297898b30b120b64168a8d12620a8c4ba87eb21f626123f6cb8b06762cc23c4c7ed101d14063b481e903b61afa20cc6732bca4c7420c81dd0a011da616e82e501e2584a280d2590c8642bc2fe850115f91afeb0a961305bd140656194df15a910660b082af03ba18ec3398ab708ba42bc1568a9f15e618646e68361119e195a0b0c419242e19cc0b089490a0218ec0b081dd24b212c455b88e126ca49fcbe445019202058631d841903ba14040b086bf09622adc9ad8769102e12f456b46bf856e4964b60836306720cbc198813102ba034c874846282c307742808a9f0c3e190c258883b26b6058419c90ff24fe239cafc4161855e213c20c82b7066204c40b080d308c6076c0f492ac82c361c40b045019086140435f90af09621da4b60878906c51da69b29315031e49fcafc46bf9086077435f977d15e51afe1b1818f102d140642182af0a02151c461876919021afc5ae47698516187c2ef93650686195c98a844f0b6209f405685f908a2117446e876b0ed2446a46ec18f10be21ac9fd94c29187289c1b0878986762d72280c1dd11ba55fc31e88c306c62ba456480ad15e62a34576897b0f1251bc32c86572c82170c11a8501246523760ee836111873734579484383ba210c54f861f11ba190c46190ff096249fcb9688e7897a2e7246ec9671779210e54f861f1076190a412c2351e211fb642187ed26122092461cb1d154e266458b8bd090df0adc86a886f030243aa437c2b710de435245ccb95162121be874832e90272d0c25e882a8f970ae4c094419a63a19cc20c87cb102625ac5308a6714164c249b289ff09ee01b4927979a902707744f847cb90261f2c49f89311175204e3e584190546204c16780db1115204e151861f0ffb0b3429789f50c0d1f2e0ee8ae903ba25ec20c81c9215654641694419883228cc20c81dd0f96237c491893111711f2e20c81dd0f962b2c151933b059d1f2e20c81dd0f96463c0ee82d301b6204a3e5c1c90f9625e220cc6731186297420c886f118623742618a6127fa1ff246ec1dd10de230c85788dc8833230c49684190a6655d246ec9ed13e61bbc4f748c3918621bc0ee88dd231e077443788c30f96237646e88e311ce56ec45b48c3a8d6038c0ee94e5096a26c456c486f855e21bc22e91c3087645641f890e3222a49ca437c86f146621bc461918f10de230c3e5c2a30f95230e0ee8ac88f971f2c167486f90de0abc22e945b22b25f5c1fb486f83ba21bc48888c311c6239c62688b692230abc22e81dd28b645641fb84b129ca49344f7486f83ba5dfa427c45d238649fcc3142af855e07743fdc63b1801161e58a81e3053a428cbb0457f8c3a187c56d44bf80de2d82157c84f218e12fc43782af1e8615fc2c387fb0afe18ec8578bf7097a4e3a3fdc57b156a308a157c2af10de3d0c50f861b0c761fec32142af90de12fc7a1863b12224e446098ab10546301c28a82ae9563077455785771561304e7a18c1b1825244648884bf2616498c3079502a617077443797e6922324442bb886f097e07746098aaf156b0a8c98589f588d2498a488c86f1e860774558891105460b3c06d885490df213c25f956f28f642b425f863b19f121a6c2f826c897f21a425f938c8aff0774558857b156912fe7a1857f13ea12fc262886ea72319cc11f538da15e3d0c0ee8651156127d62bf8f4303ba4e34ac190af13e94e362bf858503ba42bc57a4f43a71a187c9c88f430c854e369c881dd2fcd3d0e31d91989b3342bc5774d919e864e346c883d31b3151ceb0d8d83079e405a9c8d31d109d42d63399580909f42d425c84c5109d42d6857858503ba56325d0c0db10992d8606e800e94f30774ac04991a6122d824b4d3e10ad5077685a91ff216a510c85a947314f219cc863987b038207740f690ad30fa0ce41aa8991093212c48558968932342d4c3d81ed30f2494428d861128e629e45d081dd309a18d405f899126660854110830c932342d4a39987b30fa0d5486380d30ce60ce40e084b1272225a64c889690c86178c30e8a4ab0fb42d4a398a7930f607740f690ad0c6a61e430892512cca02fc24d58798a7a42d2c26c5170b1e594a5d0d84d216a61ec0e09879218e54bc5d0587b8a8a42d2c3cc67328e529e685a924114f126461b08990b0ef05fcb3258758c3a186c523538fa71e215ac39d4f1045129e631d8ab7309a190c30e861b14f12e86855858694e7) (q (ReplayFast.packedGroup 6 0xb7a8a6d14d13b95f960838afaafaf31bc0838ad287870f0c8074c298afa225a489cbfd12262fbc9868858983b307461457c9820e2bc2be2c23513695ee66588d1509f63362865c2dd05be011c865579fa03e3e8c2a8903aaf1b3234a288c98878736141e19018a8e751cca725783a05a360c1ed900ca8bb124c30a53eb8716517429a4c25a7d630920f0d66f1f7e5494022896f03c20202ba2d5212c1d4a7694e93e12c1906ee0dd9808a6574cac31f515fae8a2252547d15f151e4372bbec0832c8d5d860e09324ab0b058488541f3acde07840f9896ea4ef3bb496f5237a4ee0b8a141c401246e448c91982832b095d6623888feae9318745b0528da51a525ab75c2ad1669226644c889aaceb08c4b795641831e2382b1bc1c101a659bab16c18f1289494607980ed24a12a265688acd1512572456a561b9a4234649d48d2491ab2d1407d480990122354438498f931e2e5c5c9976f161d57e6c378a66967326bc9d58b389adf0adc6b786652bd128d6c088a35118957d6c058bf0ab7705fc8e381792fc932feba497ea929b25344664b67a15a09049ac48a1997e22849588b66ab4b0e7c80e54c3927e530c5d9558d876a0de424a558b8afe18faabfd20b2eb13f0604f8fc0a04b184c812556f8c762c2aa89c61d2b4942de311962c847b183c11e4c19b01630626f1c0651bc5396624990b68e03188c380402d805a3962376c04f0dd94a8602592a09dcb00b47724e1180a238425b2c2b516c9481602696369f8300d490246b185163f02092c1250d61540e056979e847b0dfc11e4d459a8a5bbaa7dd1c7303153aec0494fb2cd15396809901d077a40b2414c1450b3512d659a84b5098620a2a32c01d2b15505e1c0860b0add4fee10481be985b0e2c1c48abb10ba041c616539183c64c3c08182b9271e47cc03e9646a71f0944c04538d8c260b5c24d533b882a611262dc63318b512e690b984b09714ab6626864496570e2c1c48b2aa4f3017c03d804898372e9cbbe95f4897312e43398c1a936726cc5684d0d939e34345778d1526122d6262dd3e118b5304e0ed81e905b64ab2262c1171db512e6c258c1324f218ec5858bc902c212e4262910b11054c2e068859aa4f349e415a83132573082c8c552799826602c0b0864502c212e426292f5102948a6a12859b05c9409615c94250935304ec258c12978718dc5e14f438416582a788cab71c47134c8194c139826388a758d83b21a9388e0b0863b198e5e343224cc782c24bd2626d2f5119d308e31d8ab70c89304e6098bd0983705845ca4c138b1e0c4c8818c01adee03bc2cd4bd182c228fa5e4c1610c892f0e1059848972b587c3204b6182c21902581c20916c12b661d79408956b53ac30a416182c215ec55a81dd15d64c740ee81610b022ad456c861d1606190a55ac61f0c8605845ca8ab49133226441f95a1113d2e6e29083af08fa5baa45ed3bf11792e5698e8b952fae49a25cac1610af635148574b3f99322cfc5cd93ab136d26ce64a8c9d13664c2459d4b319a5215dc699416182c207745984b9184d602125c5cbc30aee2f22598caef0c3e0584c364887a2f2221a536ca6d1135252e598857b12952d8612081be93db27b48564b3799fe15dc6834b3192aa15dc4a74b1d802e1c641cc4b0395b212f440c4ab58b022732558c61d0c3e2b72553c5b51a3d27ce1518a9293db0904c0e42af9d66047c6bd416182c227b44f982af0fa703d471142af8ce6077415781610fa627cc14e89ef08ba331a4f9c161053a18ec0ee87d3154e07644f6867303ca554c93c49cb8c7257aa4d8c35b0336062a3ebd43b2a2a15aa3e9c2af0fa627b40ee86732c3e492c42747d382c20a744f687d70bf21f4c4d889f303c62c544e5962f2f6e486a4f9c161053a1f4c4f6867303ba18ec4f981e516051f4e0b087d7055e27b43e989f5156a07645589623215a4f841d783f10702085420b94090dd52ad60ee89ed02c21f4c339961f13ea0a74136824124f11f4e15781610fae0a744f687d303c62c5415b86a3263609d4120802524360ebc1f849ad81f225ba3ebc161055e1f5c55a81610ce618ec3eb829d13da07744d689f513e62c0eb0f81d924f126b60ee87d702c20abc4f6863b135a0794a6781d9215a0a744d88869287a50ec24a49ad853a27ca3ebc161053a27b43eb81e3056e1a8c13a97b701051f5e0b082af13da1f4c4fa92b90be21f5c12081d904120b0c0df47d7ac4642b41d7838105665e0a3e9c1dd0c760abc4f68161053a26b45818869163a05ec0c4806d06360cac9f194cf0ce656049ad87d3097a24bc5ce97df15ad1f4eb9697b9204a1f4c3eb84010fbd2c760f290ad029624249f083af0702105c758927296070a740ee863b063653ca57ec57712ed2bb60a09402956b0a740f18b15139650f41f385f10ad92ac60a58145058a0cd40bd826902e12a9eb7f8a91a14609b253cc3e72a25287e3af98688ebb02f43ae49f580f236da4f6c67313d927be14e89ef162927cebe296fe93df428c0f1987293db18ec55b8a7893c305344f084f30c2658e24f0c14d09e9272ebe2822893630a7413a827103b2593a4d6c01b03b259d20a5c0210032052ca99499980da13ca4bbc9771521259e1f28380925b15dc43d49238a0e493a0b0c67302c1244655b86428c7b18f459b48e78afe190a31ecacb190a) (ReplayFast.packedGroup 6 0x35e40898dd70ebd35e65e8883510420aac5e885cb0fee20d496988aa9a835e6442a4c49965e31248988b8890ab02244378dd710a9287e8028fef2005215642a8a1f185b076c0f49498943f21540ed81e91af23efc42a81eb03b607a450f80891a8236343238c2c9b1b18bc26b4d4190aa0b640ed81e9143e1f846bc921108ce51ca616c19b133613e483a4a1fa73e35e24cdcbd1112521566eb8150902337ec7e847e186b6066c542868710a1054614f822e81470d6c7de868720ea5ee42c1898a8113066c044810303c64c3c15b8dd72cce028c8f9801d09a2471c3af815130664334408415183361d7c2e5835b02a20ed4a39915130f245b422f4151a19a119c660899b1b19028e044810305760adc30982b9261e03dc6bc97d902a2044cc384089814619d476484d1185a07a404487db05be03ec06280c12d7e432c0cd8cc10a124af450f40a3985a07a404487db05be3b2407d80c501825afc01090cb03b6066c2688855219a1f84107963908ce0a7c88a92bd076645443af80a28fc3066c1ad915122ca1f8242acc2d03d607a476480890fb60b7c86584d101f600840cd8467257a1d7c9dc8d408fb70adcb098dbb309902263ed86750fb63b2461681eb03d207040cd845f1de643348e98089076a4af43af875310a91f3e5429000811302240cd802101f60b7c729861330e65f643e74ef39d9213421d4cf1b1e6e3cd41d48f00921b25dc2bc898a8fb730b40f4808903d6076c764819b09b233048e987db2c26009416f80c130f6389c7968ef302ae2432c3dc4d908c24af49dc578fa2ca0f0a3edc19b0042149407d8e532f1e5864c3984110fb50f7622f84d91bae0f72c39cdd71aa5474e8da81129d93375c8e98675185a07a40ed8d79306a14948568ec9056e185431c96f50b9e0ddc230915c9d93474c33a8c2d03b607a46bc8021215a066cbec81131d91474e61681db03d235e429290ad23a60adc30a8dd7215a0a7c67c862f27a5474e0f58dd71f7e0d6c01081130a4a066c16c98630c2a142430b8ec923a6172cb968f3b0cb25b028e9c62f0a123ef47f790749d930d6c61284d70fc31d7c3edc5cb30f11f460bf818506611f3e2e5835b033605443f98e5b0f9e1f443f087db1c36474a616d873247a0b948f9803f21aa0d6c0cd91c709a245443af85cb20823ce476494c330f245b46168850b0f31424b96905cb0e70b7417280c321aa0ae4a12986302a2471cc38c509136161b6975942f1a5d4b8e4558889106a227443392e30fed61a68e7848cb0c71044c2251ab93ca46ac457585f9a1250bc680584d8c224e64b094d379a6e4bac693582faa420092646d2eb0a764fd4943838d19192cc6598857b0b02347a7f7cfef2f715f9e2dd8656afb31044b8551ab98ce326c8d5895ea0f7351483d57a3a9b61962bb5cc69193e46ac4b1572991025fbc439567f9a7231a464f93fd1a55564e55b93a389a644462849110a73310342d74cc5998a18fa948d2911a254e4e57788912f4632c40838edca5bf31dc669985324194b3e9678c8118a2600c68552cfa8a2335463c841924192a9e2d98aa6a52331fc6278d01300634228ccd42f11393c8e30583af07023c8c1f651119b7a40c22b3c22d0ace0fca848c38d193542368ac94010875356e83a8d5aa0f733ac96f8c90a0eb3624798811b1d81408e445857511193fbe7ec857530a53f6620c8d0a9f6b5ee47de88909f630ebc1bd94c49e4710342324e55a0fe3edc8a58f889bd7587c31f4da39936538c6934d9584923c1a6aad35117cb11941f646bf875e35520f7c9e51a6e2dc458393091a75077e3b481df03de1afa4ebd76b1d6524ce4998be4932326444eb4c8595d22d4c67e89c92522340a4c8c99115f13156642838718a9264669489911a41364e26c83dc898b3a242628da69337415c1ea904087c73c8c0908e5487bb266c6ca83e307ae0f746c94d979fb24e4c9d19398933736544cd83d907a2368a4cdcd9707be41c2260c99b136a13043fb4dd7a57a37aa6d0cdd7212237ca6cacd951b420f4c1ea8da69b4336841ed908e9e1317dc1174f03acfe355a77bc61308f250941714edf8692535276bd2c11dbd1d768188ebd203240d4811875d1de5386e448845510bd366e88889e69ae7220444484fb116528f651e8c259ae6466260ecc1d184935e6b0997e69ae754bcc1d4499afb212626add72d206d311ebdc9593188d355610c940890af182c1c0485590aa215ca178852879b0f341e14d41aade216242dc85b0a9a154480f485b9f2e152c7d1481190ae215442d85bb10211d762aa875c81473c0c6b98e1b1dae356c6cd8d411af235546d280a304f24b3a76bc3c92031386e7f78da11dae41ec77b908d04f2386c9674827a136344a408c82710225ca442d4f078bb616aa782c185305d3c0e5f990309dbf176c748d0790b5537ae8b282e49b2b41d483783e11b29162e7828edf1d223c2c7818deb1e12162c7834d739ae63ec41e48fb4b097008400e80fab09347cc1724ab581a60b5c55a47cd8f9a1f94ac787e0a7db0adcbd853b987621d4a5f9cbf3181d30769f68c1c9b2336449dc4b5f8afa160c57a89d51a3e4c245af5399a7264e62bc1d78330920f841e98d7cb09336241ea9012b077224c25d8cb2b03b12a480f545d856e394cbf5945cb02718441c057eb8c22148429197e7a84a)))) (q (q (ReplayFast.packedGroup 6 0xd9645c83a903c607a40ed8c2d01f60d9412789ae8f13206c41588490fe61e2498488a1275222a2424c8490ff24eac45649af9056172c40e96f909ee225487f8816903b172c1ad85092e5a1fcc46d8fd1046a20721b2c8b903d230b407d83a90eba078c34386750b96206c2e5835b11b65be427b90ff10925b043fc83651161236e0cd85092e5a3cec87f96c08d0f18bc28f8a72875322e40f481e3185a0ea434382b730711a1e1d486870eba22e40f581e30382066c616835b135e0b7c15d86750226236cb2449af8cea07ac0f480fb21ea0314c1b984b05b2078c0ed81c1135e5ec430b84f109ee0ee41ad88db200a175432c819b2d82342c79a854b1e7d236e46d8a9b168e12dc4d949af8baa471c1ad8509143e35e454d8fef27250ea6343875d011222e40f481eb03c6076c0e08c2d07520adc729820f306e58e419883350cea0ce4729984b077203ec0cd829f0bb626bcae9861729de29e4a619853153a3d6c7908f5d0bc634a253cc19b08325b04685885b1ebd106632c89b10a1a10624edd0331fde40c24d7c5db15760a7c11883391ca6612c1dc80d3033612c41f589db300226bca618cfb1ebe3c7467f49af935e216c94349af935e12449749784935f323c4d7909d1725276e1f584b130960ee4069819b13b6530c54e8d291a3e3c747af49db8336276c4d896c10a6e3fbc78e8a791e15276e300850d091a31e22c5c3eb306e034c539908d0a16169c2c594c3153a276c0b18952953b5744c2c458b833626c4b60858b0a6e3fbc78e8a79a10634ca4d8c5371fde29e21d4c6870eba22e40f481eb03c60704616835b07520b7c309860d0c22574c33a84b12c26236caac841113610ea6343875d011222e4616867503d260dc0f581e303b60ea4ae986091b292a6e4c5942f12ed0ea60e083a89363142450f43a98962471cc25835b03360a7c55d89b1041e0ee41f584f711b640141d496c114f3196431186250c422b6a46dc8ed131625dc28685370aea2cea343c75d011222e40f481e3033630b431790cd0cea236c53c82d9306e43ac3434a7985be0aec0898d53042a0fa4a04468783c607a4c1b8a73238e0d6c258819b1362363427b933d211a1a1c4768b0f11da2cec5cb93652b1e2eda46dc51f14e60b7c15d961302260ebc6a9821528111d7645c81e9185a236c15b8e5301f658e43ae8a789087210c3204a7989a62adc81894ef2e591d7646d82b7185a22e40f48e53306e19dc0f190eb066a58e43e8831d0112076c0cd8a79041e134c55b819b0ebe60dcc25863907725e442d185a70eba3e7253cc5cf09a61d7c10f8a790bf1236e6e18c2d11b6172c1ad8c4891b722e40f1835b03d6066c6168dc323a61d7c55b821f042a57ecb448a9b11b6471454e4d41831e2eea5d3c575115d29b62c08a6c917330b404482e505ba4354c2482a10c1a184497d804300be35046db86772ba6471c2588273046222e42e58321105522e61ad819b20ea1a1c4c588ed1bf622e4587cb4b238a2e9a45cd6f30686189445c8b0e9bf723b45798b979b7e47145644b3b968e471459d8b9725622b426e1cc2d09a5350602f861125f643541ad860d0336471c6a0875f2ba6172c55b8f7f20823ce482f8d8f8a66530a6a0c05f045e134c33a829e98932adc8004c2d989235046164afd93162bf46e84d7986b640144c5928712ed35060448d41189207a40f181db099a35e415b8e53215a03bc6c783eb043e17e443790790b9e53126c7cd791ca631240f481db215a509415b87d1011213342588d4103c63ec41f885f7045a083ca2e97eb0c2e0e0443784112c72363c44a92591125363e0cd8fbd0c8636f26bcd7db189202242668d4103d6076c2498d7907d6087c2fc85b1284a3634b85986307f22f446c74d8da38e51c4c384d798112471c2498c4905b203bc2668d4103b6509404481e903c63ec41f885f7045a42fc6bc85f11d2135e61ad819b17a235e46e886869a8331240f481db215a350424a4c4985ba548c16e82b90c2243541728089099a4bec6248677053a2c5411394f3284a50f420691c29893022462483eb1e120542624d0d505ca022426682dd0572184430980f7263631248ac83e91a8210ec6c690bf043217e42d8820f1d462f44a12838107f2105c6c7cd01224634e45b7921f1609363616e82b921aa502411382490be63a441ad8bd11ba2401442d8d089a83022426686769893022416e82b926360fc4115820f075e48a25d1c3bd20892e161e383c1207d2cae5838107199918fe258863e9037207c40d945110452aee14f93d28b2b414c7e7859520c1215664b92d316791f864c58977121a143429a8ba307162cac55d833b170912666e881f19a62401a051cc49123d02260448bd10932040c30682b7014607c43268d8c83e31344051c499261e040c15c9425056e375cb33835b0576044c3f0885528e60ddcc22850901465cb42e5905920860f546c740a383e2040c15b82bb0226028c3f048559bae599c23340a3833651cc1bb98450a12028a24cc0890932215415b8eb090ab126404488551a820b7c306864d17a236326a0cdd717a2350433a8d8d99820d6c80095f31b8535061ad8bd10336471c3af85cb1a8243342ea91511e724184b6089430b6a22426a0c7f7106a208458b88aa90ab134424cc08910de350424c80ef10aa350433a80890336) (q (ReplayFast.packedGroup 6 0xda410c90050a663e14424cf631efa436c8a748419316306c4bb9361139d1fae1ee837f07ea5234b5d80892fba1afc3f5482f9bae21523f5c45f07f20d6c3f588b51316306c4bb890d071641b41cf89ce8fd72a141ad8c1d12aa29e48919047071a2f721fac0892fba0dfc1fc86bf17a20f741ad8dd107ea4bec2b38d310fd6411c83381e32f1609847c28a6b0a66348a2b3d7dd06fe15b4bda856905ba134c10a82110acd1fae5e8875d9ba221043ae46bf87ba14942d4852507ba1afca46882f1aaa02241ee85250d7e523441787eb082214241dd90512fba0074010835b02a612c41f58b3b03c64c3c0698e912146089c1338b3f161e3fbc82c90651f023eac2f08849245d2cfe60d89cf25d2172a59dc50906b6054cb7e97f701a62a2c5878fef209a416482190651c66152c2f0842518bd2c3e2849067209e416c8228e3520c601442268063014a479c7ec97b90d2e16f43a847eb804621540f187ea905f0f7429286bf291a375c41748b5916a2e1481e83d3209122d68278ba320b520be011885503c62aea35fc08907ea1afc5f247eb8a4a008c6ca43f5afba133c45a43dd81120fd42c483dd0a022c3c59885d5075e553a1eec0890a0202241fa858900460dec95583dd0fd619d40118251162a2f441bc835b1ba25c2c41747ebac32078c14e822687bb0fd404483dd0bb20dec2c487eb076e2c46bee877189a243321eec08907ea5f741bc858906b60f745e885d51ba20ebcb85877087bb0fd41bd83dd11730ebc45c43dd81125f741ee98328b130ddc28043f587ea16245888b318be210c23efcb631a562bec3ef89d889171244990848a962302241fa85890cee2c3c2ea862f0baa14042909546961f59a4554c50110c314943e7cdbb273116261fa85890cea02241fa8501081a2f44bee8dd10b121f3c22e975c8f9f0d6c26c8cc13066410482583bd078217c482d458981121404206840b0baa19dc317886087eb0fd433a85890f9e0222408cb5d177a0cec57947cf90220b7416f81e901d62aa43e7860b02062bfe57f856f17c6175257fd0bf0b5e1762554d3e120f2175245ac45f11690fd61fa810303c60ae433b829d162a593cb5543f587ea022435f85892bba2aa40ed8215156e431caee850106b62abc56d8bd11ba2412c820905f1f521544bc54adb8a4a5862557c521282d2aa616e88118c2618443e7c3810a010fd604486bf10221f3c2f883f48f9f577466087cf1bae365a408c6bf17ca022435f95dd1982117c1e587ce8d7f0224bee84d28b131624081860d1022574c2c4930f03c60224280802305ea5f741ad91c70d7e09cc54ec16b02d2062a408c5890112140401182f5162a19da2c4c0890a025f7499f858905ba07ac5168a9d102219d486685da9023185c0e085b10c7222d440885cf1e46117a54ec64709a52a6e59f8ad49517306cbf789cf939e2d2a45ac3ed079660ca408cbd12cfe374432b45898b1220441f685f108c9204604485892fba45443e7846107951f3e1ad87ce8b13022428097dd0b121afe26985090cea10442ec458981125f742c484d30cea11922c4c4b101125f7499f85b109a2134c33a968f0bb6022428083f12dfa30d400e95bb0c1a5f741ad94092a8e1afc10a841105ca034c2c488b51516172cb9688110fe52a2e5458a9b020e5fbc56a4a9b988a32a463893cb19792a2e54586232fde306c32b4a8b939e55ac56b49cf9b7e0d245458b10916b0d6c45a8975139e3abc2f38ec68b130d6c2c489751d9a416c827904520c6484c71a4a1f993a51b464c49af9776527457843cb943e0f2c4d79071078a41b253ccc11182a306455793a916f9287e50f97be90df173c4374a1faef241bc1e3906a935f0f441df907c92ab2fa45f695f516ee4ea455448db88220e0245cc37717c520361bb82b28fd70ebc5f14771899e33042848dbd20b91a1e3f5880d191114be7bf90410a66417a237d2b51061073e5e8961d00c637441ad82c905ba3dec150852f006609640d086870ee225fc0e786250db6181c2378678915b5e3464a48a196c6349c5e28d2b2b923472420cbd11a623744420910f1a72327c13095b518d122664aa8b6919d245e457f48618a42438caa34855841e08aa3f0c7e11509212628485331fde410a420cbd11a6234d45e5949d160120c68ba8c96905f36f42848fd12f4658723aecb6315f6348c155875c903b42fc2b6481b8fd6570495a8d2e901b0e1c1c58c588fd70e241c58c368fbf4c2469147cd969259144de475d96c64b4c4ec468790aa26d22c5d09b1819106699b897687535f649144365823a0d8a157ccd1193e47144b141f197a217540f8426196625e1a066c2af2001022661680891172078c0f4875d0752033415b8e530fa260dcb1c90eb06620cd433a81eb03c6394c06983390fe6612c0f48687077208c40ed820f222a070414f85db15760d94c00846507da12c412e826110c21064a178293108110669fb849110e10d9634383650c2e225420c8a9c86cb1a1c2c595d2819b0ea43ae88b903d2078c1b282df0cea03340f581e303b6093c15d86110c1a184c1ad85cb03d2066c406982f2e16234ca709547103622643e6813123c220cc41887eb0cb620ba3e6c4f11cb613dc3e687de901b172c1ad881d11b62032066c6110c1a184c1ad85cb03365564b0987db0822234c0668e5b0fb1) (ReplayFast.packedGroup 6 0xd0c586459f950e0cfc54c4595965e219c5c4856795824ac4621452d96c608d44ec44999156219c44e93fd10e50fd636d8b2e83a35ebc27841cfa0663cc408e8ec0819b0d6c24c4089afee1f6c04240058112001415b90d50a02040c1568525039e4f6406685a9145a074433a863887bb21ac906888483a30ddca46915d0ace1182066c089000a140415b8103055a073c86a81eb304a03340e882b30a124f6429289db22a235542d442b3829211f420884f483a303348668676819b001404482b702060ab428081cf0a4a43540f5982509a60744066818924b64f640c48465053e0ce41ee83f905660fd481b8d15183e3fdc2f3909287eb5ee496792de87bb14942d442b3856628b430b865885675ee4a288fd883a30fd4a4641cf83a219d42ed81cf03a216c404480050a020adc08182ad0a4a394c3e880d321aa07a40ed98250c5e0ebc86693ed0c2a28b42b784b108d208541f8845108ca10e40b5848d0a120acc7de97b92f7a31cca5c89b6856721c43f794b9107107460e7800501120adc08190d50cee050419a93712386001415b810321aa02240a08aed02f607a466b41cf81120014c1281cf0cea1dc42ed41cf800a0adc08190d503b619dc437820f0be65252066c00515da0222002c0890a020f7400281d10566165400290c70cea02241ee800503a20acc5e897dd0fbe0d6c31e8023049e03341dd8369003a073c22e89850bf210c410f821906ee25544ee96cd0b3e0dea0e7c35b0fbe021435f837b0a5a167c28686db071a14d47e685391c5a07040e746db97122b044d393ab18c91afe8238fd527d2443cb0e40cd97a25f7401083af2f6a159c2b682dd042a2adc08984d3019918f61ee800503a20acc5e886751ba10ace00e802100463a44124810303c60a74bda890c83a300141ee81d105661656081962f16290ace044800507ba074415940cd819a165445542b38046093c5e8835b2fba431c33a98331ba21f7c66084cf20820acc7e741d18a4a07442d48103101a161a2cfc9df1a5e34d49848b008a5b325c64885bf193d0ace1c582b286f7581c5ba41f1a65a34ba0e8c01d0042008c1248e90800b0f7400293d90112008c0eb955103a20dec35f852d03e22642296c3dd000a4f64044802303ae0d6c1bd81d10b3e1afc5e88d31004214b42c488412ba6183421c843105be05ac1f381130ebe1e22296d5510c7a142436d904d20c6410c2a585330a5a26c468546dbaf723f642d994511a211afeaa8835b20ce18f47f7850920c918f6205847d2be1167e1ad955100464f640eb859f132207c4803459fafba008c9ec81d71b760d6c2cf8c1d03de0e2c8228fcd0af2160c8a68d2c8b3f0d6c803437b81125f74aa881d112ee262c60d850d139e189c31e846b2fde1afc30342b3992e5f1459e41f1954e2f04b0d8af683df287ca43948a83af078c9c741d187ba022429081d1075e1b6ca46856683a30f74002921701124f645e8835b03a260cc6e881d70b1259a4bee8cc1099e07bc3ef858320bd075e2b682b305ba0844c1d84d71fd2418482f85e31a250746290948d0b12553a002c02307ba0d6c04480050b120dec97d81d70b3e16a437181d103c61f840f841d1804600141bd92fb01120f742c485a906b6093c3f5800506f64bec01181d70b3e02241ee85890b521b8cbee8bd1105e1d743f081c11082574c30b81d110920e34686857518ba4a0c6314849915a263c4d98a9b2b422a22420c3e915751f863f082dc905f2f44bee858906b6411482a90671a6220bcae9860d05ba0704646482f87d20f9442a905b0382107c9fa46e381125f7460d89cf0c7a1b8a3f0c60d10aa0fa4ae946e392ee273c31397dd183611ac4c58a8b25121afe06996428c7b12dc2e5459f83ae00141bd92fb01125f742c4802307ba18f43f0859f03c620ba2cfc35b049e167c60e9047126629e22cfc59f0d7e26442be8b5f1a311afe2c185791a0d167e82290671fa631542cf948b143d18f6002837b011216241ee85a883af00141bd80892fba16241ee835b075e117c2d48bd107ea60cc66084cf03ad0fd61d78b1083af3744413905683a314e495a850d1a09001604497dd000a1afc1ee81d105ba07ac36d81d70c7a0fd4ae9463d811200140e882dd02060f7436d8abb042a1afcbee81eb05be034c0e08023049e0d6c2588a8b0c7a0e0428586e30fd732144c846e38a6e0d6c29c90070dc61d262a6854b1f4d1b8e371838d2fde30fa371cacd115a2ce45c9463d88d2123463c863d285e26ca36dc52110ae15a21fac60b0c120e020ebcbd11a623744011835b03a2411c081978b049e07bc7ea94512c3907463099812800b022435f8bd106d2008401183dd06b60b241bf97dd07ea52343f583bb2a82044c5f283eb1082094c0f1930f01a62cfc107895514d6401c42486db03a200140eb46db8db61b8c38d8749253616442f0904894d727744248533207a452c7d249dda08e14cc7c24955a0ce413c7c1914b1f5922d62ba967690830fd43f595412dfa022400e8647145a210416c817502ee55e2420c35b07ea5aec01186bf049e0224bee83f907ba0dfca4687eb096255041f58647145a0a8442096fd07760b940698955116a411c81e8e2d207e41147e68f7b0bc2152c12c89dc92ab264431e8cfb26325fbc65c48b580460084089835b116a24361078226916b))) (q (ReplayFast.packedGroup 6 0x33c15b875d000a0c64245880d2385122e0de875d019e161a224c1bd03c6118c3ae829d04ea010c5a58b09019e001418c984b01f614a44e541bd837a0ab40de8449037a122c23181e9010a153c576448b837a03c40428aed028205ec0b8444988920adc3ae88d10b4a2cc2224c2b727b22c3423188292a7906f606781bd0bba41440de82b711a2168c24584488f13520cc13448b856e234412380cf000a0c643e5846303d22a2a224c005063206f42d88789019e1f820ded0c7019e0adc0028319037a2f4468b8b3f15324a545828943262906f60de80cf000a1d7418c844903820b6c0ed81e9043a17e422e896f0fc221bc51f8c4f071a122c8fd96ee8fc3554c42186428893001418c875d037a0adc23187cb0892017ca13983701f65004062963909e22adc49994db0c862df23e5c0cf000a0c64566444988c6034c002875d037a0c640679115089212c4a2d961110de28fc627838d10ae345a224c1bd019e118cc259332837b0adc0de81eb247a51ec42041bd800a0c643f08bd1104e0adc3e881bd03820b6c0ed81e912de066c66084d910de35245c98954837b001418c87e1019e0adc42087cb105a23440de80230036112431c971a88932f44224482da14623423f0c0050fc2209e110916508c51f863ae80cf000a0adc18c87e105b6076c0f4821d12de066c3e88cc109b2352426c85f908c24f641d98d9710a11f860028319019e0adc23187e1263603dc7489079048e16a4a12880d8c7228b23f0c463000a0c64067984b198213641da8d972c22244a224c41b08911f7e83c971a8ac7211c6a089068abb35847a083d51e91033e00282b70fa21d7418c87df17a2033c2ae81e3053a55ecbdb846304ea05a419884d3156e14246de83391db25e8c3f0455d819e1f7c15640cf8eba1f7c5e880050632157406781e3053a118c13a85630b621e264d78d168ac717e422e8dc8819f15743ae92170fbe0adc00283191366033c46890e90462092c23185630046203420a8bd11a0227845e88dbd1a2e536c3c4480d909e423497e40cfa42e15743ae82b70fbe26cc2b683af17a200143e88319101a0b6c10e90eb0b3617e441680cf08ba126c42494db16f9203600283190fbe2f442ae875d056e26cc2b68d01075e118c2b1931b284a03dc4b493e127f6020430b82312c72516c20a924f1b7a1e265e88d170cb2203441795df12b1158e15b87cb108115763ae82b70f12209c0f1829d04ea118c9a680430452158c100855d13da29ca413c2b70fbe26cc3c488d10496008c879800521d2545c30b938b046216c45e887d10632309426b8a6b104e2f44ae3880d0cad209e5e88d008f131f7c5e8875d000a0adc3e883190f12078c14e966104ea17e4b49963913c2309426b8dbd14d642547c490730a66209a420c24b11a11e2615b87df1366001418c878909ae304c002831909ae515c3ef8bd1056e118c07b927f0893135c612819b0fa214246de8fb72112425c7ab8f891db201841438069089244f46d24789800a066c18c82b70fbe26cc2b68bd10fa2330426c89131082070416d82211a9221cc0f5878912a92106231984b07611f7e3ae82b7000a0c6475196f50b9e091c3ef8b7708c624444209425145a104430b8d1716fb36f45dd865906862bc2420c0050eba5bd42e787df16ee2df4488846301a60c6415b87d109a62adcc258a6b177621041458223241e117420994f72f0121062fc845d082658e4420814d24ce12325bec0050eba5bd42e787df16ee118c15b831924922c3426983af0ada086c1f94b77856e087410985f90ada11741d784132c7253bc2cd49118eba173c3ef961f000a3a8c1238463122250941d7856d0436492c1f94911ac3e001418c89108fbf2df400283190eba173cb7a9457042e3a8c123821316ee17e42318daf2df6086c82882b70fa21f7c58693d908c11f7e26c8cc10336274471c87df17271e2442c4b85908e1f7c4cb4b7d800a0c643ae85cf2dea515c751824704262ddc660958096ef3bdc67c4b5f846255325a5c2412b4d2a6654c88a4968f14542cc4b3f979e4a545e54b3b831e4efa59ccbcf0cb6265a595c57722152c465e58b012e422daa587c4f70b625f52586c2b715ee5852584c2b7160709144684af7848e234256cc8ad0c852b3615b80ef01ee41e4468824715152a6e5e58a9992ae5f7c5804a8ba15a5312459ccd11166327c25b82ae9513088cb4d4827a9b6209cc2c4a878a462c0a157c2af116529e644e8c8919764c344a84a6b83365b043f08e96947f530c57d8d2b262a2f1250fcc97136a2cf456993ab1731277687488d093b7063c46049b780de097a4d9d3dd11a126c656c9612932323ec41a8dab1635263e03e8048921b37444869580930b147c2d590bf0ad52556245889c921b24346e8493383365b047ac8db91a0524362e584bd139d22b6c2889cd10e3160451f486f9082327a42bc49110812126459896313ce2f5c0c7976a908324ac5698b992fbe21ca41cc38d2fad20be5608b89068631a2413cbc515f60d0c695480d979e0d0c58247ef913a3224672944b12a11fae59588ae8fc33344459810716111f7e6d0936b04b6353a3c4c89d071621ca3b8c4970c162f621f1c3e31e06352a3aec005063219da371c8270d0e41ba36dd27d0766008c56d46bf9766610c67f463d945a00922cfc59f0692) (q (ReplayFast.packedGroup 6 0x29ae5dd8a6b13a12bd65b888af17a62b3658392b119992b2e959865d8cba2a624f6c95f16e222bc4f68bd28cbb1bc432e4a9b978a2f2c5c4980317312a661b193bf13120cec4bf4a8b920e2e242b1933894e7265c4c487f7118244c44e34a6b912628fe37893be93db44c467a49db803a006c4e5c2491367104c2d748e783362adcb4188928fd301bc0c78dca8cbb20d419d882083bf276c3fb40cf8c76033c1298da903c6021c5e8865d2716174c319851f0ce65ea44e582dd261e26cc20e93d926fe40940ef96132f2201f40cd89ed0776134c55b91c70ebe239c3f48581112127b631d8b0b08ce364a4d9c0cf03c6272c16e86131b522f44043865d136660124e5c0cf1b522f44043865d0ba65ea428f863303c6272c9ec970d042e09d403e97111b59272e0678da917a2021c32e81e32e1a60144e589d5842e09d24e5c5d32f52147c31989cb05ae010cbd849cb85c6184c4d9c5071aba060427849af84865fdcb0a840d2cd1239e7ac8da71db6392c08d918c833f3ee47538f8b1db63a247f9908f2116067c13c8037016a02c40349588915b141cb13465d819e36a404386730cb92046ba9804319cd197640880cf1b5222b40678da911cd062e32e865f031520460678da917a2078c91e475d9c36214225cd1152a49033e0679241019e07ac91e8bd0819f1d740678811097219cc002899b8c6e082cb59499189a60fca489c529290921c62d285f8902320444c8891303b621c40f490ad03ba51546624933843e134c1f989332665264640881dd0eba18ec788458989a64ccc1f98adb0b12612a4acc3530661236ebd788da92ab0d4cbc04933a6a22b6a489d6f710211f3e83c87cf004924460c0818909e121c633980ce90231f2c067c0cf03d2076c4088871215a5152471c1dd0c812376c319424819f5bdc06748bd8566140245dc1db2f5e5f642cd4871abca2042437c6371e85215e30e861b196d210e31a882fa0f220b630a960b040e42b2336c63529960d54c3b42e1856a45b420782e103b6586430786092d7e49740bf866d2cad20a60fc88278a1a1562412c5bb2b35204606781dd0c8919b6b6e866c901f2be42bd8af4837b4be40de90a4901b2e2c2c0857b177d1d763ae83130f951fd62bf86408ebb0c4c067cbd1010e1d740678bd08ebb1f843ae47e9a15e20644718acb28962b92155c2ab06764b723f0c6330ba62612067c0870ce6033a3e5c673010d1afe29286330ba648442b440cf8d7e0adc067953d03022bb2335c66b02925f4430a46bf819e1afc07a90b11b311afe067887101ea161e8829594819f021c067858721aa07a415b83390662394c060832f048e1f2cc1b412981ee60d4a1240cf856e161c19c833102fe066c1978247010e033c35f8cff0252118c11081f50fc22cdc1f147e1a6be228a094c2b706720cc409880d3112258b4c28815d025223a408389348d7f0adc2c3833906620cbc123823110e2033c0bf819b010e530c35f8463038208840fa909d0fea27542bd83e28d7f034c098815d1179033e5dc817f1766066c04385810d7e118c11083e3019d1afe5d986bf056e030407b87cb98b61d762bf8ad88d7f20eca0645878b0e1d7435f4789831e22ea3aec75d0f1258b41b147898b020d8c97a96408ebb530c1b146bf8d7e22442c092b325ea1fa235fc89b25661fd22c3ca9f0c3e1afc9808bb883eb084cb8640cf908a20fc97b880e810f033ca218086819f021c0f5853f0c2207d40028319010e51ec06781eb247a093c5e88dd106b6266c2c383630de3063c4a345878336265c5e78b1b0ac62092043c587000a0c64067808717a237446878b5b15e22c5c4e881e32e41161e0028319019e021c5e8875d179e2a945eb8b1b0b0e265cb3a8b148b0f37445528b171635021e3ae8087162a08c40028319019e161c3ae8087162a08c406786f10f122d748528af28f131d740438b1504621bc492c87890f9612f48528ad68f97429440b4789819e204a378cbbd107a1bc45ce4087800a0c64067890d010d153e6e68810810f001418c8087019e1d743c48d1716b62bc45dd8d011a12274428686250cae59e4b1e854e8f133a8c118858796b62bc48528bba891726243fb92b113790c8644e8afb16c64ac465d4087810e001418c83210962577455b43218642584220cd5ed17510c86067875d1d465bd485f9235069906f611881312241021e2c980050632033c1ad875d0bbe06f40438dd1147e264457882ab064208c4751848b0a1a18a4177841906c60d84b6080ad2392195c2a7c54d0a6d10660cd8bd70ac6195c2a68f3c810f1064aa9808715fa1902043d55306b6021c2a786410aee23745da454f8336530c6f789c9127e01bc6254419adea173c75190bf0ada43941a686170c8612c493f8ab6837b06f43ae88c3083111266a089468833001418c8c25019e001418c9833083234040de835b1ba2135c224448b914a2a6c69a444983363ce482f85630af2619a20cc005063260cc22497010b0a033c0de800506320d6c20c84d720bd11263c49594837b1d740678ea32dea173c85f840f2e8e4afc6c682e2819f06f4a2181bd16122f44067875d162a428c0f1829d08c62d2c00282b706321124abd97b72c2a0da4b1c85dd09160eec11485f928020f9c55b8dbd1caa425a224c1bd0eba033c4f781bd1696078c2318449284a) (ReplayFast.packedGroup 6 0x2cba371c007033e14ea300c007033e180232ecaa11a551806b7b80048a77440c002452d9036602a1fad86d1a6d0ea68488c66870314e4300850d091e324216fc46f07ea0e3450f42db8a5a348a16cc8db00490aeec058cc1099e117c371419f8ce219cc0cf82bb05b60ad431a82d905ba134c55b80cf01a636a4b8188930336093429d81eb15161bc47898df31df609644e842dda67628b4c2242d985b20b6e33886730576033c86382db03c61faa16dc65d1671067e33882db033e18d415d82b505ba2f6cc2590cf0c2a490429442dd819e0aec0cf8da905b6034c31a8007056a03dc8c582072b6e50948568a2d0702146c33992e316721bc44a389d102c601bc6338c61165e5dbc63242db800e440c0cfc2db05ba19c406980cf156e431c0c9c3211776067c0c942dd85b60aec33880f7000e033c16e82df03c6040c15c977c85bf034c5f48a7318224b8a16ec0f701de07ac2a042db857619c4003930f0336033c5f4848b05b64b8c5df86f10ace01bc17288d31bd90b6e003926c85b3001c88142bb85ba0ad400382db05b20ae415d83a905bd0b6e16e8007261e0ea415a86f90ce20b6a37cc00705c90ea616e82bb0572184c00383a90ce20b743ef82d90df2033c15a87eb96162eea37cc7df019e0b7415a86f88fbf033c16e82b5000e19cc82882e50382617c57a42dd8ce20b7482886730a77001c08180cf153614ec3f590cb03362adc26988930de2269c3af8293043e3c7a16fc0fb007e215216ec2dd000e040c06782df01a603bc07b87df108618b4545848b11262efc5f6856685bb0b7c06987ef0ce6414433880070206033c3518a9b0a7641eca1781c105b91fbe16f800701de03dc421867105be001c08180cf0df3034c37c8a728fd7001c16e46f99516304444946a3997622743f784b7191114ee5f288ae85bf001c16f42db91a607ac0e080cf0f960b6c6898bc107c514be58a88931a820d9a25fc36315325eb21f1c8af2332229216dc4bf108d07c62f08596833f159ca73808995a631bc9588b3c800f0c64003808901ea033c1898087033e19cc948419f800e022416b82db0df1028e5d292e91731022618980870ce6033c1898319000e02240f182e3057632fc55b846316460c840c984d302262bd45cb8edb1d1204547ac80cf06260c64043808903c6001c59182e30576044c0518cbf09a62adc231832105721844306861302ee05cca9d8079041e11946e083f706d23554111819f0a5e2e5cbd64089800e02240f882b72b7907c600383133032021c18c80cf07c607040f58221197e07c21f1c00701120c4c04382e30c2622b2044c0070626021c04482d517be001c189808903d256ec067831903d608840e0808707c607c633984d3156e0c8444981f1098a314c5cb909087c732fc00341f186422e8c29d40898626021c33980888327219c44094e310e5022606783130632001c23182e30c2232fc29f8ab701122cdc5cb8b7681130b8c308846313b602220c5ce511a8d001e18980870632033c4a881e311120f8c8e380070336062c86380a303262adc269889315361bc47a28efb1eb214cc53c41939112078c18980871b9209d4111892329c255020c5c3e3000e0b5c4a8888903c60c64067923d25221a8c46e82432ea1001e18983e305ae034c4a8888903c6021c18c80cf0316224c863800716fa2eea051c4f909ae30944f787eb1db5001e8e380d313da51c41908b9713de0eec0f8986d0a62001c5448bcd0146219c45297971155028e01d819b01462eec0c98bbf07061bc40ae8e9b1e2a35ac05e81a12541001e11890a31b92001c4108847214a20d2003c19b17762efc3788dab06ce3a6c6fb80071e19062e18983e3238e034c4a8888903c60c64067923d102227b4a38819b03162c444498a9b10722efa0c5c19b05ae078c18980870d4603bcba89079048642b40c5861493df602c22f84d7184a426c847483981462f640c78575292220e474d43e392a2078c171831311120f8c15d81130632033c9398b3f11cd222618989ee87c70c644a881e308c6033c18982e30576044c30894410542066c1908d13172e2cfc1f18821114a220444486292fd92cfe11194f092a30c4c0438673172517060cd8997120e2a942e08b888fd3224c59f86f113a2251c62787e900de304a3f4c95113b22f743f445c1974a158c03785c0982737dc6f885331bd1122e245897e9823028c5df8bed8de24ce22b3c567165d2fa64838b89174a2c6c5d7982d179d2a6e54d8bd297cb257c0c791aa959b255c2ba8950897f265c4838b89097e2e6232ec65d159a22ba5eed7e519752f664a88bc519ca44c45b14bc19532063c5dfc8eb126e4ac447d4ba395ea2e5e190857516d62f2c6618b01256222925c9c319019e29ae5358d12971716cc8914b7d8de20d8c19c8331026205744a341f1a92207c25bbc3f51a02343cada8c7e96732ce45e94b4b8de2274451f8c670fd6257c0378dca96732f1459c8bca967f265c4838aa5179e2e245d28baf00de041c2008dd4966f319c6d18ccc966320d43fb8821108e4eac455432186422f12566cacd16e12c5e58a81630de2224a58ac8fb2e4223aa586c90716362ebc2b1910896172d6cb908af096132d6c19d8af095f32d6c57892b119652a2e54589968cbb19740ef49a7934e277c4da980313b1077e95981df06c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc05181eb01a6287c57a8ab7090a0b920f5c0cf0ce60abc0f58b3115f22ce20f5c1eb246d0abe003800505722aa418982ae8573078c03f89af30110abe00280070ce6028c0678aa909a62bd455b82e529f641445cb82af01a603c40759079011261a4207937f0cc213cc0b4931e81132e640448872855f033c15782e3044208742628ff30526211a157c7db00f65fda051ccbf000f028c00380871b52033c1f182b901a62adc5ad82af05be2eec19f848d2fde18143e643e38146001c0438313000a033c15c8ab722da4e8a170c39f10b1028e00282e103b607a415c80ef305e001c0438da90146001446180870626033c61284d722210986b1f8c2a8147001c06780a3010e36a417081c103d60982170c0072dee021a130cd3116720b8445083f504c2501c36740a3800a001c0438da9019e0ae41f1849901a645b4689848b116641ec9b485bb1ae6366cacd80a28933001c920808687c700140438da901de03dc3e781db2ded0ae60039775010d001e3398006833f612c5ed8912800f001c0cf930f01a6040c15c81e31b52033c8e3819b07c661242698ab7007e1d7cb9443e3819e36a400280d303c65094a9084d485c32dac5b1942f16e1067e0cf8635056a001c00280cf093207040ed81eb03d214bc1f182e12a4214a4bd843e38d46344c24583e3250e255c6488ceb1a8a512a297c005093207a40ed819f0c6a0ad4003910301de14b631e868489335bdc0cf435fb0d22e6449589b510e60a4c1af448b8d462b342ba8c9119d63514a2588a4890b5fbc6618b492ede3322172c48b132d001e33982e50336078c18980cf218e14b455b80070932034c242452d819e0c4c57a8321000a078c9c682e301a6135423b970b07f2103c24c8bcb17162eda26acb0d093314bc58b828b29d9121655b84d3112602243788e6d177d001e5d28b99000e5fba172c6730626067e067819395ea27445658bba81bb006c0404007920e211c06e8b98800b001c0cf8193056e140408182e5090a00143188491945a19d4156852517c5121633882e5800e064c15b8103033e0ab400382e5033e064cc1280cf117a564a1c0d86919223224a178c9a85cb067c0c982b7000e435433680cf03d660943e592908327067c0038193000a36a415a977501e20b9431880852ca20c2c0bf817902e10b960cf800703260014c0b92410702033cb7b81c10932076cbba80f101a630ecb3f82e52f5e340468488312daa1212172d67f30d20b7eb109562832719c40cf80070326078cb018673019e510c94841938ce2067c0038193056a605cb7b82df0c6a462cadb821513210b7e0cf81932dee07040679817070209349208589198213647eb852d05b5064e0c981eb0382033c1c0819f000e0c84bee8ab705bd064e0678007033e580c17280d3156e064c00393628703067c00380cf092213540028da9056a4904bba96f701a603c407581db20f214041c0867515b62adc208855db0d231fa1c0c1c101a60e043188a2d2b6e2bfc2d444d58ce6414424880cf0ce24a42248c19f000e5f721d4c15d277e257a0cfc007033e0ea42488955000912463388673000e067c8eb90d5056e040c06788d30fa2224c2e0819b16950ea626a8007033e43541d48e5303b607a415b81031082124400285090c6219d40f590cb061a066c10a8fb51ab63fbc7de902289ab19c41d44491856e03bc85690790c2a246431680868753033c003819f056e040c86a81eb1ca6034c0cd8893075214246de8a8b0de23cba1d4c8d31126475c8e98b7d0b810b7610a8306833f001c0cf83a909220b741bdc005056a18c4a4984cd21962d942ae910285bb1b8c0cf83a9000e001415a84d506f60b7430081eb0db50dee30081c10c121b8c1d4860b2e16135497d935107f2185c0678007033e00146d480d31222066c4498a8b1a2e1bc41bd8d011e6a195c684854b250d0dee32e8687067e0dec891455dadf2062418544d5800e067c0028da907521b8c26a80cf092218040ed81e911765be4269819b156e2eec49981892bf514ee0c384f08923001c0cf8005092218c4b5d83a9056a157429d82dd0c021b6e0f488d48abb001c0cf800509220ea437187ef09ab001423b97d91801124606786db198213542ae85890dc6034cc2583b520d6124437ccc6f19220e7c5f746dbaf560ea22aec007033e4904002430d800a0ad4865830c8753001c0cf800507521b8c36d96bb0c62157446a801916c915760cf83a9000e001436d86750c620ad4b058601042a524c0cd84cd2b6e117c6c8855d17e63074b60959f0ca9157628485d50aba2fcc60e8f5c8db7033c1d48007033e00146d486e32e06034c30081eb25c636f4284819b15161bc44a38df51a2e274403794070cb258945c446879a722f3c19f8b6e8b131a1c45f43a9800e067c00282b50df21b6c1d486750c620c54865830d042a56dcaa043a98db6067c00380051b521be4371860103b60ad4c2590cb0b1208543ef438191420e04bc5942f07511b6e37c8007033e001436d87ef89a2524a36dc6e30c021be4003819f000a36a436d80cf000a36a40ed82b53096432c26a88490fbe08544e58d972cae2ff49428c028fbf0c3430489ca8df3033c003819f000a36a415a86e301ee03bc83c882d0c62185cb8180d31b7a14240cd8d1711262a2c3788df513a219644a3833f00de) (ReplayFast.packedGroup 6 0x144f8848b0ce60014533448b8bbe164c50588cd0ef61df42374485a2164bd4240c67315e511be98a834306c20644889910704fa113c976446385461ff2051c0a32e0e550a21bc1c904b90f7628683dc87eb2ac456c43e383ba203a1eec1c90a6d0ea60ee910a8703552432042238a56088a1bdc52722910b5617582d482530b0409443218a4a4e6218cc47909290c560768e5886270014b7f430d800a4762080c04302010b8e1e0868885bf18d4b8e42d780865fd216ac28524290aee1ed8ee4857305dc9f142af848a5d4c408801d24e60abc30894d124c90abe20986c084470e341c495f483eb5d9451641eb81e65fda0f4c18727c5078e123962283c3150c928966e83bf038ca4b41db948204d446541d781c64caa0ddcc0f08aa31420cfc13514ad064e91e8160825318d4094414581462742094c35902220c42081d3b9301503de28f857281e301145c840ef8fb212f449740eb81d62b7c3138b0081d718a43158cc281a349cc0f040a38fe612f44dd4087a3fe0582003ccaf097a223a002c005000e0adc5e180870ce2028a067cc7f071a313a051c005010e18cc00382b70146034440380f1019e19acbd881db150e0ab2067c007000a021c31982b701460344403861501d603d40678481242228b407781032cc259a426980f70ce60aea07bcfed07e503be07782ad000d03be00382b70d7e0012068c08701a20abc00340d18146034c06782df000a021c3198007056e028c46880f701de316c12395c503b62a1c9c5819b019e471c34291150fd1028e00280870c66001c15b8e5308c6078c0fa821321d6028c0a2859b242228b455740a3800e118c0678e5304423c1447381eb000d02262c193ea800f001400383190c5e19c404382b51e85001e00280070112001c05182b525720012051c0cf000a067cb8c4089810e0ad44374007800a033c18980870c66028c0689217064202240f1927b30120ae40dd82170462001c307971f0ad5022606783130146034465f8089156e021c3398af5000a485c19094fb0fc2001c094819305ae0b54997980b173649e4b09419f95e232cc5ad92b11775064e00292170626021c319932f30162e6c0cf930b05c504a606780a30626021c33980050fc22cc40038cbf01122adc2698af5242e0c84a7d8193265e602c09482210436017c4d882e2825335240c684bf1775034606783130b2a028c0688cbf156e0224002808705aa184c45691cf29be4e2c19040d18146001418980870c6604a4a7d81d705c603440ed81e93081075e0678313014632fc55b8089000a021c319819f900e2ad2094c0cf000a0c4c0438129156e0224863832103260b8c0e081f508de2eec1c6856710cd064e067831301122adc0699868825332fc051c313010e19cc18980cf0146078c0c940a3819e0c4c3f58192800f2dbc4558bcf19924ac45824005800e0c6400282b71bfe028c31892810252124428041298252001c05180050c620c6415b90cb06a60c2a094c0a3000e0c64002830d1ca5001600383192d76001409480a31b524f0c33a86312eea0c5406980f10382076c55485010ce219342ea84b10446067c0f797ef091a11b46528acf285e328a0cfc50920763fbc81c412983be028c0eb830d0252001c31882b506325aec3f7837b033d0c360038631056a36a418c800501de03dcb0582070a59077e00383192d7600140518da9056a19d4318812903be0e041bd94930a12066c88190cb211a0c3485f8d5b0bb63fbc2d68fbd07f20f721c0c1df01461fbc003435f899a524a0efc007014618c415a831903ae03bc07b882e83af001c6e380a2825319c400340a3800e19c40434007800e028c18991031b520adc00281d70252140415693d9081a17c421b816912b104a605180071b525bdc0ed82b71082028c18981d7000a36a4b7b81db220604a455b80cf0ce607a407d84d3306e0314b5f911083af001c05196f7056e19b433b40a38f96021c00382b7019e028c0eb81e32f6e118c6b780d305bd075e00380a303ae0ab2051c00703ae0adc06788d10462028c5e58bd32a9a2f3a051c1d70146077a157c3572f01028e00381e308c6034c15b80cf2e4608c4051836306720cc40988d0f02ba255caa6895e83bf0e0406790c703ae2ce400384d3156e0abc06981df06bd0e0606790c703ae2ce41c081df8672077c6894381800e07ac06981d706bf001ca168231280604c406780a302ba0ea446041d7800e021c0eb82b717bd0b7e55b855c83af001c15b800503ae0b7c0f18ce724ca118c03e983685bf033c8638005000e075c2698ab7055e034c17282df03820e02172c40f13c10b7e15b80cf09a62adc15787d101a6066c1728339280660dc14f9115007e2e14c3482de85cb61a41af8c9a85bf21cc64d8a3f13690abe0cd80cf1ca6118c1108f051a92224a0ebc005000e0adc0f58b0303ad07ae61e846283af0adc57b81288147344cc33954d1285001e0518005000e033c0eb80871b520c4cbba96f701a603c407581db0f9e2adc28081eb04475ebc20595f083d761a416f8c9e83af028c0038005083a033c1648673055e07ac1298da903c6075c03f927b00364e44111821709a62bd455b9617172e3ee47c58da71c964b24019809f0d3e01d20f5c1eb0c6a0ad4b7b92410626462c10a867301462adc71195b7132213e20f5c0cf055e)) (q (ReplayFast.packedGroup 6 0x117424285850ff5121624280050a5d121605181e30a561174c0597010c89078e00280a317a2067c31d852b0cba52c433584850b0a15dc33981e30ff6126418d866d0a3e3a8c2e7855d130a4afc85f860b04560fa424a466d8a120d6c57e8fd9200519ae206843083c754ac0f188d08cc3466c02e4485890a028a32ec63b156e42d4051463db0ae10c2300c18520090c5618a83f5881a0092051c0050146160429583f48147067c0518bd10c8a12c46268319092a12742fe80f33012090c85645fd83b20794c2389088147028c32245c1aaca5aba2aec81d0b55150e05880a91b051406a319524897f02fcad8448ba1ba52048bb43498aba4fe20cfc005033d077e82785551f59067e0cf81df06921604c2890ae833f077c1a48581033e2f4423189f108de06f44be446f8b02072425f43498ce6067c5e884630692173c28f96f51b5e3a8c9bf823108de11742fc828b091614042a18a271262274a2a1d79b26ca299a280c9f1086e25ea245cbd10692067c6d781df0aee2a7c24589311325122e2458a1488df2f440ef85770b0a16042c9945703f21404556846f123660c2237c8c5144a1ddc3bc846e8a03281c54b893113190d260cf81df0aee2f442c9834915d6250468585770f6e16043da846e869315dc5e884631546283c4988995037b09142cd8b03064212420cfc19f0b82077c2c08bd10bfa06f41a4972504622ee48528b58869315dc2c0852b12962da4a5e8a6c837b17f40cf85c103be16045e8859308c614042a1851f069206f4300863d19ee4be231ed4bd0b02221a300c5770b022dcc3c8879308dd06f60de92f310650d2658c8bd522f20d245d696b10d51150e2fe85c103be15dc2c08bd108c614ac4068b69037a150a2fec19f0b82077c2c287fb17a2118c339845d0a0217f42e7851f1d4617e49bf8231051618048528a2716b918064988601177a45e45d44601853a260a2fec46303be2f4433985010b8215dc2fe860116aa18f4b748cec8c7b15dc8bc8cd48c0315dc0de8b548bfb15dc5da45c183be17044f84501833e077c2e0861f0b0a1fec2c08bd108c623b4280896111f224140de893d294a24d2280c5770a02250475182311202429447e88f326c917062c085c10ce62bba2e0c58111c2170454994bd103d17062318bd10b82103c579854f15c652d456b45c18aee2f44b7a8aea833f077c2c08bd108c623344f885c10ce6067a2e0c46303be16042c287fb13e223345e885c10bfa28445008a8114ae0ceca5a8a4a8bfb2f442c287fb0b8215dc5058a5f1d4608c4bcd90a526ca28122e0c581033e140620791c289230b14484419f942228040de819f25f1077e97a83812e0e2e545e884630922170499281c10b36077cb83850112f117065e888b72ff24f4447244918c022e542428381092217f45e88501292e038c46c8ac7026a190491c85c12ad918065ca846317a2103c8ca87f48bfb525c92a940d01a61224258849d11bd124624888e9289e140456845c184625c922cdc24527aa339c190807d2a565d6caab45958542070406b432d848a0c84b36923b066617cc1964573a93a2c3c9b245678a1a23fa2aec2472aad14be32086190c3e14bc4fc45438b0215dc44c8d328a5f5c1c4c044d58b625a12262c40f0d825084307947c8933103c23b924f03065afa231c00508c6126400381c1264a160425f81c117a25bd485584b1231e0b4c06988cf24ea4d2c2094499800e07049af848da31e2baa231c463091a126225fd18f15dd124615289f288c75d84003c005000e077499184be800f124425f84c509aa151400395b317a2190457482a308c6340c3398cff0af6601467d44d5898a12fc2a280072b661352296c68d00b51356a37864318ee4ca457444c58a8a001c40244bf8a8a001c65544918a8a001c5d9437b85860dea231d25906861c02077d2f3107d001e00280070a5a118c0ee850103ba4c8c51440d7a47628249ea4007800a14b4077846301ae077425f949701a649cc24881dd06aa0af43208645066217f46a894ff000d12fe231828383ba076eaa1864481af118c07781dd03b651dc23181dd22160c74b839325292e49540e680d3070649cc26a82af0c82187449c87a9199632a406b828283b7131423140ef8a5a076c248846303ba525c06992730c8219142fe861d000e204c07780db2dda21da0edc49108c6077453084bf03ba190432285fd0c3a12c493f89fd1482076c85c44bf897e4cb2248c49108c614b40ee85008a5b118c0ee8c228a53147cb0644c583ba49541c695708923118c24881dd098a190432284b124fe6014c3a4501a92e546432244d5ae0e442c320861d137d131692a84bf8c820e3430e8a3089230774a3b448189b64392231c0050902118c2488581157e28bc48e82a325de2192248c46325ea2af2231c481000a124425f84990c3e16044a2946b08c631f225fc58115dd12662c0953e89234bd492a838d22162f44248949701a62bcc9af8ac915d649ccc024491800a27c2240c481092219cc6284491800a18ec55e8b8714560a8c49889a5053a0c4c0fc90ee8903121424684810922187c321867308c630e2248c2a324b224c48c781c509220d0c51390ef293a0d8c05690de8923187c231883a89031214246848117a22a7c2488ea3046223845478a8d30b654444bd44918aee2baa246c57717a2) (q (ReplayFast.packedGroup 6 0x1c02384c5e9221a165a380c00513ed1bfe33984648df3182c32646f1887a107c84f46e7877a44aa36dc0b122364684129841d2df9162635c871b0952112c49293c08ac7225440b834310790f0e7628eca8447602c60c822317c10c16516841285b339ac6b281171d290a660bc817b106d09463fe83b483cb113c226901a81130a640a8980b03ca19cc33884d7184a022438082510eee518cb6283b107850946c05830308ce4b0a044c19b1e5a1de4a618d13011231fa0f2c1510ce219cc42c415182a20b9c16c81e50a8e43346128f9d22221b8c12887772766054c67c80ff255e56bc80780271ee6389c2c4841d060a5b146c24305ae96027cb9e86e684a34334612911124ea39fc3ed87e283cb0b640a8825101a60c1461281e522221b8c1db87092f1e6082182c2d929250946a498c2522220944170c3b720310b660a884d70cea0b643e588050bb25d1a16cc2e105b24594181d34d2fed0b6617084d70c62054416c96c7007e28ecc0f42e182a2135c1db86310cea1344170830301e603b4b0582bd060a07a43da4305845a08ac76b846710910c0e3ef849a85c3054426b863105c228ec181822b1212439cc1f43038c6214bc33a865d053e089216cc2d909ad0b8626b815105b31f7c419415182a20a6631d84d72a5e20fa0a8c1510ce6054416c829d0f9a19d426b8c25053a3f8c12991110bbe082c1038d8501520b840f289f5076e5ebc488900104f60a6437f916b201e0f0c017805883cb309426b81e514760ed480c42e1a22249d473f883b0fc50b660a88675184a135c10582d9043208549a6903328221b6c4ec42d982a219d4105820705b1094693a8e7f04a21be216ccc2509ae0edc80c81e50f221be41288e7f0cba3dcc1e19815182d0946511972f073e5cc20f2cc2509ae066c796856319661bc4170986682a3082c42c81510ce2210c10588592926134431881e508be094c103830502a6203424980f301da5e0c18183b705b21c242ea8251183a24446c58fcb203e40bc8039015005e02ac0338281087e467a181c45f0a12211c4188bf32ffe361c808902b060600bc05580591f7a1a34a02869900e238a2406c20b10b2524c268981924e620ba182c85929261344318845f060a28ecbc18851101a07a44378811121121be0cd90751b9221c4a61965d0236214e6b685331af920360cd8509101a2fcca61903720223ef429980bf12123dd2182c19b08be0c140f483b71aa651cc428430588be5e0c1824849a8e620c2417c45f0a12211c6138fbb17e65ee441781ba90232044af541e589920794421c2190f9b0854baf44c988ce4df20f2c20b10b2524c26881e50926119c3fa83b50336216431882e728e610ec02180f9016602fcaf588432cae1f340c4880d17e613246c390111d7e3ef45e341e584162164a4984d1040e21240f2896e9093082c103885929261344419898f215920ce24d84d0860b066c284880d17e6361c740812110a10546105885910de2124a4984d102a24d3418297f701e60182182c4d122ca066c9a6821510b218c422f9273093614244068613298637141828bf3206e3dd47149011146e40aa182d4e5106615e42c198672d9d05461058859292613440a8820710a60c12438cef91bda3c9c51b8f2a860b066c105885929261344318845f040e49ccbc1849b108e20c43078d531b2a0c14921486f841619c442c484990924d34a56480d9e623fbc7974151901a054241dd8191075216626b8a3c90a719740a84849840e0544a1594ac908f142422f875d2e5a40aa421c2c121ed20fe0ee90328fef5cdc3fb46e38c161b8a41dcebd1b0a0b9c5b68e7f254e02d496b48399f2e112c7cf48339cfa39e41de8e7a906314242ea8c1d17e640e2410c655104120bebdc8455188d09be484826e8197032c30a482d838248f2410cd392c3a2d1c69a481da57614f240dcc2910a5204630781e91222595a407c13303ed2036318852f03ee50ac0f548078b763492402c6372c151bde37b85968ffb28ec1b947fb841600143bb92af2d8a08aa3faca3b1f7d1de631b80050a5e1c043bc89ad0eee25ba380c6370416135c38047ef89ae309484a47eba80e196215cc17d05711a8e15f86a28fd303cc93947d983925c4a29dc20b0fb205fc29d87df8c621b8a3edc7d902fe0014c0c877702f256c20f4c17f03d11f6610587b58f6a0c1a16cd27301e603b483c82d88f9b119c87847cb8c6219d410590cd0a3e55749f887cb0b1e0fa4bbb822b12120a7a3e5c20b0a3e15acb0582bd0c265574aad91d1003a55648f8981b257a523a3dad2cb12211ea692996228f230c64b0080f309391de6105863700be582c115861302651dde16080bf0d0d1c0624a86e38c26582a36dc9a10af2277a2c5ca7f0aea29d2267c45f099e162a367c2bd24751afe8e8843884d709ac115458b8b123304837858b1a251aa615e835524751a8e0ec964a8d3f24245b3426184c234d2344c627237d1a1e1058c308cdb55f4617465d808e07da2e0c2430b81161603c81ea8abb0df42d7404980f2079402f80f3009114be15f82072c15121624a97330939078e14e97a68147067c0f1807f04a6028c2ef8bd102a618ec002829d13ea5e9c339835b090a11743fd8585063601846c48fe51c56401413d8029228d12160f180a3033e2f4414e931710e257fa0f1c0a303c6) (ReplayFast.packedGroup 6 0x2fc0388d71000a5b140698105030a044cafe8495096204aa038c18d00a60484093913b1ce63e7405f88f31f3e01c409d811302fe20147749351076e3e547cc83e509ba321c7cd413b80e2014c0c681271f3a23cc7cf81211ce644ec05f80a71f2e0744774813b0476120c9f18f95262200bc1b5800501f228ec0218e0102ae22f43508f99083a104a11dc00501f904ee0c28331017e014c7ca93110226462c17395fd0612589c30b863109a63ba441c8f9f031a05c42418153030a3e4c7cb80a70096014c11d813b124a0dac01781851f260194053804b056a0e9c15f868d00b10afe0d78f6100460dac7c986dd2fe20e6420e85310a66104c96385591f322ec47c742b58e3a454c36e91552fe209ec20e92c71f1d08ee7cb802f014e48948f741d180a606340bf913a80e3014c0c688f31f3e0484739913b014e184c306861103a23804014892b05ce0c0415e82bf056a3e4c7ca892f04763e5c41c890b00523e7c0538157117a3e647c980291f3e012c383807102773e3414b813a80e3018c12482f504a63e8c038828922b508ee05f817f1dd2055c45e8f9906ee4d44880856b1ec20bd411d8f8c925f3e54014805307764c448e883b102fe3e6451d8ee902a622f2495c053031a048473991c722751c2e00280fe8e0f3e541b591af074913fe34a936683a3014c0c688f3024239cc89d80a70096471c0bf8ee900ca06147c980431f3e02fc17382bd057e0ad4b0780f906d2054c0e889251f1a0a5c18f813b168213747cc83771f2e20e498892da82770c7c032870b063e019409d8707225a13fa492d4230491248e212957723cd247609c80bd1d4922ce7f88ee88887110c4594913a2d64d9a485c17f1dd124161e88f9492033ba447ec17f1d4923e61ed8fa091e7061c89d46f78a1e1bda476d501231d23a62ea903a91cf05cc118917c86eb052412283748a770c5c29d45c185ca0ab20ecc1d9285101e613a826d00f21702472c51f1865237e0e081928dcb1b9444848dda946058a1bad7cd283d04de15193cf059e13841ba82cd09c6069401b813691b745cc0e083612a12478a46cd687295e4a2a46ac18d0915234ea2f859891a340e4c0e8ec291973744051898a918b232c4629811142d232e51a8ba1121522fe47580e315a50f0e1e197d2917b0db42118e4f2a5201ca45dc10707760edc76a8179238e5b0c7a68e850242367a45bca630aea29720dbc1b711a1162e2c58a6e916b00140ed401b80365b921cec39d116a086410f885b1eee3e848a5903a916b362c2a58d889167178422c48af8da61b1c05e81391157136c28448a5804a583ca5b48a181e642b244cc44f04fa0a4433d4889a15219020a8c3170c62490a07bc88916f205445ff80f717ee22645fd95550ce22ff244cc1510ce62ffa0a8c0f717ee22642df8bf902a247fc5fa489981ee567c53e815117ea47fc450918f1556226458f88a517f622ac5fe86310c9e05445fa80f70baa0c5c3c181e71ef122ae07b935717ed2296450918f155619d41d48bfc914322840e0815117ea48f45fc80f7168e2fda450c899163e03dcacf82310cae0ce41a1928f1555226607b959f067e195c0a88bf501ee2fdc2df8bf910e31464a0c917282a303dc5fb852b30162ffcacf8151163e2de45958bfd10e219d45fd4871867e5f9a0a8cb7902a22fe407b8bf70a56602c5ff85bf2b3e21c4a4d8aaa90e303dc295980b17fe61945fb415181ee14acc058bff2b3e2fdc0a8917b17f9054633a852b30162ffc5bc80f717ee2fec2ba85bb2b36267498980f717ee14acc058bff27aa07048c7945115560ce436740f796f221c431d931d301603dc5558005062e054207bd31d30162ffc9a280f69113001450c4887862e08ca438d31d30162ffc4388bfb17ea4cd45fe4871a63a2fd407b85cf0cea22245fe40f7910e60cc07b8bfb133621c207bc88717fa001450c80f7133a22649938bf49133546c438888717fa001450c925f155647449cd863317fe0a8c88594f5032503deb3085df110e2ff4438956f0c6e082c07b488790e2147cbfd948c90e3001450c887117fa221c4448bf52a36463c55548898a56602cac28bfe910f21c45fe816103821514c05910b17fd21c65fc800516f219c45ff88710cea2fec43b95a1155521de18b808890e319c45ff8b790c5e001450c85172a3615ac55581f912350bbe31282ee90df2c245dd42f785ee0c6a42cc6412216186c610484993f6281a423c0b50211210e30486112cbe595a41fd4d9128d20ee29e851b0a321052419c05100d211148aa482f84f24eb2408c575072d20360ba817101825b123fed86717691b96b168bb88ad31ff40b081dd0a3e3a8cb7a85cf0dca5acc2b481b506ee20340518db2901b11dca9a46e58c2e1ff437286428ffb1ff45e886370ffa2f4410588110ad6203440887fd17a211e4417965301e651d2417c7fd17a236d42d8820b1022557400285f3105e4d64114823107d2127406995c7292e2982418c2ad049920be5e887db83821f6a408c60f101b516424a47fd933619cc6f584b10b9e1ff475146e5896205840ee8ea301462034a4c81b50dca5aca406c0f3092a49d43058db28ffb1e4400d801f036a54544b447df9b02361c26e8d588fb7077499247cd800a0c6a3e5ce170f6b06bc00281f68ef34bac0e094ea8eef16cc45a47018392)))) (q (q (ReplayFast.packedGroup 6 0x471c29981dd11390e3e05780150d1e48721bfc4cd07763e54241801507d235c47d080ab005e4874345868d0d2a1b1436e873906fe109420f8e011f323724872815302d2136c77493e3030e24721bfc01510ce0e6c22181610aee16047d188630b9e2192180c0711f36005426b86750eb901c6038830124fe1bfc1cc4301860201c424986ff073223d492743019f2a01c4241801508c211941808f9d28020f942668d7110763e847cb836b05763d841bf8413082a4f241c78673079b124c00a81e91d4a12a47cf81891f260c1c31c91010296172a1bfc3011f3a50046b8801509063e5403884611f420f947cb836b05763d84232883b099a124c1bf816111250dfe1bf802308220e6400285d1291e203a1ccc0150a125cb47cf430180e212c493f837d09290bd60b08d0884af5b8c7744071883a01c477f82571f3a00547ca849524fe182c3078613018a1b8c0898ea505ea0c046b8803f07ce61ac7d0864d1f2e15bc251838f90fa24b4440430187763e7420e8483005e043c345868d0d721b74bf883951f2e004c1b695b7233a3e643eb84a1298e16947cf97250a110bd67ce801522ca3db47cb83cd2dad095e24194011ae23e5447c80a704ae00bc00a8057056b1a3436e97f1072a3e5c1b483b084af00bc00a83bb07ca015c7cb81ab8d1a1b74bf84071883a120c00a807107763e540bc8ea503560fac1f28d711f2e00bcbf887110b12049a0d5c1791d4a034c00a8f9d092a1b8c0be81771f3e3ba425096e3102a001435d819b10021b1c0a992e1255101c68b2938708cd00560388eff0336054c00a8f9b0356380412b8d710052027c9c382b507764d9c346869900e6107423242b5802a119c7cd4257802a3e6c12b83eb28020ac6842982909b1095e00a8f9b00e23bfc12b8e7322ca00fc1f380051f2e460c15896c5056a05f4ab242b580e23bfc0be8fa11f3a3e7c61d86710cea43347ec85db10b50ac60388eff02ca3ba47ca836b00a23e740d58e01006a018ca4c819d02fa05e47cf8ea5293e02f4b4f425780e23bfc17a8f9c835701c477f81ab02d639cc12b80711dfe06ac0b3816b1ce600547cd934d07d63e7408c96c91d4906ae0d58d7100e23bfc0bc8ea5022e447c73941ab802a3e6c0388eff269a00f41f580051f3a121407e8300802b0054038819b1dfd005600a80711dfe05ac7398257056a3e5c028801500e23bfc0b58e73071e3a947ca836b007a059c7748065269a0eec21f80b704ee00e47d081532b9a05ec7cf8f9309520ba438e86c70dba19f495491f727b60e5c28982b103550e3e03882d782f23bfa15ac01500e23bfc15a934d07d200147ce82d7060339cc17ac11900e90ad600a80711dfe0ad4739913f04a635c47ca802f0156012c0be8f9f1f4211040bb817b1dd23e4c03282f51f1e09ec92b42f584ce0a5c2a442b580e23bfc12bcd71022e01d2124c6751815005600a8f94834b02948c28072802b00540abc3d31f4100567008015034a35c421280a500e23bfc0ab845b0d1a1a5434c87390eb2116412985df053d075638c84fe834b00546b88f8f1c02244c212869b0e561cd43ac934f2366094c12b8f611f463e340d7937104963e642c99478802b380400a8041007e3d847398fa10a66109401a81d50dbe1c549ed81a5073507560388eff0d36479c0ac81a280eb05e4752401580c238042128035014a3e8403a821f1ec214cc00a8fa30bc2110c39a91530e2a1d3c982839b0b223e5c26183e91f3900560388eff1f42018403a81571c02087c7b08533000a109401a845104921b7c38a93db073600541b5848303aa3e5c07083e91ce6156cb954249884a029439a8456834b005407081d480eb3e840028e0100e23bfc7c7822700ea068e0bb8ee880eb179c21280a500e23bfc03a845902af1104093c17d1f3d01d62128035014a1cd439987150d32479c03a815302b2094c12b8e731f1a03f43da84830a560e6a038c0711ae2049c752811d022a3e7473985a1007e50047cb8f951f360dac1de843f000a02bc15a8ee9034638040ab89228347049c75281151ce601c46b8803f023a3e747ca94011f3616847cb836b077a001405782b51dd202f4032843f009a09dc0d18249057e468a0d1c1271d4a045473980711ae200fc08e8f9d1f2a50047cd85a11f2e0dac1de8005015e0ad477480bd00ca3e84026821f1ec200ec9ed87110e3619e4174830f0346069431384a70c0d09de7d0841d010a094c15f821f258a09dc7b08f8d071a0e3c0d096d2857f3e847c782270bce1b6c134982a84ef087c9628f611f1a00ec29981a1163909260328fa11f1e089c2f386db08b209dc3998f8d0d8e06bc13491db04910ad606080f901fe054c0b484831c0204ee21286a0824f05fc0388d71024e39cc0918f9d025704ac00c806107d23e5c02883eb1f3610fc0578fa10776008400f8f951dd239cc05b81551246380409d81d1830a3e4a09dc0650672432489b8f8f1f1a099ca8e93f9049104ae7ca8ee91ce602dc0aa8065030e3e7c09583bb07d60fa47cd8fa11f2e20e405780511246380401e8113030a1b8c7c990c9226e3e3c7c6821f04ce54747b08541053e589c299867330a504ae0c38f9f1ce63e5401c8ee902aa063495e934d00c238040b6801d014222f47cc8fa11ec2061c7ca8533022647443718f9704060f0491e890e824f) (q (ReplayFast.packedGroup 6 0x10fc21283bd034914c60388e73002a58d435d81770d324eec77f412580e239cc77481591ae2027c00a8f95240e04947cd8f9d0d4e11947cb931106d652cc7d0868b0e360be42f88fa28a0b01c4739966b0d761a649dd84231f2913ae21785051c021a6c35986bd0a623ba4bce84ea8a6301c473983eb002a4ef49d844eb83063e5c0388e73002a3e7c1ea963511f9021604285311ae102162a08f9700e239cc00a805300aa1a2c348871b0dae02140a9815b1c025a3427593111f3e162447e4085802a3e542328fa1260a3e8c2fa8f8f094e021202ac07100aa39ca2a0c0711ce600542988d710056029c2a086d522d64c4402b45418a6235c405380711ce63ba40aa8015032d14c61f584608a0b01c4739841d085e4eec70044ff80e239cc27f8d71014e04947ca44ff80e23a9473980b7002a3e548ee86af0d725b9c26cd79d1f2d129e05691b0885b527cad491dc87ab12a447e43cd83123e7c0388e73002a05ec77f8181015a3ba40aa84dd032e5b44a0e438f80e239cc00a817d03063bfc7748155032d0c0690e919b0de10ad61fb830084af3e7407dc3d71f41030e017810e810b06047c94071802a01c404283bb01863e5407d838f02a60ad420e842f1c0200d419e8d7128020f9c1e68f9d1f2e3a94251825700e61a6c34b86bd0b125b8c7cf834b83063ba212bc085018600541dd838f02a60ad420e80fb085e38047ca8035067a35c41f38f9728023e7403883cd1d4a128c04880a126a63bfc390816521ae095a19ed4b3013e480a15ac0c308ca01c419e82b51f390cf6a009386857f46b453240fb9f2a02141dd80711f320afc05f83cd1ae23e8419e80fb0086011c1a58e00867b3e5403882bf079a35c40178f99010a0eec00a8153067a3804a59809f0846480a19ec2bf017e01c400295ae857f3a947cc8f95010a0eec7d0833d1f3a0afc021803f008e38046b8834b9ec214cc9b9433d9f2a030c042801528020f946b88f97088a5d3c061808507ca3e5c02684a906963e7a0cac02f009a0054053819523221a2c362875103123e4c19e818325523ba21a5c0c3010a0f947cb84451f2a50046b8802f1f420db403483bb06961a2c38d87272db6151c42d81891f2605f477f95031f1e48642fa8593085a119215fcea50186021403882bf0942128c7cf8f9707ce0f54258984b156e43341dc43d59ae212c47cc8f9500e200540a98fc11c0205a455b90d32b32193215fcea51f323e5406180850776005415f83e71f2e5a5c38e87210d32435cb718ee907aa054c0b281691dfe380401a80a127690f5600a80850776030c1f38f972d2e1c8486b96e31dd201c4c1b42bf9d4a3e647ca8085077601c400a8d71005e0afc1a5868b0d725b8cc1b8ee8869735c400a805a857f3e540178085077600540a98fc11c0205ac0b48eff1dd25f8408742b58cea2ada086c71b0d720e94009810a8187030c7ca40c5815e005433040c381863e747cd8085077601c400a82b51f3e110415f8eff018a3a941e68d71243a3a7c34a81530e720f5484f40c5815e110400a84a1018a14140868ee9017a23bc8c386c302a61ce41ea8456821b005425383d508ae060439a92051f261af41a5810c894f054c0b489231c01031605780150e261d1c39b86d908ae03140cb42bf856a3e7c0618f9d02f23a9425082be856b0ad422dc17d1dfd0ad6061808500e20ad475283f7079b02fc01f870a856b0ad46b880c31f3a3e6c0388015000a03f4b62815301825b2c77488af0ce22ada15acf9b015e01c400a921d0d221b5c0cb8153047503160a983d481873e6c04283bb00e2005415a8eff079a35c42d08f97000a03f4b6281530186031405f8ea508b63e7c26986710a1206243758f932bce172a22dc0af0b1244ca1e6c3cd071d0f5620e84251b9238021e6c0151f2a487434886d71dfe02bc0a98196871f01c411d42b59f363e5404283bb00e20ad46b885a11f2e3e84002836b087e03f40a9816b1c0200d421291e7034a110c34d830f0e2a204215ac19b002a054c0b592071c010216042807122a23e72042c4d100e300540388f9b010a3e7415a890510a10c0600a921d0d2a1ce4378838e856b021403882b506010e6644588930b020774231856930a10c067cd80151f2a49fc1f690e51f32107c42f42b59f4202147ce80711f36005424a927f24d2582430583991f2a0fdc326800523064df415a8f61043e3e3c2f3867311210ad629989cd0fed02160388f9b090600542498f95056a1334042841d060235c42d08f971f420f54221830f10b60dfc1e685f3044d0f3624180711f36124c7ca82b5010a10741808d710b423e847cb8443061e005426683d506fe151c1748673073258ac1e6444386d61c748a986dd0e6a4f6c7b0821f1f1e02c42f386e686ff0dfcb9c889c87ab54e4a21906886ff15dc5d3430186fe0054055802f243a1a3434a86dd0e725fc41ca839b1f2e0da41b68f991f424d4422185331f463d842ad856122010ad615a841d06010ad60388f9b1f2a0dfc241801522ca35c401782b524390e3e8e88f9886ff0ef41ea8f970b4235c2042c085057f005443c4085896201c47cd801506021334042924d10cd02167ca837f1f2e0dac21f8051099a0eec00a84251c0250140218dc9010a3bfc0a9816901da3ba4032838f1ae209dc15f8fa113d202f410f8ea51ec2) (ReplayFast.packedGroup 6 0x37603a8f9900d201c473980151f2a00e41b6808d1f3602bc21e841f01ba0eec1f48d711f4248749ba868b0d2a14cc36287270e723d8420381830dfa164c7748f8f053602dc8e59193254208dc7c640dd87620de403a84d70ce2031647a8508811b0f94042c46707620dcc9d2407580e239cc04680751dfe0314700815b00621a9c0628e0100ea3bfc0388e7302b600c47ca8039011a0054042841d09d635c4988833c818b04942178f9b00ea3bfc0d38f9f088203747cb80af083a02340ac91d108ae0fa40628d70834f03747cb80751dfe02340388e7323a2060c1dd83e926a23ba46b88ff109b6438cb86850881bb01d477f8125085e3e6c20e80711ce63e5400a82771dd2019405b8155056a0b5c0d381891f260a2414b827b1f463e3c2d2826701ba092a16bc07100ea09dc0b742b5877a10fc1b58051015e00e43a89155234244d4357871122a6039c1cb855b061d09de0c181a7824a10bc7cd8f95077a10fc03a8eff015e10740388e73002a3e7c0d3819708ae055439a8ee922a60f54174412584ee04947cd80751dfe02340388e7302b20ad47cb90e523a24d0c26d83e91dd23fc46b842b5856a35c490d827700ea01c40c1816e856b04947cd8f9504ee13dc03a8eff00e239cc1fc8015243a1a2c38d86c505d2060c77480b702aa428409c427780ea3bfc0928f9b015e3e540388e73002a3e7c22081a7032e054c0aa921b01063ba46b8801d243a104c34584db0e86140c3278181029a05fc7c983070a9d069e7ca808d002a1b548b5921d1ae209dc0d38f9684ef1b440ac80151f2a1b548b5921d1ae2454c7cf80751dfe023403882e907aa1624095c12b1d4905667ca83bb077a47447cb412580ea3bfc04686a7010901d60388e731f2a00e404681251c0201d421794fd08c211947cb83bb07d63e842f88fa3260a35c400a974280eb3e5400a8f9b02b235c402580ab243a1a2c362827700ea3e5c1bb8fa102f23a940be817702f63e7c77492d91f261104bd08289052e0d1c7d185a5027a136c20d407580ea09dc00a8f9502b235c490e868b0d724f04093427780e239cc05a807482b304947008f95011a00f403083bb07d23e5c7d0836b087e05642218549074e09dc35c801502f205f475293c11f3d09de1b580711ce600e4388873127b60e5c7b08575043e1b9c0588f8e82b302340928e01007a01841f48f97087e3e541b58051077601c4739841d279a3ba403280b704ed049604680711ce605dc774815900620ac409283bb23a24c42092c071011a39cc0bb8ee902b200c41588d711f2a00e400a833d083a0492158c3eb0561068e1e08fa081534f0425486c30e4a47ba046cf950152054c0d18377011a3ba41ef8f9f00e239cc05b82b51c023e7400a80390912477424e86af0d6e1b1438c87410272136c20990e3083a10bc7cd83d1098e0e6c26584fb01464d44b878c8081530ad470080a9007a0f7c7cf808d1dd23e740388e73002a020c217849d1f363e541e8848905ae131c26584a10c763a9441f817902aa3bfa16bc0711ce602dc00a873d0e7644a435c91dd294e055416b8ea483470ad470080a9007a0f7c7cf8f9d00e239cc7cb849f0346020c20e842f1f363e5417497412d21068e1ef8f9f1f3a3e5c0388e73011a3ba405b801502a610b47ca40a987be3e7c15a8e0107f235c40d184ff01523e6c7c7842f0bee11921efc0711ce6023477483df02aa116a1efcf9508b601c47398f9d011a3ba405b8e87084a3e6a046c08d03063e7a046c3df1f360ad47008f9d00e239cc00a808d0a62059c77f80af032e11cc36a4531811a3e740388e73002a3e5424e84890fa9023615a8e0107f20f7c7cd84ff1f3a11040388e7302a6486c20e8f9507a2023422b873508e71af4a5388fc811b0f7c7cd8f9d056a38040a983f909fe486c7ca83d100e239cc01c841d22b211040988015011a022c05780b11dfe3e3c0bc826722c63a947c68f61094206849d7847309cd13fe6b880ab03450f7e15a8e0107f210bc0c18f9f07be054c90d8d710346029c26cc1771dfd0f7e1ef84ed056a38040c1842f1f3a589c0bb921b1dfe35c474f8f9487bf0ad470081831f3e10bc7ce80711ce6005487284131f2a3e5c1b48489077e3d9a15ac2b51dfe0f7c7cf834b056a3bfc1ef8f9f00e239cc0ad80311f3a10960c384fe856b0fe421282b5024d109626c837721863e547ce80711ce63e6c018842502b23ba40bc8ea5024e128429844d99f2a3e740bc8ea51f2e01c47398127294e4364a4f43df87f20ad40388e731f3a0054050815b0062065c36a8f9522a6527c26c42b59ae2027c0d1cf9d1f3201c47398d71005600540d18f9b07be015c345871b1f2a527c15a8f968a8301c4739817902fe22cc77f41a39f3a01c47398d71005600540d184610776015c345871b1f3a01c473980151f2a1224a4f8f9721ca49d443541a380e239cc0158015083a10bc7008f9507b20cf40ad815903463bfa0d2d5ad09e104ee12d827d0bc6451a018cf9b1f2a055c7cd8f9523ce1a6c3598015240e35c40388e73006215047ce813b0906152407381a51f2e0fa426841a5a3ce1a6c38a91530d2e10940318051034a0dac18783970cf2156e0e2942e8a9301c473980b5016e240209dd1e70d361acc05280310276004c0744541a3ce1a6c35980a509124774009813a834b))) (q (ReplayFast.packedGroup 6 0x12745f7816103ba47fc0cf8a1c807b01c424e8e731f3a3e54244801107ce01d47cc801500c24d3495e884d003a38043b483d70766108c3ff90cd27162174439886d2cd25c1c26040319f3a01c424b91508023002477f81791f2e002477f8ea5002212a40934011802201d47cc8f97007a1aec394937700623e7c26e8ee90012136201ecea500e239cc00a96348063002422d401180e239cc75280b500ea3e647cb844500123bfc00a841d00223e6c7ca84231c0200c498880a9024d00c60388e73016a01d47cc8445002a00f490d90d102a63e741df84a323ba0434357401180ea3e6420f8f9480133e5400880311c0200247cd80751f32111c00a841f060235c40ab80af08ae1cdc36b819702a65f1a008c0751f3201c473980151f2a00e4008808500aa0eec1f583e51ae23e5c053805722d620ca02ac05509064e9c042405580e239cc7ca8039001201d47cc801501323ba405b815509ba0154074409988ce05fc2308ea5013202b42fb8f8e813301c473980b5009a107400880751f323e541b68009088e01a400a871f0d4a12a43948f97080a0ec427d8fbf011f19cc6404085802201d47cc8f950012111c03480711ce63e740618d71010a3ba4047817f0135023e03a8f9900d23e5400484470022030c6b880711ce612241b6801507760f9c7b38f96810b02dc0aa84dd1fea01569db941c802300446b8800900aa021404797a51f2d023e0048071093e0f54254812b1f3902161f383eb1f2e127c7ce4011811e01c47398f950072002400a8011010a0eec02b868b013203c47cb4099877601c473983e51f3a529c04c40859f2a23e402980dd00e23e5400480f7010a3e5a07bc01500e239cc01c808f00ae1a2c078c58901333a9403a8f9902fe5a8c2a04055811e3e5402a8d71013223e407b40dd9ae23e540388e73002a3e7424483d9093a213204cc0711ce63e5401c80751f32002422380150776015c34586910e361c0c8f78f9707ca4a947ce405580ea3e647ca836d001201c4739801500aa0eec1f383eb1f2e48ac7ce405580aa3a9404c8f8f0ae23e8c14481d0813309ec0e84055813201d47cc8f9506da01c473980390012111c0348015016a59ac8f286bb0e5200446b885051c02037402a8f8e81bb00f40ce80751f32087c7b081a11f1a099c962824b083a164c203405580ea3e6413d83cd1f25004686b869100a900267ca8f9f01ba01d47cc800900223e740388e7301e235c4015810f0d1a1b74244836d072a0fec7f8834a81e33e7c06e80751f3200242228f97087a3e6c1f38f95030e026e0388e731f3a122403a8f99002a3a9405a934d01e23802008cf9d01f63e52004cf9501ba3e7407d80dd1f3a3e7c0388e73001235c401580a7021e1a4436b838e801306547c980dd1f3a3e7c03a8f9900e239cc04d8009002209ec7c7821f03063d8477480b702aa3e847ca853306da3fd4bd987190d6d002606e8f9d00ea3e640388e73009a002475281a31f363e54244841f034d068e0288f971f3a01c473983e707623e549a584890f35026e06e8f9d00e239cc00a80ad1f1e3e8410f8f610a8a3e54299849d091221b2008cf9f00223e8c0ca8f9301ba3e740388e73013605541a5409b80ea3e6403486a50d321d4436881a31c02455438a8015094e3e3c7d0809b1f29068e0388e73002a056c0189223094e094c8fe8f8e80233e540ca8f93051203747ce80751f3201a40388e730912030c6b88011009a00240288ea51f2e068c0d3841f1f3612741f3879a834f01d47cc836d00e239cc01c8015072a1c5c35a80e902aa242a0d1c0dd04ad03c621191e8802303747ce80fb00ea3e6403480dd1f3a06547c98289018635c40388e730912004405780a1015a3e6c7008f8f1f42026c388871b260a3e5c1f3821f1ec2151424e8be6813701d47cc836d00e239cc24480392f660e54299841d01e23d82008c0751f3201a414480c31ae20db40388e73091200e400a91550d4a48b4359871522c21b441ca841d0846380401e921b2dfa054c12984a723ba3e3c00892c501363e32061c04b07b2029c88b80c2832b06247cf4159816e3ba2092c3011f29039e3b095030df503760738f9f01ba3e5c0d18f9481cf039c7cf403180e239cc0ad803081cf039c03a8f9901ba3e5c1b884451f2a05641d38195024a029c0568f8f0ae20e72092c0751f3203747cb844506e2039c7ca81250da61aec0388e7300a201a400a86a5030e3a9405a81090312060c7c98ee9068245a20cac0751f3203747cb844506e2039c7ca81250e6605641d3805100d23e6c057841f2d7a1a942ef854700e239cc01c80751f3216f47d185d70bb6164cc05852b0e59056607380751f3203747cb8371088a1c74092c6dd0e5201c4739803900ea3e640ac8f9b08c21074092840482b31b74394841f27be04961cb84db0a56602c28440e7877601d47cc80dd1f2e111403480711ce63e5407383eb1ae23e840c181871dd23a940aa819481cf03747ca83bb1f2e3e841f8834b00ea3e647cd841f015e01c4739803906e211140288069002a02dc0aa80311c02039c37e81251f1e3d840c490870a663e4c388872d226e19e42c98f8d033a099c12540e782aa02dc20f803906e2014403487350e66454c35987150cfe1b1cb4b830f01ce0e5c1538513027211c4973412580ea3e6437e821f1f1d) (q (ReplayFast.packedGroup 6 0x4c7440e8b55046e56945a141a384824c7412086750345092e590882b09762d0a0d1c1a316b10906590824116b6249c5a14241800a27fc43b81d0846f2d545ac96950aea15f45ad8b532a8a2c820f0d40f168507464158a8d1686041c5898a8d0ce249ac5ae41a7800a27fa0d1ca8d2a8a2c845a18b55073e15f445d882a833b503c02a415d8ce2153a09bcd3b067e2f4a06fcb49106a041c54a40d5805200bc71d402d899a336c266819d01aa19cc002815909620eec65987bd0f7e29945dd847106c605740a983670516068c18e80df02fa069c57894fb06360a8c4b6918f0c56041c232813705e604b42568ebb089600b20d3c6a905be47b4a1c41a380920ce42668cb308e200145328b5b10de45cc86e81c101a649ec62781a309ee576cae641a38c6a1334337826d0b6208c485e8d0f0d4625ba0cec0d50ce6133468989d1277e2eea06ac4cd000a299433984cd02b2344c06a89d10892068c57881a72c6207040e4819c834f18d44e882ad05be53041aa8bbb0462490c1498213086e48f468040d5899a05640c680d50892037e06f80d3034e532ca8341a781a6001404c92f115e20b4c16f91d70382275206fc14102dd03562668159196611c43df87bd031a2d6c1529631034e313c16780d301aa036c4a380df03a205bc0d0917c83a30a9416780d304a6122c0b78131247242e427382812301069e0ac84cd08923bb4167415d928e036c884815d25e62d6c09894cb15e10696be48cb281d303a44bf41a3899a463c49881c1033b0784680419781b6251a0acc159099a224a0cac0c30835059e0ee85770146118c2b4888c82b312c4926887882af11dc2789273248a511a095d31d010e552a093d31f08ee49cc04c96be824b2444188401597a20052087c8bf13ed0436310862719a103ee0be8177040503c64c489e7067e265a061c2e513c203c4061800500da00749cb90f881e3001406185c101e21a1207bc85b2d4103c6036840f08164e5c0c4953281d31c0457d40c393c20a74061840b1212037613a826d00fa090401240c38186102c00f801903125d5a061c9e1098a001403640a98b6a1bda04dd1c72b5a126a003c0070fb6118a04cc043018205a407c408f88da49da042c07f11ce602203cc023003a07da02bca690b1501565c78057000a28cc0308085135601e45648675062e31f402a86712cc2082c6408c77224e0704862822718f60a2ca5f96b480ab018403c8ac90cea31f418b80051466015c04289ab18f201543388c7719022e342dd88e880f301e44908057000a28cc435819b01fa036c738407998d601e463c80610cea19c463e93a9190101e604289ab2cc231dc315808513560014519805700c219d43388c7d19020d0c8c78a270cb2070414584f718e6431403c8c7a80af018402b8061010a26ac5c7808f06720d0c19f8ac9166a19d415e88870d9e31f41978c7916be31ea047c00514660184047809915920c5c1b08657051617fc31082cd18f207047714099aad6023e03086752d3a31f2030c0850f421e8c63f808f1592187c0308c81013231dc5c7834306c2442c32b865906c609f422780ad0b02446a04cc06118fe55c404289ab03ce064a030c0051466023c56480851356026c05497f918f2018404c40a98136164c63f808f159200145198085166a2e3c97a833b22e602a41b1836118ee02b48528581038a4512054d2f511be45ca04dcc7f011e331c564408f98fe0774320861d18d502165c78075813601d45648085166a0cec1b08293011d0216042809b800a28cc03a8c7f17a22b2449880998e1a31da042c085011f19d463e4085852601d45648253000a28cc1b3918f1262070463b923d10d60ab40c7892080eb01d463d8085166a023c04c8c7d0526001451983610672221c63c805523fe31da04cc675011f31fc0ee910b19020014519970718ee19cc63e86412b36186c2d8951b18f1021603a8c7b010a45cc0e081c9247a31da042c005146501d62c98075010a19d403ac075046a31f41498005146645cc21b954d038231dc9c58c78811b0a4c11a859302c217ac12e86410bde16dc2dc85fb0bfe4efc2ce825f064e00cc23a407580ea164c33a808598fe561404740758b26094cb758c7d12422cec435406180aa31f49af867518fd01565c78575224e07040e489ab26be31fc02a8ac900c22cd415e80d70eee31ea030d5c900af19c464040558aea449c0e681c503920704a48850d0f421e8c1518629279e4bc41b780bb0cfe1bd402a8b35067647841b0836305e20a540aa951e80ab0a3c4d5831d2312553463d80d727aa184414594bf247d00f60bf8187034900c67508d6d02363be200acd091ba25bc480240119ba23c92004cf9500620eec0388e73007a35c401580150a5a01c473980111f3a122400a803d1ae201d47cc836d006200ac1dd8fa105763d840048eff0dba44a41ca841d08463804a67815302ce05648ee4011806200f46b8801100ea3e6400a83e5024a3e6a018c01100e20ec41bc80551f360234018405580ea3e647ca803d1ae20054180403d80aa3e7401e8f9b00ea3e640388e73002a3e5401c836d07a2107c24483950e221c5c393870329d2164c7d081610995015601e8f9b002201d400a83e9269a3e54210843502ae212a01ec071056200f40388e731f3a3e54244801107ce3e8484283d7000a) (ReplayFast.packedGroup 6 0x195c5c192b3134505460a891ff062e303ca3d81a72886093c0d18c0b1812267c2da82351f964c742ea41a78cea05462a281c122e62ca41d48b2682570a8ca4e9365231e43bc227937a811f069c53080a514c604ac53385b5056a29740478a2b02a2297c0eb81d913e2078429d858114c907660958a67034e298405282d683af069c530808f145629440958a432f3646da095c67102a2297c0d38a61014a298c047812b14ca058412581da834f282c0a88a5f034e068c0eb97250462076453290a5050627c20ecc67103af299c0eb89f1034e068cbe595f91416164c0a8812b04a642943ab82ee83af299c13b815114be147c0eb85b104164f5a0ebc1a72bf2299c8dd8a42834f023c0a88a5f0a3e04acbfc923f0d82091453385b1034e444c532862f03ae0af448c8beb06f9075e0a88a5f0256282c0528a632ff2299c11b89f0834f299c5058343046627c2047c0a514c6054452f812b034e598452e85810b06299450d81d700fe023c26693310f2255fc309824303b108dead0949d09aa2982047c055034e0294531815114be04acb308a5d0b0229940eb867114ce282c11b89f1292614ec258808f14a1075e0d380a514c6054452f812b2cc229742c18a1b0b02299450581d714ce08dc4f8831706be1fec401894d033601544948e60846f0d0c31286570cb216d453085732f35075e0d380a514c6054452f812b2cc229742c08236834f09045058a67034e27c41a18625014a298c0eb928314c1075e0a88a5f034e27c45338a0b0256075c1188245052d075e9a29726834f299c0d38a61014a298c2da812b02a2297cb3081d714b9069e533815114be442c53281a70a7629420d3ca67046604ac0d381a3048a535a0d3d10b14ca164c0a8829b14be04ac1298757062e069a14dca0b02560c940988135119a52bcb6c40a5814a19d4532867303ba19d4a3b8a64814b02940a88a5f0256598452e80a3253d076eb308a5c814b04ac0a88a5f03b619cc5338daf03463a8c11880a52de627c2052c15114be076c31b8db302a2297c31b812b03b602943398a671b5e068c75182310a3e282cb8d82a12bdd0296515812b02a2297c02a966114ba19cc1c6812b02a2297c0ed8daf03465bd41fc8ea30462282c1298a672bf2109c21583252bde029430294df091e47ac1b141db8cea19cc533958514c905460a881db03ba0aea0edc15105360ac40ed8a64856319c414dc15105360ac415dca65056a19d445b42b5a88604aa158c12b0af605842bb8a63048a0ad214dca6714160a6c15842b5a8fe2972158d49d13e10a6e0d197cb141627c4533834302a2153417741518a8e054414d954b14c90a6e0a88a670cea298c505829b275227c214dc67514c605445338a0b2b9251440d18233057a4a5453041d78152075a119c12b06721b3cafc41518ce24f44532412b8536298c1198a5f0256299450582bb14ce18842dd93a90cae27c419c81512bf108ce15d812b14ca19d41198a0b14ce0ac44b58a632d6e31d44f842338562173c53185b11416299c0958a6512d652744f8831725660ce411995f885630a6c5318a610256299415a89f11416568415842b585360b7c5318a6114be0ad452e865b12d50b7e0958a650536298c530867114ce16d429d8a432816294215ad31d05690b5e53195a114150aee0958236856b297c0958a650536298c15a831713e2282c9d482b0856b297c52186270536298c53085b30a2a25ac0958a650ce2299c2ea903b0afa286caa280550cae16642358339046208d43038a5b03450ac63388a66853704ac94f41db8af619cc531412b8256076c52f861b0ce628e4531412b83b6297c30d812b22f629720edc96b0ef61df414d8a5d03b627c40cf861f02a6282c1588a6706864c04531856900aa496432c8a270cae0d8c2618898856319cc14d8a5d03b627c430f930114c5076e0ed81dd2e1e51da14dd1ff0536021c1c081db0ba6546a0edc16103b50a6eac28a66852f5bcc0d1427787522992125ca2b0a1e092c12bd1230bd2107c29a424b8b6a299c120c671049507860f082410497076c5324241a60e0d7c50d41e1ab6a01520ebca43119a075c0f0805483af290c2c9974914ca19c453386230caa195cbcd986f08ee075c2858918846f19c453241e1a61a200a0ebc65509ee44742cb41a9acf60c8c93884fd0c0a06a485c8e9c83a307244ad41a7841600220d1c1a723fe2d4c0e881a316b507460c9800503a227fa0d1c1a316b2075ca0641a7832600144ff8bd1034d075e0c9800513fe204c0d3c1d116b5068e0c981a316a619d45ad819f034e075c9af8b5483af15a425a41a78cea2d6c0c990af1519068e0c98a8d000a23b44ff419383462d6c0c9835f000a27fc02a81e11055068e0ee93231685064e00289ff0326068c02a95d51055064e1208b210382069c5ac81930afa4e2c5aa41a78382068c120938b16aa19d45ad8d670ca1064e0e08b5903262d549c582408327064c0e08241164248f45ab85b316265534acd85e90462261c22a98091659064e0d381a300aa2c840c984b31685064e47b81c103262d6c0eb824116424e2c5aa86750afa2d620ebc1a300aa23dc07181c103262d6c0eb8e890c963a0a0ebc1a3059203f20c9c1a300aa09046b380050326075c4ff41a383462d6c125800513fe560c12041a384822c8433a81a3062e))))) (q (q (q (ReplayFast.packedGroup 6 0x151c2a682052d16428c3e6800880171e6400090af0352164c006800b012e02542e487550d7a45bc0ff82ed09420d9408542058002187c320935f0a9a55a4102413f80020b943db935f05e6093c4768673027d0bce00082e50f6e4d7c00287c511da54fa172c001056606a417287c9000a5fe4a9f876f126223b43e242e583520acc6d786730ee604fc49888ed0f8d0ace15982e50f2a0bcc339879285e7000415982e50f0e187c3208795035216042bd878f0f6e59843f042e5835200043cc82e50c3e59e432081f9283604fc00286732e1a1e042bd87b685cb0014a0d8774857f0ea4471861d0f55093e33987c6840b00143bf41a9800201960b0829b0c89018e0ee8888800300043cc806500c6057c0c78762800300043b2413f800a1e12034c005014900063df867100021eb403280690f8613a43d240678392023a020c0e100a9000633882bf008200043cc86750f861dac3dd8c750f15010615e83532bd100063388001027e378c031806900820604718404180d204fc0318001008239241938324808300040318069027e0c3c6f181811c620c040bf8dd5064e39140d484a9094238f47218e3700ce010498e985280cf19d42ed404180c601a40338e0d001a02542a385651c06391c1758533040a37f489c92c10d1638649108d3f0082482209fc327061e0c04000824f05ca19c49ff806300ce060470483050cea60242ec813f05e50c16033806327fe05fc6e78e0f21ca382c25481a885e7103448442e580024ffc0c080630002019c70983270ce2383c18d8e08849f0c9c18783010002018c9d0867105ca18c4317835b0f6e4d4485182f3049e05fc18242f3864e19c4000806500c637946f3831b1bc10b96193830f06024e84338800100ca018c4ae97a905ca4f64b28833b1bca379c0b98de10ca65854179433ba7b25ea4338830f000205dc9bc82b305e50c161a0833c85cb0c9c338830f060200048728305067605fc0c0833d05ca1e621a0c1a900c60c6c72084a91bb50cf60318e331c5e374c25487a486770c9c338830f000201940318de51bce0c6c6f096331bbd0c9e18086710a110c3e1808001061e19d4193806500c6019c0a08ddd2db205cc122817b0836500ca31957f09910c3e000830f064f05046f143259c8a0c6e32987c2861f0c040008417048a05049ff430180020afc0a4817102fa5182179c79528361e1215fc671057d0b963e182ab867e068a0d4c7970f560cfc3c6409382e205f49f140018ce20002045c24506ae0cca000c67500ca019c3e1800105561e62000c09305ca01fc3d68001035213ec3d2400180fe1e7c0a9808b000201940339265171a091415e82b70f660ccc775878b02f6023c1c681851dc24bc4a8f8e8a85cb01a403387bb0f860afc1ba92610f710afe3e182b38f32019403382aa835301943cf87b90f3a1eb2049c67100fe094c0458093012a01943cc879f0f860acc3d681a90282068a159c79900ca019c0a482aba4e2068a127ce051c9a155471f416788f611dc23c82e50b0a0092003c167000e093c25e883c849f001ca934167973a001e0038ad705e6001e00382bf0146187c295863b0c864bd425e81670732093a003c2ab033e2f4415f82b30146001c4dd82450fa6023c931860f0ab90aae0d182ab15ae2f442c980070c3e10a48dc42ab83460bcc15582bf033e18ec9af915f111a193c2b486768557041c15542f38c3a42cc40b42bf81464ab42c082bf0cda4934620867324b2311215fc5810aee0afc3778054857f0afc00382f316662b144d4833b000a236c51842f3857e2f4431d838d05e655d44679531214a5a6465642f3871a12d4aba42bf80aa1bbc1c68bd10c760afcaba95311b5e32b215fc0070fe255d2003c0070602028a003c00726be0afc18d830f1a1615a468a858105e50c6e18d80050647068c7b5808e8637186418d88e3033d0c6e002830f057e094c15682b3221607742bb8581011e072418d856909190c6ebdc8aef26ca2ee2159c47705661bac929952a857f001418782bf187233cc1878a67057f18ec18d82bf24b10c6e1d48931119e4962188c431087601ec1fa430f800a023c339970703ba11ba180c1dd05e75c1c45a42f19cea3ab408b8d7685df0a5c04742d9aa0e023a0c5c18b05b10ba63e6819b1e620aec0cf94c280230d6c00842e58046149c12189b285bf3c9c79885331df10b760be817085af088416e42bb8892224a15acfdf1ffa0d7479441b1a9b6544c66841af836206bca6890ec807f127401f848482070fbc08142b18aea15e4605429babca12c40b08005251a550a14bd0dd03450a0e002808e84ef230c22e90e0849f0dfc45188970497160468442418fe61e244c9423f81c250c211bd173034508ce0028a06843b45dc0aa90dc84270c840c0955681a3034497f8047090908360ac949883c30c5c002835f0111076ea6693d48257289c14a812a832b065420a41d98a460832086c61b021903ae2bf80ea83af54fc53f41a78a4a22e20a8cc05155a14f40d38151059208fc2a281c105a6034c6b188c482a3151428b91ff0baa307430481a702a20af40f381d703b240ec7f381dd0422342495d979e83b308741098ff903ba34246e28f9083af302c0eb8b81052626820ebc1dd10b1069e0a891ff0a8a19d418b931d183a302c31881c103ce1e0c19c82cd0bfe) (q (ReplayFast.packedGroup 6 0x11140fe8b83051e021415e80d70466301420f81c1285e0922042c1fd088a00145128233180a04ac20f8b29054a19d4605942f29220b3c0e080d305ca02140b3822285cb001451282e510a10a3e0fe8445157207f42228005144a0a8c5c1862904663014095828f1816524494492f1090e11a4069849b17e10a3e0028a25231e0704c2d9721165108ce5c6812a83fb07f42248c0b0b7618840958005140e4ea432b89eb06721b3c42441fd889208cc1588c0b0b7618840958253285e4a8c32b8655038a209c2f5804f050a0d940ee8001224a07f2119c12b171a3012095c12b23fe107c0958675181608cc1478293088a151c2ea8c1d061e001455693a9144a10ac48a82ad2e2a2ca2187c41f0cea302c29582e7000a0c5c0a88a252bae107c3188005200e1e0c424428f825608cc22289a3083e19d4605852b000a10b44b2412b980a111420f844f02560f744d1412b980a11543b3844f0466107c05d867518160ac421e85bb0bd60a3c14a812b224a0c3a05dc6210a1a4f3ca4e92f1068649ac9b28363144e02ec2e385c5022a12941a04455980a113c1ee841e889f08cc0028445144a25942248c0b05622092224c675083d0d962dd86210cae17a432a88270bd60a141b24233883e26341198c05000a281c1eec3dd0cea0ac2119c233083e19d46058445170616ec29586210cae0544173918f150a070429f923d0c224a545bf44458ce2107a221c4b12bb2214221ec50d0b7618842ab844b26d110b6000815088574bcc42842578a1e095a20fc42b181a107c0318c0c885730340318aad000a10a6476808e80034ea4000410ba2e60704bb7810a884f4bcc449441f800e30121fdc4a905e50f7e1ef867119110b0e16197ce87bf018c5e891ff00c6001c2c343cd853e1f34117408b8282022a12cc06302c107460e883cd24690746316860907f6015412c842903a2109c1ef82830c5a18cc6848617083e50fc664441f8c5a18cc68485750a1a0a8c30b97e30cb611ac4de944f0ef224da12cc62d083e0a0c214862d04b110a6316863515e1109e31683cd00aa32cc62783d929c634021eac6090c1a0f521fdc53d1a0107463169561050618cc684863503a20f6421283fb2ac223fc56f44258a1a145469141d183a218b43398d12883f19cc64d41d18bbe18b4ab082830c66342431a8617083e2b7cbf18cbb0c5a510c0e88ba4883f18b4ab082830c66342431a841f07b2340220fc50d07f7469457843df8c12182c9bf866724b90f66304853c87ab48ec334923e879b18b455b43bf999a26f4af18cba8767068c4a381972212336a0cbc197011d0ea66938f87250d0e9e01684d284ab2d8c0e48a02840b381c10282551c290e76a15865d001d07d600281f50835077e1e18cad03be3eba1cdcd9d1da6046c7a54399827e0022008c2bb00210e5e0c296a4846f08dc047439582ee50da1a3d49d26ca113c1a182a306c20d8c8c790ef015a0d1a14dc063000d077e3a481de83bb02c4220830e825718842dd85750a1a50bc417855880c7238c30e861b000a0e540318a47263a2912031c1dd0c8a04ac14d970f072a238c0318856872b0e54471861d03ba191414d812b000a186cb878a46872b0774322829b072a5c3c095439583ba1914471861b0c3a17fc2fd82cf0962034c29a8489093a31b2095c1dd22164d6c32240638a8a07040314001800204aa073c00101cd0e3e00097888703000433d42e380020b8a1bfc00123250666000819886f30004356409d800202721b9c0010dd90dbe000913486cb0004b54434b80024f921a3c00126f50d0600093c6867b0004968433b80021a0200bc001002d0c9e000867c864b00043a8431b80024552187c0010d550c1600086828603000433f42f38002459a176c00122350b965c1891501b60b3c86e82a101ae2ca215fc19b0ebd0ace934931d288654e446184d683a307448ff8cba83a333344de93bf031a0a4c0e881c9126e0b4c13180d300d605d2051c67119b9023666e808d0ce63362046c08d2886028c1598cd282cf059c24d42b38b023544320424f805a1272051c0a319b9031e01683192a49028e3388cda811b33743388cdb19ba023412780a3056618d415e835529960afc2a28db1018e599215fd32719a50ace9938cd302c347fc5e840a382c2270c04380a282c31604051c6410c3a26e2046c671049e023415989c719ca2d445d781c90526463c84c942f15ce33c4b878d08811b19c412782b301464c9c5d587af169a05849e88cdf0fc20234670416182c215ec3f08cde8147270c15f80a326be60144e240a381464d7cb8789c4857f5d244dc42b38a8a070415989c716a22ebc149909923fe33c2159c5450382021c4444259ab7e224a127c0050ce2296412780050b0215ec529931d14a9093e338800514b2093c30e8a40849f0014338864114b1081670386b104b23da20adc1210142056c8d441ff893a135c02f896e835306a47f385e7205d06a62f085e31fc104fe81b85512035042e9c58d08812f3d949499282812b513c2ca9448801b034c042400b8a8a47fca9c955102ae12e2000c0010016238c30d87b703525c3c00082bf001706a48ff800d001600043cc878b0c3e19042bd87b70b020acc0d4876d2ff25a149a287c6801b1e64937800b8f1606a400087990c76187c320813f068652749b285b10016) (ReplayFast.packedGroup 6 0x3c02c8d090576066c0488dbd074e001402c87f5007e4cca094c5e90751049602c800f025e00143fa812526660d7c1d38508824b1424002805f043604a407c4091800a024401f83e904363d2c7ad85511e1502467a38483083a0eec6b4802f012202640218ee7090a315c0f4839b1d320dacbf887110e321ae43938695268e5e4c1d18f53080e10bc7a840919e8e00bc20e84391bea4d449b381ab1e950166002810d001e006c3fa835f05ce0eec2a3851f0c6e5c3c10596532f2214246de804700860aec0cd8d691e163bf46fa809f0755003e002810d06be224c24e819b0576003c0f4970f0a1236f4092400f86be04340978059000a0aec0cd8893001e065c73340598936184c24e83eb0442086c0ff843b2e124562007c35f0936182c002810d057604bc0cd889309060eec0cb88930b2639940ea836b083a350c01797f10e221c64393869526ce0164bc9800f0122062c203842f1cd10756032889305ce0bec17e817f030e065c7378e5d1cae398c26e8dbd119239a433786e90b4a397a0caca4d01b624da097c00506be224c09782bb0336065c730412f86be001408687f51126120c20e83bb01a6065425884930576066c793819d0086583c07c8529016602fc0f48f2903aa014c09741e987ca5cfa0eacd5f005e3a4c17397f10e221ae48ef8fbd0a12062431a830a833b3c9c241841d077610ec6f683eb07ca00d46af81571e51065600287f5092a00fc371820b2665055e0ea97f0824b065c737410d821a0d7c09282bb032a224c00283b2824b04340ab835f024a18dc2ee82770ced0496002810d02ae066c1af82bb08ee49cc0ca81e924fe1fd40ce9443024a080421d83e5049a2444124424d841650f48f68d31168a09bc10b8f32849359cc68485d51a623d7c7a782491e1d080600281e90132010c9f19745309e0624a1a4125a88600140f4847724e61174a2d829d008617e4ba2984f040204920cec10d06be0aec939819d222a516a0abc10d032a0d7c15d824d02ae19cc0cec0050339055e002927300360a2c28381572c8d0a2e93980050132141c9f1424d800a04341af867305da29aa086c35f061e213c086828b074d0436187845d2962516c086927308ee07a4b1580ed02d2615401293e3253a081c0c485dd0c7a509c183410d86be0c3c22e937d2a7200148e181950a1236f487183f1021a09347e4903720220b6c2998f7500f2106a086cdbd08ba509c2d8841b0b1e0434684430f86be0c3c33b410d821a2082187c35f05160c3cb9a835f05160c3cc2a8005032a09341d38495093a1e4430780d3040e06fc189c1c105a6023a187c3a706310c2603f80c7051711dc456419586be0a2c0ca807f2cd2516ca638677272a0e9a0cac005057a0a2ca21835f0fea065433b82ed0c6a0d54939971b05ca3f1a176c7f52a4a01f41d3848485170d7c00282ad0fea29ac0cac19523850676047835f24e6034c23b89d11a260d7c76793bf2ee62f120b3c43b08720faca6340ef810e4c74ac5408da8e6013a032cba900ca0a0a03ac57d009d019603a8065061101d604681c9110a575403a918f15c6059c176408d811a193c4428ca1051603bc44282ed03c20672184cca1011a193c442828b95c610640c9c2a321f501960328cd301df510c4e04065861e019466e829306c20cfc19c82ed0c620c5c921819280cb0c24671830f19ba094c176931d19d2019407791ff051633ba032cce32caa0192187c67105d90c2633a82ed99b60bb45e891ff19a6336c176800685eb01fca2d84d70d461e42176c06319b50b9610595ca856307243a2428b846a16fc5a3419f8716013a05dc0ad05d9028e05d834680cb019433a80a280cb336c0328cdb23fe067a111d2e52511067e0318069033e2b92051c0a3110a0014047893b01b60bba051c28b044633645d48005011e0004051422384462b8a145c22315c6336c002842900d1088e03182bd19b618c41a9833102fe0c5c18541f9896250ca077c675169d01a600282e700d2067c48180ef141901a630f81f900d21904002854705ce067c31d857b0ce6015c172894a80d30b9c0cf806912a6001453882a325de227a0fcc06905ce067c49f8005011e4bcc8af40698c3e1904173863b144e0a2c034891b03f20ac48c7406985ce067c11185df00d1088e513834304460b9c0cf80050c76253c0eb82e5a5e6226a158c1c1062501a60348cfe851f0154a26808e84970f4402742498aa20bd2119c0a706fd088e2f1911283fb15d412541dd89124372042c0850b7e16cc694412b9a322a9c68d4085900e3482027c04f180e021498e8c04810b04ac042841f02cf14ac0f04151867e236a095c085083e0c5c20f8283009e301c02a8443219902165bd8167155a013c1a38282809f013c0b38085088a151c2248c0b183a514419c8a85025608c45a3804f02ce021455993a916fd04ae0958445010a151c60e8c0b065e1844a208c05056250bca8585ea809f059c0428449181607f40278b7f2b922c9415e8445010a151c60e81670c42195c19c8445010a151c60e841f0c620b9c0b38621062e054418482b11051013e0fe8445010a151c2248c1d18160b9c0b386210a2a166432a865705020544158882725d64a8c2f5804f27ce44940ee41fd888a02142a38449183a00140b3862114c26194424865682cf111460740858256))) (q (ReplayFast.packedGroup 6 0x10e41fc9333219a002c10b827500225cb42704011833601946a680112f361382008d2f12efd002e1a6822904e60a7a003c00f00160014008931d010e001c075863e8023003c034800b800a002a003c007092a1274242860f2681002e00580650022003c02183a700b1010e0038893001e026c01f87cd057d00b654182a516e9001ea9c8057093a12c4007802d000e5652016c04300ae00b424e4043801e00440058509008501660d18af119663b7c68b40578022002c00780570a1254e4021c04300b101a600380cc80b30d6c03440578ce6015c02c802300f6090c2fe980880f7003c04d829f018e03443e6807b1d7a3ab4689814505262eea068c00f000e54e4066c9cd2b29031e00784b1005a001ca9c9594805b002c0164057aa7219cc02b407b834a224a02bc00f0016004402c802301ea5cd45e880c7092a182c03d81f502d605a4449809b00ca10c43e6875f07ce073cac3805701d634241df8171084a041c1518e8d09be3ae203dc0230016549202cc0f301da002c007807b08721e441fa80c700f60162021c0431b7901ee03f801101e603b401280f5041a1e443e788a1001e0b1c066835b0016033428484b1001e026c03d8615145a14848e185d5179236f469881a51db90336005800f018f2f441d3407b801e18e45e8931d0016142400780111b7a01a63e688cb2005010e00398528023002c00880431f7e01a44b7807b00fe0ab41a48181058501ee0ba952502f60d22034c07b028205ca021c011001603b407980310f222284012804300fe0ab4206866b20f2259a021c011001600c407980ed001e516c21c83f50cee2f44063403181e6008c0189525048e084c161403180fe05a416182ac8023002c0088509001e00c46de87cd0576066c797403d9d9e023a018c00f0022587c5b08011001e001c8ff89cd05a100460078011000e00c4a21806915d100c60088673006210ec0078007000a026c3e6819b007a121401f875f0086618424e404380d2206201ecbd1000e0f948ff82e92e0a00f2018c00f00222f4400291590062056404d87f50f9a066c6a9849300860264a958685066a0cc42d3865f0c2900f603483e28063445424e4011802200c48ff8d0080630044002800b1a0200b40684011912600140058011074e125424e84850c26006ca3288408023002c12780110062166c8738b02806300c4002800b008600b424240319a120014a2d89d11a260056af1808e8023002c002852b001e19cc00897252ff2091c1d3849d007e19741e64011801e026c295800500160e9c24e8485007e011c5e887cd0576066c79380cd0061002e0058011007a005423b92730fd203b4a698e8e807b12640058011001e2f4493f8159000a49cc0698477002a1fa40768e8f05420b3c50189f7149a4ac450940158932003c5e8927f02b200f43e682bb0336069474940118932003c00a867701860ae400840cd8a660ba200ac01500fe0166a2d8676802b49fc2e081590932003c01e8bd10f9a37441ad8eb315e220c406f81071f86332411a89bc80171264939800f08ee001406a8639021a002c3f480ed00b2049c04c807f27c613d42e081890816177401281b9019a0fc4a13801480b3516c02c40cd8baa2f443e680cc80b3035433b400b801e035431c8499000a49cc3fa801b01f6002ca218b4502ce24243e688548017035424c800f0c720014939801b08ee002c5a28fc70c2a0b1c0a68499000a003c06a863924e6002c5a2801b08ee3f1c30a82c721f24f8a005c0d5093249fc007863901f6516c00292730fea056406984b1007a151400581c103da059c0be8183031203bca998a4900b103ee00292730086613ca21911481ab0354a21953901f6456409240fb81aa1264a9c944324e60014005800f17a205f493f800f0f9a0aec0ce40d58932003c5e8927f08ee0a2c06a84392eaa1f3407d819d06120aea06ac499001e2f44145945b1a12001493980d302e20354978805681ab49fc0ac800f093200145e88d090516516c0948171020e00f4241841d077604bc1fc843507d60f946ec8ed51da2355c06a815682e303a4583942f15f504be0078499000a0a2ca2d8bd11a120ea498c8a611a46578c4f14129877e2932008cbd10f9a0042093c47724e610bc27a800501310496939804308ee49fcc3581e901820fc421784f4821b11dc9a880c5249d01662ea8d3100b20b4c53d40599aea3c5c08d8eaa801f018c002810d001e049c1af8059024a10c4a58866b30aa04a468483b9025e19cc1f885091b7a05c4307966320f105c60b8849b01da0c441038fb30b4a06fc110839882e3182c85682070a5e3ecc11085a5037d04be093802d0ced04a61fc806506be5c3c2948dbd08d21382092c059021a0f94472805907ca0fac22e8005021a003c09391ff024a126c307812912de081c351829f045200b43da8f06825301ec0f5412581a603b40799079062a001410386a3053e024202cc005021a003c093835f23fe125424e879108d2182c30780d3040e1a8c02c845108ba0a7c0928d09025e0d649e2817f02f2061c0b8866f00d610bc2d885af046204a402b977b282a349c9238bc482530014094412f80ca36f42198be2824b081c00281d907ce0246189822880b304341af805913365c3c33b405986325dc2007c10d000a049c086812506be0b9c2c98893025e) (q (ReplayFast.packedGroup 6 0x4de3278171026e001412488d903ad0f5e7418e7907560edc73d416982d2038c0a2425b9c4a3f8412d8f7087a73aec08a8f2a87a340ac26e8ef0879f0a740ef43cb81d6125a1e0c31301f60cda1dec3c120590b1e16381a487770eec22c405b8776016a02ec3bb00b90afe1dd82be874b0eec1d2404f877a013a1e3c3c7009d0f26229804e878b0f1402743c18792013a1dfc3e1009d0ed61e7804e87670f4c02743ab8782013a1d4c3db009d0e9e1eb804e873f12ec027439b873e013a1ccc583009d0e2e26d841680cb13c4032438989e601921c3c4f500c90e0620780648287050c032414d829a01921bfc4ed00c90dd62088064829f053c03241498292019219dc47d00c90ace23f80648137001c04d41b788960fea0dac1b5036d04ee33a82b2806700cc09d432187be322a187c0351179032e16080ca85fb52d412c42f7a63a0c4a176c2fd05b10ade021831483c705440ab41bf801659c209fd0d7067503761c4804e818f0fb41e5804e80e33a8c189400b8ce6002a036c00500f9002e03680710672001406e80c703aa4db4005407186a606fc036867305da078c09f83752fe601c4209413fa99e0aba038cea326a2062431c8313004611e42088a2d041e126c18782b705ee04fc03842ed9d460c4c003804f0b360704a2195c1066d01b60df950d00da06fc17691ff066e3a8c189850d0382033c29c42ed80da070407a9443066e085c9fe805480db00140bd806d03025b62036c2ed08ba0c840c4806d08610c862cd81bf06421244a5542ed837e0bb4a3f833685db013c0df82ed01ea3a8c18985790a1a14d41c5805485db164c339837e837f0a7412280f50462510c19b81bf00ca48cc1fc89e0837f09140df9443066e03d411895df042d06fe176864f037e013c122832b02f65b64002837fa88601f419b808f00aa037c1c5943085db19cc0d241bf800a091407a823128860cdc28782ed08ba06fa176c24501ea510c19b850f065608c407a859d031226640328401042d06fe9818598835f093406ec0c7034a09bc17686230cb24d9419c82e503b1031e27b9795061d030e1bf826e80fb030c284806d087201f421885f7018e007c01181af01b9031e00390ad19f1024e04980c70363030c284806d2cd1031e0638092828f051c03240c7834600340474093a8860cdc0638093049a243404780a511b606e2052c0a303b1024e04980c728860cdc0d281d901460292049c0c7036203d4a2183370a1e081c0ff8b9d0546024ca33806481270524a0980930312061c18a87cd0666041c134965c818f023c07a9443066e143c0638381005a06fc16682cf0382034c14e826d0462489c0664381818e093416dc1510345031ea2180f5066e143c16d82bd018e0194187837f88e2430410b42db81ea08d40d582590016054413982bd018e019418782db244e1b34272437da82601921b2c18f06290d361a2833908da054c1988131256e48c485d865306ba17b41bc80af0e5e0e04a74823e868313eca5a95ab21f9037e06f973a866f037c680402d81be00b20cac0df0329095606f82548217037c085419781be065a087c0df021d0c5606f88928363037c0d842d981be0b6209bc0df026d03a606f80e88577037c15d40f181be03c2189c0df1a11098606f82608623037c26740cf81be033a187c0df1b790c2606f9680860b037cbe142fd81be1f8a17dc0df1a790bb606f965a85d3037c3f342db81be329a168c0df2abd0b1e06f88c8857f037c2c642b981be1ef214dc0df0f4d0a2e06f8c6e84ef037c666427581be2b7a139c0df169109be06f8cb284b3037c526424f81be2c6a126c0df1775092606f8bd28487037c560423581be310a114c0df1711085e06f8c4e8427037c48f420d81be257a104c0df1181081e06f8a128403037c50141ff81be2a920fac0df13c907b606f89d083d7037c4cb41e981be279a0efc0df1a25076606f8af083ab037c5eb41bf81be31a20dcc0df16e906ae06f8cd0834b037c68b419d81be327a0c5c0df131105c606f8b7082d3037c541416781be25fa0b0c0df160d056606f890682af037c47d414581be258a097c0df137904ae06f89708253037c46b412781be24da092c0df11d5043606f8c9a8203037c21340fb8af2013a07ac0df1a1d03bec11833681db55940324085810a04aa075c47700c9037e12c829b30790356370830481a31854360837d0d8209145f540cda4e60192063c4770dd5026e93d937d0bee1322048c3b523a25bd2043c1490a0101ee190890880d313bc0324063a7c6019202cc2e70b3e1fb202bc387009d011e259804e8087063c06d88dc806358f48b9401b950222c4667940f19390046808900b09ba3bba007c75307de013a005c00b174900368b990dd03820032005c063001605845cf400b8c760a6c5d24007800a001c3388007099a4cc4305800f002200c400d835b0cea482c284860f2ece034c3c880430412561c9eb804707ce002cb3492010121002e10494c7085e002c0e08236808f003c003809b2ece2a7421d4043800e1334998801b001e026c905850908f219d4999821b0bb600fc1f3973e807f0d6c2a781de8063001c26686f92661006e003976701e64cc423c920b0062588a008c0072ece4cc4305860f2dc2011c23d84cd0036040401f800f013619d423c846901a6482c03295452afe) (ReplayFast.packedGroup 6 0x19cc10b824d03da023c15c826f00de0a4c238825f06c2465c11881a10502071cba691f5048e04c4043409b800a023c00a810102ce0adc0ff408783220ff42734015802a068c002808f01ea19cc043809b298208c4469807d065a0c4a04dc00505b1021e043809a81a3034c066409b800a065c18a4095800a0bb200ac09b0346034400a8005011e5fe406c8337012a07f41224095802a00140478673041a092404a810c81a30054002808f2ff20c4c1ea86a90ce60abc0e0814101a20cda04dcb8d03460cdc33980050136023c35497f9048a07f41e781db02c1091600286a9011e0cdc89381c1055e037c97881d88287050c0b7424386ea00920dfc19b05763cb20d7c49302ca0f440344169a3a2553a0a6c14d076a0f1c6c1414d877a362205dcf311e66178c78c407d86aa0b92036c415070d002e0029443066e19dc036808f001602940a6935480f719dc03d8005035d01b6036807d034901b633b81bf00f601b203ec24d00aa19dc0058169057a0cbc1189443066e01ec07a807d0262571c2e1850f0b3a100c2ef8253256e194c15c836101760d8a0dfc1bf0ced05a60029443021f0f7c19b407d80f603d433b800b28860cdca0193550666023c118810f00fa090a087c677010e510c19b800b28064d54047833105420b3c08782e9014605a203dc6770016021c122966d24760b14133807b053a21a2133c2450be609b20cec36506c504960a28125000205620b4c1690339099606e9070844b030420a8ea8823f3aec814811f22ca360a0b8c323066d03ce7b5833681d33dac0fa40d987aa034628c80d12b2e48f205cc0cf26dd019e0439655002f05c419b80e9044a009c00a809b000a036407980672ec60ae410b808f034a0b34c06939d0e8a17fc05c82a70706005c24e82c704de1c942588655260a12aa033c067066d036600280d8848f09349df81de844b03a404382ad000a026c112824701b3015419b8171049a03640474225803e008c2938224848f0cdc0b8808f215a3b3a074c0e9002a026c16388ab048e001c3f74247800e005433b8087055a0f0475196f5048e10343d4860b0c263db49ae4225804a091cbf485ae83a3072417e41b1800a081a0bad4b5025d040e0a4833081b3005406c83390206029206cc015014a026c0e4918f08da0af4081836306c21d1416982cd031a02b41468393070a034c06c80e1091217fc1538175066a04c495b9231088e38441c7836f095a0a6a0bac2310656601ca0a4103857a026c043815306620cbc098823102ea0cdc0e48745086e4adc1c68393070a0a449189415055a111c03985932acd03a604382ad01d20a0c00a91ff066e07b40e480a505a60af4069953c81d30a0c04382ad01360054098867723fe0cdc0f68055039211b43a284e7033e0fe48e1409b8292021c15680e90586026c70e93f9004a0624076409b82fa05eca6e8064802b021c33982ad0136099c00a8149058603a40d8838126a209948ab8e1708ca48f42698102836305240d883870cca5372074c33b06ea0e1a00ac08701360b44133952d055a08941fc80150c2216bc11880e9010e19cc156822507f2005430885af04620c4200ac087055a08941fc826703a20cc433183130ce6001400a41d185ba021c156809b03a2091c94c82d10ce604c427184f70cde168c11882672a5a03a4188c1df03da564412642dd844a0fe404382ad0b5a198c1974225844a021c04d82d1055a139c0988333066a184433185aa844b08940108db1010e08c404d82d104ce54b407442258136021c16884e7026254b413390a30ce62f7ca958e170449005692f833703be00540f640e9862619cc0028337011e159c0b380e902c242740ff4225a2ae0a7c3e6822484cf026c0e88087055a5c948ca83f904ce0b4427084f705ba35741948a2c85bb021c04d826705a20ab48ca83f905ba54ac5ef42dd89c2139c27b81311aba05ec70e4267810e0ab433981752e4a091c8ca809b2a5a05241c083750f960c44132805f079909961a480250cca03b20bac0872ca9026ea968087055a19cc002809b2e4a47fc0478337046205c40e4843702ea0a4c8c7816082eb24c40ff4171810e07b204dc087055a54b418982830136059c15186290e1a088c19b409b8506021c156952d013647fc19b409b8626021c156809b0ce607240a0c50d285e0584bac82768137052407583870586494c1ba9622810f05c4a96817106ae021a045c471234a0762043c3dd046205041328267010e05d404d808b000a023ca2183370486052416e417587ba08c40a0826504ce021ca21808b000a023c306833107c6052204dc17107c219ba043c17128860cdc0458593000a026c0e880872e3e19ba043c17d2db2021c0ba414187b605c49be927b00fe05043398005066205cc1628467000e4aba1edc3dd0462022c002808f28860cdc1f181490662184c1ed43e3866e08c4121c50f2466100412195b904690f86a2183370116143ca3483dd82820cca045c171011603d20b8d443066e0f7407a850f02e2052433b800b0662184c1c383f929510f760b88149048a0ccc005867682e319dc0b881bf842e510c19b800b034a0f7407a81bf0d9e0f7e052808e87bb1004a5d826e87b7573c1c343d187a24082196c5b303bd06c60a4838882e319d40058aed0cea002c1968673036102960d280a50499)))) (q (q (ReplayFast.packedGroup 6 0xf419b81c9301a1d1416683a7270500b60d5833f04e5003603e800b005a003415581a4805b018403e806f058e001c01e8b9d03aa1d6c8a1400d80fa002c0068005011e01bc0168051034a068c8e6812680df0014030807d00de01ec04780eb066e018476781ec80df0a0c03e81a5034601bc19f824c80df01bc311826e80df025406a405180de068a024c07d001600b4028806f037252d4139402d80fa2e740ac81d523aa093a006c28300c2001c03e800d009202e40b4802c8093003403e806101720184003800d002e01244308091005b00f403e802c809300340308007007a01f403f86bf017200b645582c709ae309483f400d801a0124164801700c2001c03e833701ea00b404980a9026d00b619b801703460cfc0168f6b02e900b603080eb19f1003600b82c900fa0cdc0dc802d001a570c0f44049802e093c19b80491ed607aa024c017049e01f4024806100fa0b2433b82f50125012648688d9049900f601e828300fa029419b403d8116018401e809b05060b2403e80d900920394049899b0d46026c030807d007a0a0c1648093049a018401e80cd00fa069419f94b50fd6030c27b81470486028206cc09b05060b2401e807d00c20364072899b0125039603e86768117033401e828300fa2e7404581aa81b3033404d828300fa0c4c130839b02a22e72066c03d002e068a04dc03d002e068c04d80f30505030e311865909ee13ec031409b807a005c141807d00c203c40c5812f03d2188c32c84f709f6018c04ac13122ed00f603e80d9007901be10e836280a3002c04d403d807a01f419b806101be01bc0288095173a05640ea824904520014103980d0392030c8cb85e328150256002807d06720cdc0388145041a04a419f8293301a04940ab843703fa0af411880ee80e30c540c793bf0086075a028c07d00de037c19c833703d603c409781e903ea08241a2834302ce001409582e500a20c4c0fe83a307420252037c1ed01c2037c01e833700c201bc0938213000a04a40e480c3059a0ac4a5d84fb27e60aa4153842329421b2ca0a406f80de00f410b406f866e0384030807100de037c15d815f02c6034c0668135049a09bc0d1834506ce0a44a05834105c6603404740718bbe037c028833701ca4a5c21f80af01ce26dc1188281064a1cc4074932d26de01c407a40e9887e44641e340e581be0cdc0378051252e53e421f837102be058c05b80e50396070c0e4830101d20d9c0d840e984f602c441940e5a52e543c8cb8539256a02c428986f281c301f40d240df80fa06940f6824d066e01840ce8127296a00140758ecf025100f606f81ed01c20cdc137806100fa00140d294b501d600f2070c0e101be0cdc141980d03d9038606f833901c20014030800707820b9403e810e81c3001403e817101e1037e03e80d9834a01f400581a32d5a09340028a8f011d025689381c5039a0254ba6836e81ab0184af0806280fb0cdc03080050ce6005400380d5062613e4286807d01be0e6c12c827701b214d42a9804f0bd1037e06a867300c2005400384f9076e037c612908081bf018400384d681b30a94111407d80fa068a06ac07d0ce6001419b80d5173a0964139827701b21f8409787d901e90366139800504b2036486e81950629036600a8005001a096206ac061002a001c06a80d901be5ff407a40df802a19cc19b8061000e0c24287877881b301f40308015000e19cc19b87e1050603d406c897303d90366182839901d10356002807d00c200540038673066e0c541cf808f0576066c26b8f59060a0e6417d90dc80fb018400a800700fa5ff403e8005002a019c03080070ce60cdc18984f904a2035412c8277285e60340e0859b025d035618a8061002a001c06c407d862a00540338061000e19cc002833701ea01f418984f904a2035406cc39b073e4e1206ac50f002a19cc13b85b30e1101f618a800500ce01f48eb80d504ea09640ca92f081ab018403e8315002a019c003839f09ae06fa03ec07d0f99033e455902a818703aca2940b981d60e040628381014303ac034406d804a053c036403781d600da04dc1e30289021e8b9918f010d025614a819106cd022e19f88d52889021e169825d04c6039414080a100e60d44382869680c30a0c18a806101c22adca19406185160c54a078060806f089403640158ce6077c0028015012a094c04380f5011e085c15c90dd22e600dc0e0809b01160014047801522e6437410b808701ea143c29980b901a201547aa8314817310040f8957281170014047801522e6437401b80d3042e025404380f50172143c9968257019e5ae42d8831304de18cc06680c3011613dc1ac866e8173070415c821704a6026e19b938b0626553498c823907fe27a40e980b301a9025604380f5002a001404781ed012a042c19b4095811e3dac0f64087800a023c00a90dd01a6021c04a8143062a3d540be817700c6015204ac015000a023c86e808701a2037a043c087002a0014047809506262e3419b81fd0a1a02e413792e50d11025600a824d0ba64654b93848104624fbc852820b03b1021e002808f03da021c19b81c92bc6463c189970f03b1021e43880158ce600540d18067042e077c0f696ad049a01bc92382312982021c00281a300ce0b640688094810f021cb5680670345021e33981df0346026c1aa8005002a) (q (ReplayFast.packedGroup 6 0xfdc2668044807700d401d83f0808b0014014880301fa39f4a26886a8077002c01a80291b0619c401b900d005e016c34586c50076061c0c48ebb1ffe172c0c1831d1de202f409e403b801600d4338803707ee191c0148d83201a00bc02d86930e7e1a2c36284cd000a200c816803b26a20ddc2a382bf0a663dc48b981a300ae01940d9814f02920094957819b008a39f4795815b1c49015e0058035099a19c401b800505660dfc9578ef130ba39f201dc00b205619d401a80291b0619c401b83f7201a00bc02d868b0e4e1ae434684cd009600148108431071201a41b6844702fe183c20284091d7614f4210859327ee02640bb8e7d1e5602d442380a7259a0c9c2dc81fb205e53240044037805200e40674035805200d481691d1201a0ea46c1934d0862108442f4035a02e40b41d5900c805300d46c180290076474401b403b80763cac0148057006a309c08f84d1033605f40d74057807605e4795403b8052001401a8d8302424e0473e808d030e47440bf83d100c6518c1d84029806a360c0358057033605f40a9803b205605e475d8c2702ca05ac7788e25017a00a4806806f061e1a2c81086c5027210ec24040578016001401a8d831e5604849c080571cfa05fc1af80bf2b6203f2035c03507e100ee01a8d83013e029c7128f2b02f205ac61340358016001401a8f2b010e01d475d83d31cfa024426683e90ce240b411d900d2d8a568c80b815306d602cc0608ef100d6389433a803b1fc202b404a82150012154413c809305c614ac817839d2db209a43238fc52bd609fc99f976c812b002c778836b02a640b43388f710a66024c2a3854b0bb640ba049c2bf0e9a1d2c363871b2dbe0eb4067403b86d640b410f82191ee20024299803b0aa20cf43a582be80d701ac0058035000a01d41e98e7d010e0244266880d0475024601a807507a6459473e4075800a021c0458e7d00e2002c0bf8005010e022c01a8f2b099a4d34b6181e102da19d498e86e50ffa01d4816408b801602fcb6284cd22c9021e00580351e5640a408e81231d7639f4a4991c6806b002c01a86710cea05e40be817b20560c1c10582190bb640b4b0281a91a2900d60058671033605e40a9817702fa05ec75d8ef120563ffc01a816b269a39f408c902907d2403480b836b0952112c1d289cf0e3a0c74b2c40359c4a021c01a900c810f002c71281791d7601340bd8fff02fa40ac0bb8ef10336054c33880870012085410c902d1ee23f84be0825b22fe00cc13d869d228e1a5c8178fc50bbe0c942ed85652d1e41da043c00b02f63ffc0be902b02f23aec33882eb010e19d481490cd0942176cb028ae0810f05e475d817b1ffe0bac14281771de202f40be902b201a021c7b8821f257a5f041f481b7202d021e175837306d20dacb8b901680af014c0909381238e39f2023c00b0cea001468a80471a060e645de808f0f82015c4e981c92b360a4c9df8361214e0a241e483790e1e14dc286850f0b99015e0238d030116132468a839908be06ec1328c50808f022c023953723fe506404782d3046e034c0f982ac808f022c0a9808f1a2a0154048804700ae510c4e9931d1a1601d468a8bbd05264accacd85b3277e34444168086808f015465a80471fd5024602a808f1a06067c11f88948117023c4a4808b00aa038ca1980471969022e4a4819b011e022c44a8d0b00164bcc579931d10ed022eb60854704a2022c1cd8cb481173d3403a8d1480fb0c5c00540519012014203dc675001501c6020808e80df027c405406d80da226c07d88a280db0e6440d40678ce2002a01bc14d006e4072030c297176633fc3d882bd00c20ab44e482cf0b260a4c95985ff06ce0ce41a6810280c30af45d98cff059e0b4c30185ff0382025c06b8cfc80872ecc67f94510672018467e95c903461b3c4e480431115018607190dd30ca068a028c00503361b9407e8e6080933b0c81c84a1206900f62448e76807357dc44a4037877e405a016c3ab075235fa00bc4b700a900562ea81a70771003656b8cb5275232c2005c00d2886002a006c005049a0054006801700c203ac005853d23fe151428e851b1ac604cc0368036802f0184a9c800a802b003400b8015042e0c4c016950501e900b68ff800a802b00540d24017a63a002a006c017001a07b200bc00b02760182006c00d002e019c038820c802f002c016801703824e2c91e83132b3a03d2016c061000e002c03a82f6802f0a4c13190a700d6114421d400d8506068c152800b00c20b3cb1b917280170384037802d09f611c431180050016003400b824d007a01f419b94b5239a1384271834301e2080412a82d3216e12bc05b8038805b0014005800d002e01bc12680e100fa0cdc016812f04e609640e89172801b0014006824d01c2002c03784fb08e2138c0988049067e0d0c19c805103164d540b3405180de0cdc070800d09f6093423884e30c4600f425780bd216e42840248343011e00e602681c9273a1d14166811900720db4153813f0211003612680e100920d14005833700de003403e829b046a04bc093800504b20724ba682b1232e0b341c882910c0a0a9c16383fd09c1012606f800b850601ec037804900fa002c02880e080f701f4005824d01c201ec16d808e80f71f4c030405185560932006c00d04de07b4002808f00c201f403782c7000e) (ReplayFast.packedGroup 6 0xb402394010036011408a83d6807f3adc01f8f28808f006c0058045076e004c023901d07664022023c00b008a0f1c0279012807f045473d402d801601149c4802d00260ecc83a402d801601149c4801b069e00b483a402980ce011c002808f00160114033803f005221d444f8823110611ac2b34029801601140338029001601140338069281e2b52034c00b008a019c01f8107281e3b0403d8090807f006c005800500f2011465680671926229ca078a768053001402a8a4f2b7e2b8200dc06700d2011c002808f007e00a400d92f100d201ec57483992026037455e8169203a013c23380128037019c0348047007e00a4002808f01a6006c40b8ae901b60e644708ec1022e0c0c6c4401b80ce01a4023803f00520014047807b0c4a01bc2b1888b003624c41cc92830fe6401444781bd06b501be0338069008e00fc01480d1115601bc08380931d7d01be0338047000a023c0008b9c80530014047807b00ce2bbc4488cb100524bcc08390ff29aa251475984f706fa0d6a034c00b008a00fe03d854700770154002808f007601c48af883d102e0004448403b800a023c0fc800a806b17947f2401b8016011422f875d0025005602783b3203900368b5831a8017002c819808700de01ec033800d0bb6061402490351d7a00242a68cad15d6041c446400d801640cc01d860d010e01bc03d80672002153c3e8832f2146176cb448009012a40d2005c0850076183403d8067010e01bc002800d1006002c0c496390b96068c0ee8ffa80170014033807b00de021c042800d090600ec305800b26a20ee40349463007240442448e808017019c01f80870076182c306807b00de0214006801709060054005801b07e5005e0bf87d1030a01942e58039200500362418017173a0034656401b8026001401a888d007201a423296a700360e0440685d500a203dc10a8219014a081412080ba806b3afc80d84a3006902160428054812332742ba8320810b545401d407980ce011a02ccffb1fba0d74793403f802a01d4009402997720d0c5774015810e002c04b807b00ce005401f805900f200a45d98575177100a60058087002a0014033807b012e00ec01f860b00b201e4047802915d2064c655402980f6019c2ba8d1500522bba03cc601039d00a6002808f00ce01ec02c92f3275232c44a2810729aa53ec8fc8eb3005205240d14059907a205c44893a9112901261ad81b5041d00fe00a807b00ce021c005806f1a0e012401f81890bb640142f09006809353ec0c287fd1e4900fe03d806f00ce341c656803f0bb6012201fc00b00de22342f081ce8037428cb4780f6802b00ec305845100de019c0639351002a0314034401580f600fc043845100de031c9a884310076182403380150b52182c24a83f70672025c4558059003601e4809903b204e52248de401b8672001400d963b27ee005c5ce834315b901e645584510352178410f8f79202a40e429982ca80b300140339629206640d42f0801a807f01bc01f900f009e0b8201fc06f04960f141db9008807b11ec23c869f0559008e0bd8306801701bc03d8067000a021c00580790bb605e40cd817d0046119c2328177000e01fc0b995a328c6083c04c402380de008c1db80c6804701bc01d860b00ce05f404d819b010e05e403d85db00f2183400580230c12025c00283f702ee0284aff8be3014a00fc04883b90022518c054808503de0e3402c803d200102a603390070092273a052c21504322a42050d351018d026e0bb806480f3019c043803b0c1a008c0bb833080470e541ad400b80de021c03d829f000a019c04b85db02f205f401d860d02f605dc1988079044e083c01183b9031a002c1b183c3173900ce019820512ea3f6a03cc079035a02661dc803e806708144ba8f6f200a401c0198e1e812f0f6401d40958a9a2baa02cc0590b3e2b0a049c4fb008d003e00784950c263db2048c3190771002e0ae800a810f524c0054075a10a002a037d0cd001501ae324800a80c7191c005405b8c62002a022c4cd001500ee326800a806f192c005403590fe32b49b48882805306240324013801600d40028671006e004c02f802902f2066c0bb817d02f603b403180ff00ca184c41b953d00d500a60058013006a19c401b80050052200c816803b2056016c03781a300d6524c1af83e9008a403480b80ed1b6201d40bf84a91d7501d643d853322e501be005805b006a004c02f8671006e00140a48045099a0f2c0a780f880d7002c33880290b965da202dc00b007619c401b800500c6011407695b08077002c79580130ce200dc0028029100606247ff8183030e3bc475d80bd0076172c18e813d0d921b1435e82d50da2042400482a304323f842538155059d00ee00580351e56061c0c18189002640b4002863106be0b5cb2b8f710a7e032c80695b11b1d004e00580350ce200dc00280291006360c1fb84cd00760b9c009804501da016c79595b1014e05fc0a4805d1d76068c34582a50d72211c167405b806a0fdc01d82e71b0600a40bc8ebb00ae39f40158847225e016a02bc00b099a00143fd946305fd004e009817d1e55004e0058057006a19c401d867505ce0fdc2668d83205a00a400280a700ba1a2c38d86b900d61feca3181870bb60ee475d902f202e042400982f880d70b9c73e981923823aea02bc00b006a))) (q (ReplayFast.packedGroup 6 0x2e44d80a31089001e0028003011e0104002808f25e2001c0048028800f0154001c00d001e001c03d800308ca5822001c00d092a11e423d8005001e1214012801307ee0044001800b06f600f2005c005001a002c24e4013801e001c03d8464801f01ec00784670025003e0078003001a56348b2877080270034063400f80ea004c006800e8007086c001401380d6000a008c2210005003601b80028017034c177400980fa000e033800b000601ec004820b2eee08ac006868719060b04ba3940925820a7c8f883771211003600480030416002c115977700f60024002818502220a7c98e934912120ebc044400b800600340088009001601141f487fb041630ccc0c967c801b002c0028013008a0154047800b096200140064013800600460048005263a0222006c28f2865000e0108017003a59740268017001a005400e82df00120084b2e801900b60b9c00280130022046c401805d0d161ae48e081090006006c19c9243052d006e00b800d002a007416f80212cba002c022807b0036054c8d34013802a002400680210016011402d800500260864b3e830727e20604ad8801e8027008c009401b800a03f4028801b28a25b02009c01d002a005c019800b07d6004c1f4800d05be006403d80270bb600e2013c27d013a0ad402c835d05c64012011c009003a005400b803300160fac00983e9001a0084b2e801900f601141738005067206240c085db003e00e4ad885e504fa079405980ed05e652d468a401d802a0084004807b0016007401183eb07d20b5c10a80130312176c07b8cad1a0e23442f080348033005400680170016006400e802307d65eec009402383820054004805b0a5e0034010807b0016011400b852b000a008c510964d03ee01fc013946307725502013c00502de354c098880322e6068c02781488047001407e8051285e006a00ec015001200340058045002e14ac108821f0dc6007c004805b000a2884b26802b0619006600582df015e029c00983eb0023214c6c4400d8042002402d801500f6002c022801705ce00140cd817d0bb6008c0a9800d04320a7c0bd8843042205dc12980cb2cba00e4026801107ca11940f2841d301e01fc07f8027003201dc00e869b013e1af46bf8d871ab212a49a340198032388200ec07322821a6c144916b101635ea00cce2b0a6637e2008c009002e008400a805b00460034108965d009a05dc005817d0532019403d85db007205ec18593550432004c1f8805726a20ee40d387df002258bc01780ab101600648b5819913ad00360cd80150012008402d800d005a0b040bd830a801b0054004802100f6176c005817d0336011400b852b000a0074a31817702f600341f583e905ae004cb2e804d006602c401c81e50bca09f41a5832504a61cc4abc841d077500e681d90150a663de2019cfe51fba14cc7b4400d801205f40cd829900ca016c0bd92432cae05cc03d822f061a09a4c0785ab003211941c589d705e23eec00987df0022150c13d8441009600bc006880a805b002402d88a500be08bc0bb8e16804305e40bf801f002a002c0228005097e05ba00fc01500f6002c0228017000a03f4028801b0aea3a0c0058015008a0014147401b833600143ee801a803300e40d18ef520060c7c7e44015802e14ac00a4017800a023c00b800900b615140e0917303460d4c92140178012005403d800b008a33ec0028d03011e015444580710086018449f401580120014044400980f600540898021019200640058067030e56b40bf806329f61854004851f0bb2080c00f8083002e15b41d8943b086100ae135822c802f0054089800b019256b403186150012005c2af802b08ce0232015c0090016151c016401f802a044c0108019003e002c033839701920614ad680630c2a00248b8817f238e05e4a7d85170a3e176401585472c8e09c4108856d076200b6022803a8057008400c8015003e0e5cad6829f01025b748da85110065002600a81130042006400f800b00ce0e5c0318185019205e48e38017041e176cadb800901ee25dc8038d7b1cee3ff4792844d050e00ac0908232802f00540898021003e5b0c02f801729f60e5c8ac802c802f0054005817f000a022cb64801500165b0c0c281130296008406483eb02fe061cad680630c2a00b490d8431040608f428f80a5002a002c08980c92d860fa403381872b5a014c08284b1002e03dc3fe812c805b002c00a95ad030e05fc03296c307d601140338113019200840bc8005011610ecbf48421002e144446388f11eaa245a00ac015008e079c0e0800523fe01a4308802d100645cc4ee81a2805b001401f8049005a002c022805480d314f400a404f80725282024c015263a005402381e700f62aec95e80478a8a005201fcb9d002a4c746568067196a01ec65893a915ad006e3fe8e60802b005400d402da81e023a00ac02d000a0054047807125e100b600a8005011e0154014d40f15ad006e014881700f622440028803000220f200ac015107a205c00a807b0016011400d806d0052193c1a19005111a176c1db804901ed0056014801b005a05ec01f8013001601141db864f02fa01ec2ed80152c7500fe005804500e900b60058045003600b41db8047280200fc0278f2707563cc2027c01b0016011401683b7008e500401f804f1d6a0eac760404f8016) (q (ReplayFast.packedGroup 2 0x403388b1001e002c0028803103e1c341a188a925aa0d1a000c067000e0014005800f0002510c401800d00061fe443a803128d6068c39187e48003001400380011005003e003883c801b0024411400b800e019c44a8005000e200c0058001907a002400088168017019c0038005100622c40058009103d) (ReplayFast.packedGroup 0 0x3d8009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38799 : (runProg 6 (evenMask 217) (s38799,get4 s38799 0) p38799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38799 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4790 u76 76) u107 107),(R Z7737 u28 28),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),Z5337,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,(R (R Z5680 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4874 u76 76) u107 107),(R Z7828 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),Z5416,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R (R Z5773 u48 48) u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3323,(R Z7134 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z491,(R (R (R Z4984 u48 48) u96 96) u112 112),Z491,Z491⟩,⟨Z1379,Z5501,Z1379,Z1379⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5841 u48 48) u112 112),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3550,Z7414,Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5221,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1706 u98 98),(R Z5596 u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2677,(R Z6842 u28 28),Z2677,Z2677⟩,⟨Z4303,Z7536,Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4811 u76 76),(R Z7754 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),Z5360,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R (R Z6993 u28 28) u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4894 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5437 u96 96),Z1235,Z1235⟩,⟨Z2196,(R (R (R Z5789 u48 48) u107 107) u112 112),Z2196,Z2196⟩,⟨Z3380,(R Z7205 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R Z5014 u48 48) u112 112),Z557,Z557⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5525 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7441,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),Z5256,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5621 u96 96) u107 107),Z1779,Z1779⟩,⟨Z2757,Z6874,Z2757,Z2757⟩,⟨(R (R Z4561 u48 48) u112 112),(R (R Z7595 u28 28) u116 116),(R (R Z4561 u48 48) u112 112),(R (R Z4561 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4833 u76 76) u96 96),(R Z7772 u98 98),(R u65 Z64 65)⟩,⟨Z1054,(R Z5382 u107 107),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R Z5722 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7021,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z5808 u107 107),Z2257,Z2257⟩,⟨Z3428,(R (R Z7255 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z5037 u48 48) u112 112),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1558,(R Z5551 u107 107),Z1558,Z1558⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6727,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨Z3732,(R Z7461 u98 98),Z3732,Z3732⟩⟩,⟨⟨Z864,(R (R Z5285 u48 48) u112 112),Z864,Z864⟩,⟨Z1821,(R Z5639 u96 96),Z1821,Z1821⟩,⟨Z2839,Z6896,Z2839,Z2839⟩,⟨(R (R Z4669 u48 48) u112 112),(R Z7641 u116 116),(R (R Z4669 u48 48) u112 112),(R (R Z4669 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4853 u76 76),Z7793,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5399 u48 48) u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5745,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u128 Z3245 128),(R Z7072 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z456,(R (R Z4959 u48 48) u112 112),Z456,Z456⟩,⟨(R Z1338 u122 122),(R Z5480 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5824,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3495,Z7295,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5055,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5574,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z6785 u98 98),Z2656,Z2656⟩,⟨Z3868,(R Z7491 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z897,Z5306,Z897,Z897⟩,⟨Z1837,Z5662,Z1837,Z1837⟩,⟨Z2884,Z6923,Z2884,Z2884⟩,⟨(R Z4748 u76 76),(R Z7692 u28 28),(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4796 u76 76),(R (R Z7741 u28 28) u98 98),(R u1 Z9 1)⟩,⟨(R u84 Z947 84),(R Z5342 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R (R Z5689 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4881 u76 76),Z7837,(R Z298 u69 69)⟩,⟨(R u7 Z1149 7),Z5421,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨Z3328,(R Z7168 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z514 u15 15),(R Z4990 u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R Z5845 u48 48) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3609,Z7418,Z3609,Z3609⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5233,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1724,(R Z5606 u96 96),Z1724,Z1724⟩,⟨(R Z2688 u20 20),(R (R Z6846 u28 28) u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R (R Z4341 u48 48) u112 112),Z7561,(R (R Z4341 u48 48) u112 112),(R (R Z4341 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4817 u76 76) u107 107),(R Z7759 u28 28),(R u1 Z36 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5364 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5706,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R Z6998 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4898 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5444,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z5795 u107 107),Z2207,Z2207⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5018,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1484,Z5531,Z1484,Z1484⟩,⟨Z2556,Z5861,Z2556,Z2556⟩,⟨Z3663,(R Z7446 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),(R Z5268 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1789,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1789,Z1789⟩,⟨(R (R Z2766 u118 118) u125 125),Z6884,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4617 u107 107),Z7601,(R Z4617 u107 107),(R Z4617 u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4837 u76 76) u96 96),Z7777,(R Z87 u98 98)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5386 u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z3104 128),Z7026,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4942,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5466 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2267 u48 48),(R Z5812 u107 107),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3445,Z7261,Z3445,Z3445⟩⟩,⟨⟨Z635,(R (R Z5041 u48 48) u112 112),Z635,Z635⟩,⟨Z1566,(R Z5557 u107 107),Z1566,Z1566⟩,⟨Z2617,Z6744,Z2617,Z2617⟩,⟨Z3757,Z7469,Z3757,Z3757⟩⟩,⟨⟨Z882,(R (R Z5292 u48 48) u112 112),Z882,Z882⟩,⟨Z1825,(R Z5644 u96 96),Z1825,Z1825⟩,⟨Z2848,Z6900,Z2848,Z2848⟩,⟨Z4727,(R Z7649 u28 28),Z4727,Z4727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4859 u76 76) u107 107),(R Z7798 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨Z3255,Z7076,Z3255,Z3255⟩⟩,⟨⟨Z462,Z4963,Z462,Z462⟩,⟨Z1352,(R (R Z5488 u48 48) u112 112),Z1352,Z1352⟩,⟨(R (R Z2321 u61 61) u173 173),Z5829,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z5199 u107 107),Z683,Z683⟩,⟨Z1659,Z5578,Z1659,Z1659⟩,⟨(R Z2660 u116 116),Z6790,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4225 u48 48) u112 112),(R Z7512 u28 28),(R (R Z4225 u48 48) u112 112),(R (R Z4225 u48 48) u112 112)⟩⟩,⟨⟨(R u84 Z904 84),Z5313,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6932,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨(R Z4769 u76 76),Z7701,(R Z4769 u76 76),(R Z4769 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4801 u76 76),(R (R Z7745 u28 28) u98 98),(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5349 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1914,Z5693,Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R Z6980 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4886 u48 48) u76 76) u112 112),(R Z7846 u116 116),(R u7 Z306 7)⟩,⟨Z1196,Z5426,Z1196,Z1196⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5781,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7189,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z531 79),Z4997,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1393,(R (R Z5512 u96 96) u107 107),Z1393,Z1393⟩,⟨(R u57 Z2515 57),(R (R Z5849 u48 48) u112 112),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,Z7425,Z3632,Z3632⟩⟩,⟨⟨Z772,(R (R Z5238 u96 96) u107 107),Z772,Z772⟩,⟨Z1731,(R Z5611 u96 96),Z1731,Z1731⟩,⟨(R Z2692 u20 20),(R Z6856 u98 98),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4409,Z7587,Z4409,Z4409⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4822 u76 76),(R Z7763 u28 28),(R u1 Z40 1)⟩,⟨Z1023,(R Z5373 u107 107),Z1023,Z1023⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5711,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z3048 121),Z7003,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4902 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),Z5449,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R (R (R Z5799 u48 48) u107 107) u112 112),Z2242,Z2242⟩,⟨Z3413,Z7244,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z5023 u107 107),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z5541,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2570,Z5866,Z2570,Z2570⟩,⟨Z3689,(R (R Z7451 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z5631 u96 96),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2825,Z6888,Z2825,Z2825⟩,⟨(R (R Z4649 u48 48) u112 112),Z7614,(R (R Z4649 u48 48) u112 112),(R (R Z4649 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4842 u48 48) u76 76) u112 112),Z7781,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5390 u48 48) u112 112),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2030,(R (R Z5737 u48 48) u112 112),Z2030,Z2030⟩,⟨Z3228,Z7048,Z3228,Z3228⟩⟩,⟨⟨Z436,Z4947,Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5470,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5816 u107 107),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3469,(R (R Z7270 u98 98) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u69 69),Z5045,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1579 u15 15),Z5564,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩,⟨Z3799,Z7476,Z3799,Z3799⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5296 u48 48) u112 112),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1829,(R Z5649 u96 96),Z1829,Z1829⟩,⟨Z2853,Z6906,Z2853,Z2853⟩,⟨(R Z4739 u76 76),Z7657,(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R Z4865 u76 76),(R (R Z7810 u98 98) u116 116),Z268⟩,⟨(R (R Z1126 u94 94) u118 118),Z5407,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5760 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7080 u116 116),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5492 u48 48) u112 112),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5833,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,(R Z7357 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5206,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5584,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R Z6808 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4245,(R Z7526 u28 28),Z4245,Z4245⟩⟩,⟨⟨Z908,(R (R Z5320 u48 48) u112 112),Z908,Z908⟩,⟨(R (R Z1867 u98 98) u116 116),Z5671,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u128 Z2912 128),(R Z6938 u98 98),(R u128 Z2912 128),(R u128 Z2912 128)⟩,⟨(R (R Z4775 u76 76) u107 107),Z7724,(R (R Z4775 u76 76) u107 107),(R (R Z4775 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4807 u76 76),(R Z7750 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R Z5354 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1922 u69 69),Z5697,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3019 57),Z6986,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4890 u76 76),(R Z7852 u116 116),(R u7 Z312 7)⟩,⟨(R Z1205 u20 20),(R Z5432 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2186 u98 98) u122 122),Z5785,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3373,Z7199,Z3373,Z3373⟩⟩,⟨⟨Z550,Z5006,Z550,Z550⟩,⟨(R u84 Z1435 84),(R Z5518 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2538 121),Z5853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,(R Z7434 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5246 u96 96),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1736,(R Z5615 u96 96),Z1736,Z1736⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6864,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z7591 u28 28),(R (R (R Z4443 u48 48) u96 96) u112 112),(R (R (R Z4443 u48 48) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4828 u76 76) u96 96),(R Z7767 u28 28),(R u1 Z44 1)⟩,⟨Z1041,Z5378,Z1041,Z1041⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5716,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R Z3069 u107 107),(R Z7012 u98 98),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z395 1),Z4927,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),Z5453,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,(R Z5803 u107 107),Z2250,Z2250⟩,⟨Z3422,(R Z7251 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u15 15),(R Z5028 u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z5871,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3696,Z7457,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),(R Z5277 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z5635 u48 48) u96 96) u112 112),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2829,Z6892,Z2829,Z2829⟩,⟨(R (R Z4659 u48 48) u112 112),(R Z7628 u116 116),(R (R Z4659 u48 48) u112 112),(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4847 u76 76),Z7788,(R Z164 u20 20)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7058 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z450,Z4952,Z450,Z450⟩,⟨Z1322,(R Z5475 u107 107),Z1322,Z1322⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5820 u48 48) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3475,Z7287,Z3475,Z3475⟩⟩,⟨⟨Z657,Z5051,Z657,Z657⟩,⟨(R u79 Z1598 79),(R (R Z5569 u48 48) u112 112),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2635 u179 179),(R Z6769 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z3824,(R Z7484 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u84 Z891 84),Z5301,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R (R Z5656 u48 48) u112 112),Z1833,Z1833⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6915 u116 116),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨(R (R (R Z4744 u48 48) u76 76) u112 112),Z7682,(R (R (R Z4744 u48 48) u76 76) u112 112),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),Z7820,Z290⟩,⟨(R u7 Z1135 7),Z5412,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5769 u48 48) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R Z7129 u28 28) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z487 u76 76),Z4976,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1370,Z5496,Z1370,Z1370⟩,⟨Z2412,Z5837,Z2412,Z2412⟩,⟨Z3524,(R Z7401 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5212,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1700 65),(R (R Z5589 u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6835,Z2669,Z2669⟩,⟨Z4267,(R Z7530 u28 28),Z4267,Z4267⟩⟩,⟨⟨Z917,Z5326,Z917,Z917⟩,⟨Z1871,(R Z5676 u107 107),Z1871,Z1871⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6949 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨(R Z4783 u76 76),(R Z7732 u116 116),(R Z4783 u76 76),(R Z4783 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z7738 u28 28),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),Z5338,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,Z5685,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6965,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4875 u76 76) u107 107),(R Z7830 u116 116),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z5417,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨Z3325,(R (R Z7135 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z492 u76 76),(R Z4985 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5842 u48 48) u112 112),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3559,(R Z7415 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5222 u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1718,(R Z5597 u96 96),Z1718,Z1718⟩,⟨Z2678,(R Z6843 u28 28),Z2678,Z2678⟩,⟨Z4309,(R Z7537 u116 116),Z4309,Z4309⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4812 u76 76),(R Z7755 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),Z5361,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z5702,Z1931,Z1931⟩,⟨(R u57 Z3030 57),(R Z6995 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4895 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5438 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5791 u107 107),Z2198,Z2198⟩,⟨Z3382,Z7211,Z3382,Z3382⟩⟩,⟨⟨Z559,Z5015,Z559,Z559⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5527,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7443,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z819 1),Z5257,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,(R (R Z5622 u96 96) u107 107),Z1782,Z1782⟩,⟨Z2758,(R Z6876 u116 116),Z2758,Z2758⟩,⟨(R (R Z4563 u48 48) u112 112),(R Z7596 u28 28),(R (R Z4563 u48 48) u112 112),(R (R Z4563 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4834 u76 76) u96 96),(R Z7773 u98 98),(R u65 Z66 65)⟩,⟨Z1056,(R (R (R Z5383 u48 48) u107 107) u112 112),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R Z5723 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7023,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5463,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z5809 u107 107),Z2258,Z2258⟩,⟨Z3430,(R Z7256 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5038 u48 48) u112 112),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1560,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1560,Z1560⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6733,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3750,(R Z7463 u98 98),Z3750,Z3750⟩⟩,⟨⟨Z871,Z5286,Z871,Z871⟩,⟨Z1822,(R Z5640 u96 96),Z1822,Z1822⟩,⟨Z2840,Z6897,Z2840,Z2840⟩,⟨(R (R Z4671 u48 48) u112 112),(R Z7643 u28 28),(R (R Z4671 u48 48) u112 112),(R (R Z4671 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4854 u76 76),(R Z7794 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5400 u48 48) u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5746,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u128 Z3246 128),Z7073,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5481 u48 48) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5825,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3496,(R Z7297 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5056,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5575,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6786,Z2657,Z2657⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),Z7492,(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩,⟨⟨(R u84 Z901 84),Z5308,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,(R Z5663 u107 107),Z1838,Z1838⟩,⟨Z2885,Z6926,Z2885,Z2885⟩,⟨(R Z4749 u76 76),(R Z7693 u28 28),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4797 u76 76),(R (R Z7742 u28 28) u98 98),(R u1 Z12 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5345 u48 48) u96 96) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1902,(R (R Z5690 u48 48) u112 112),Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z6975,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7838 u116 116),(R u7 Z302 7)⟩,⟨Z1182,(R Z5422 u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5778,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u15 15),Z4992,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1390,(R Z5509 u96 96),Z1390,Z1390⟩,⟨Z2507,(R (R Z5846 u48 48) u112 112),Z2507,Z2507⟩,⟨Z3610,Z7420,Z3610,Z3610⟩⟩,⟨⟨(R u79 Z754 79),Z5234,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1726,(R Z5607 u96 96),Z1726,Z1726⟩,⟨(R Z2689 u20 20),(R Z6847 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R (R Z4343 u48 48) u112 112),(R Z7562 u116 116),(R (R Z4343 u48 48) u112 112),(R (R Z4343 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z7760 u28 28),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5366 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5707,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4899 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z5445 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u171 171),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3388,Z7237,Z3388,Z3388⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5019,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1487,Z5532,Z1487,Z1487⟩,⟨Z2560,Z5862,Z2560,Z2560⟩,⟨Z3665,(R Z7448 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z833 u145 145),(R (R Z5270 u48 48) u112 112),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1790,(R Z5626 u96 96),Z1790,Z1790⟩,⟨(R (R Z2767 u118 118) u125 125),Z6885,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4619 u107 107),Z7602,(R Z4619 u107 107),(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4838 u76 76),Z7778,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5387 u107 107),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),(R (R Z5732 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3116 128),(R Z7032 u116 116),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4943 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,Z5467,Z1296,Z1296⟩,⟨(R Z2268 u48 48),(R Z5813 u107 107),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z637 79),Z5042,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1571,(R Z5558 u107 107),Z1571,Z1571⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩,⟨Z3793,Z7471,Z3793,Z3793⟩⟩,⟨⟨Z883,(R (R Z5293 u48 48) u112 112),Z883,Z883⟩,⟨Z1826,(R Z5645 u96 96),Z1826,Z1826⟩,⟨Z2850,Z6902,Z2850,Z2850⟩,⟨(R Z4734 u76 76),(R Z7651 u28 28),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7799 u98 98),Z247⟩,⟨Z1114,Z5404,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3256,Z7077,Z3256,Z3256⟩⟩,⟨⟨Z472,Z4964,Z472,Z472⟩,⟨Z1358,(R (R Z5489 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2336,Z5830,Z2336,Z2336⟩,⟨Z3503,(R Z7335 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z689,(R (R Z5201 u48 48) u112 112),Z689,Z689⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R Z6791 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4227 u48 48) u112 112),Z7513,(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨(R u84 Z905 84),Z5315,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1862,Z5668,Z1862,Z1862⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6933,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R Z4770 u76 76),(R Z7708 u98 98),(R Z4770 u76 76),(R Z4770 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4803 u76 76),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),(R Z5350 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5694,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2963 121),Z6981,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4887 u48 48) u76 76) u112 112),Z7847,(R u7 Z307 7)⟩,⟨Z1197,Z5428,Z1197,Z1197⟩,⟨Z2166,Z5782,Z2166,Z2166⟩,⟨Z3357,(R Z7192 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5000,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u84 Z1422 84),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2516 57),(R (R Z5850 u48 48) u112 112),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,Z7430,Z3633,Z3633⟩⟩,⟨⟨Z775,(R (R (R Z5240 u48 48) u96 96) u112 112),Z775,Z775⟩,⟨Z1732,(R Z5612 u96 96),Z1732,Z1732⟩,⟨Z2719,(R Z6858 u98 98),Z2719,Z2719⟩,⟨Z4411,(R Z7588 u28 28),Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4823 u76 76),(R (R Z7764 u28 28) u116 116),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z5375 u48 48) u112 112),Z1030,Z1030⟩,⟨(R (R Z1972 u98 98) u110 110),Z5712,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z3055 121),Z7006,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,(R Z4903 u76 76),Z387,Z387⟩,⟨Z1256,Z5450,Z1256,Z1256⟩,⟨Z2244,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2244,Z2244⟩,⟨Z3415,(R Z7248 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z606,(R Z5025 u107 107),Z606,Z606⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5542 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2576,Z5867,Z2576,Z2576⟩,⟨Z3690,(R Z7452 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),Z5274,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R (R Z5632 u48 48) u96 96) u112 112),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2826,Z6889,Z2826,Z2826⟩,⟨(R (R Z4651 u48 48) u112 112),Z7615,(R (R Z4651 u48 48) u112 112),(R (R Z4651 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z141,(R Z4843 u76 76),Z7783,Z141⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨Z2036,Z5738,Z2036,Z2036⟩,⟨Z3231,Z7049,Z3231,Z3231⟩⟩,⟨⟨Z440,Z4948,Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5471,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5817 u48 48) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3470,Z7275,Z3470,Z3470⟩⟩,⟨⟨Z652,Z5046,Z652,Z652⟩,⟨(R u79 Z1591 79),(R (R Z5566 u48 48) u112 112),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2630,Z6759,Z2630,Z2630⟩,⟨Z3800,Z7480,Z3800,Z3800⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5297 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1830,(R Z5650 u96 96),Z1830,Z1830⟩,⟨Z2862,Z6908,Z2862,Z2862⟩,⟨(R Z4740 u76 76),(R Z7658 u116 116),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨Z269,(R Z4866 u76 76),(R Z7812 u98 98),Z269⟩,⟨(R (R Z1127 u94 94) u118 118),Z5409,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R (R Z5761 u48 48) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7097 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z484,(R Z4970 u107 107),Z484,Z484⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5493 u48 48) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5834,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,(R Z7358 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5207,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1677 1),Z5585,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,Z6814,Z2665,Z2665⟩,⟨Z4251,(R Z7527 u28 28),Z4251,Z4251⟩⟩,⟨⟨Z909,Z5321,Z909,Z909⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u128 Z2913 128),Z6942,(R u128 Z2913 128),(R u128 Z2913 128)⟩,⟨(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7728 u116 116),(R (R (R Z4777 u48 48) u76 76) u112 112),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4808 u76 76),(R Z7751 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R (R Z5356 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5698,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3020 57),Z6987,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4891 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z5433 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z5786,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3375,(R Z7200 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z551,Z5008,Z551,Z551⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5519 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2541 121),Z5854,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7435,Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),Z5248,(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1738,(R Z5616 u96 96),Z1738,Z1738⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6865,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4473,(R Z7592 u28 28),Z4473,Z4473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4829 u76 76) u96 96) u107 107),(R (R Z7768 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1044,Z5379,Z1044,Z1044⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5717 u107 107),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z3071,(R (R Z7014 u98 98) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4930 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),Z5454,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,(R Z5805 u107 107),Z2251,Z2251⟩,⟨Z3424,(R Z7252 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5029 u48 48) u112 112),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1554,Z5548,Z1554,Z1554⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z5872,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3725,Z7458,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1818,Z1818⟩,⟨Z2830,(R Z6893 u98 98),Z2830,Z2830⟩,⟨(R (R Z4663 u48 48) u112 112),(R Z7630 u116 116),(R (R Z4663 u48 48) u112 112),(R (R Z4663 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4848 u76 76),(R Z7789 u116 116),(R Z165 u20 20)⟩,⟨Z1088,Z5396,Z1088,Z1088⟩,⟨(R Z2055 u48 48),Z5742,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3237 u61 61) u191 191),Z7059,(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨Z452,(R Z4953 u96 96),Z452,Z452⟩,⟨Z1328,(R Z5476 u107 107),Z1328,Z1328⟩,⟨Z2295,(R (R Z5821 u48 48) u112 112),Z2295,Z2295⟩,⟨Z3488,(R Z7288 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5570 u48 48) u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2651,Z6775,Z2651,Z2651⟩,⟨Z3825,(R Z7486 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u84 Z892 84),Z5302,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R (R Z2876 u87 87) u103 103),Z6916,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨(R Z4745 u76 76),(R Z7688 u28 28),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4870 u76 76) u107 107),Z7823,Z291⟩,⟨(R u7 Z1137 7),Z5413,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5770 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7130 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),Z4977,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,Z5497,Z1373,Z1373⟩,⟨Z2413,(R (R Z5838 u48 48) u112 112),Z2413,Z2413⟩,⟨Z3545,Z7407,Z3545,Z3545⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5215 u48 48) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1701 65),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R Z6839 u28 28),Z2671,Z2671⟩,⟨(R (R Z4285 u48 48) u112 112),(R Z7531 u98 98),(R (R Z4285 u48 48) u112 112),(R (R Z4285 u48 48) u112 112)⟩⟩,⟨⟨Z928,Z5328,Z928,Z928⟩,⟨Z1873,(R Z5677 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6950,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4787 u76 76),(R (R Z7733 u28 28) u98 98),(R Z4787 u76 76),(R Z4787 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4793 u76 76),(R (R Z7739 u28 28) u116 116),(R u1 Z6 1)⟩,⟨Z943,Z5339,Z943,Z943⟩,⟨Z1893,(R (R Z5687 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6968,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4876 u48 48) u76 76) u112 112),Z7831,(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z5419,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z5775,Z2140,Z2140⟩,⟨Z3326,(R Z7156 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z493,(R Z4988 u96 96),Z493,Z493⟩,⟨Z1384,Z5504,Z1384,Z1384⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5843 u48 48) u112 112),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3606,Z7416,Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5226 u107 107),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1720,(R Z5598 u96 96),Z1720,Z1720⟩,⟨Z2680,(R Z6844 u28 28),Z2680,Z2680⟩,⟨Z4311,Z7538,Z4311,Z4311⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4813 u76 76) u96 96),(R Z7756 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1017 84),Z5362,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,Z5704,Z1937,Z1937⟩,⟨(R u57 Z3031 57),(R Z6996 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4896 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5441 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,(R Z5793 u107 107),Z2202,Z2202⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z561,Z5016,Z561,Z561⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5528,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z5859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,(R Z7444 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5261 u48 48) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1787,(R (R Z5623 u96 96) u107 107),Z1787,Z1787⟩,⟨Z2761,Z6878,Z2761,Z2761⟩,⟨(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7597 u98 98),(R (R (R Z4595 u48 48) u107 107) u112 112),(R (R (R Z4595 u48 48) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4835 u76 76) u96 96),(R (R Z7774 u98 98) u116 116),(R u65 Z67 65)⟩,⟨Z1058,(R Z5384 u107 107),Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R Z5724 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7024,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),Z4940,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5464 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,(R Z5810 u107 107),Z2262,Z2262⟩,⟨Z3441,Z7258,Z3441,Z3441⟩⟩,⟨⟨Z631,(R (R Z5039 u48 48) u112 112),Z631,Z631⟩,⟨Z1562,(R Z5553 u107 107),Z1562,Z1562⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z6738 u28 28),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3754,(R Z7464 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z873,Z5287,Z873,Z873⟩,⟨Z1823,(R Z5641 u96 96),Z1823,Z1823⟩,⟨Z2842,Z6898,Z2842,Z2842⟩,⟨Z4683,(R Z7647 u28 28),Z4683,Z4683⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4856 u76 76),Z7795,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5401 u48 48) u112 112),Z1103,Z1103⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5748,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u128 Z3247 128),(R Z7074 u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z460,Z4961,Z460,Z460⟩,⟨(R (R Z1340 u94 94) u122 122),Z5482,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5826,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨Z679,Z5196,Z679,Z679⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5576,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6788,Z2658,Z2658⟩,⟨(R (R Z4095 u48 48) u112 112),(R Z7502 u28 28),(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨(R u84 Z902 84),Z5310,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1849,(R (R Z5665 u48 48) u112 112),Z1849,Z1849⟩,⟨Z2888,Z6929,Z2888,Z2888⟩,⟨(R Z4750 u76 76),(R (R Z7695 u28 28) u116 116),(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4799 u76 76),(R (R Z7743 u28 28) u98 98),(R u1 Z13 1)⟩,⟨Z958,(R Z5346 u96 96),Z958,Z958⟩,⟨Z1903,(R (R Z5691 u48 48) u112 112),Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4884 u48 48) u76 76) u112 112),Z7843,(R u7 Z303 7)⟩,⟨Z1184,(R (R Z5424 u48 48) u112 112),Z1184,Z1184⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5779,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7178 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4995 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,(R Z5510 u96 96),Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R (R Z5847 u48 48) u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7421 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z758,(R Z5235 u96 96),Z758,Z758⟩,⟨Z1729,(R (R Z5608 u96 96) u107 107),Z1729,Z1729⟩,⟨(R Z2690 u20 20),Z6852,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4387 u107 107),(R Z7568 u28 28),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4820 u76 76),(R (R Z7761 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5369,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5708 u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3045 121),(R Z7001 u98 98),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4900 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R (R Z5447 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2213 u171 171),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3390,(R Z7238 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z5020,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1490,(R (R Z5535 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2563,Z5863,Z2563,Z2563⟩,⟨Z3668,(R Z7449 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5629 u96 96),Z1791,Z1791⟩,⟨(R (R Z2769 u118 118) u125 125),Z6886,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R Z4623 u48 48) u112 112),(R Z7603 u116 116),(R (R Z4623 u48 48) u112 112),(R (R Z4623 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4839 u76 76),Z7779,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5388 u107 107),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),(R (R Z5734 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7035,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4945 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5468,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z5814 u107 107),Z2282,Z2282⟩,⟨Z3447,(R Z7263 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u79 Z641 79),Z5043,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1574 u15 15),Z5560,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2620,Z6750,Z2620,Z2620⟩,⟨Z3794,(R Z7472 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z884,(R (R Z5294 u48 48) u112 112),Z884,Z884⟩,⟨Z1827,(R Z5646 u96 96),Z1827,Z1827⟩,⟨Z2851,Z6903,Z2851,Z2851⟩,⟨(R Z4736 u76 76),(R Z7652 u98 98),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨Z265,(R Z4862 u76 76),(R (R Z7801 u98 98) u116 116),Z265⟩,⟨(R (R Z1124 u94 94) u118 118),Z5405,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5756 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,Z7078,Z3257,Z3257⟩⟩,⟨⟨Z473,Z4965,Z473,Z473⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R Z5490 u48 48) u112 112),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2339,Z5831,Z2339,Z2339⟩,⟨Z3505,(R Z7341 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),Z5203,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),Z5580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u116 116),(R Z6796 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4231,(R Z7520 u116 116),Z4231,Z4231⟩⟩,⟨⟨(R u84 Z906 84),Z5316,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5669,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6936 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨(R (R Z4771 u76 76) u96 96),Z7717,(R (R Z4771 u76 76) u96 96),(R (R Z4771 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4804 u76 76) u107 107),(R (R Z7747 u28 28) u98 98),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R Z5351 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5695,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6982 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4888 u48 48) u76 76) u112 112),(R Z7849 u116 116),(R u7 Z309 7)⟩,⟨Z1202,Z5429,Z1202,Z1202⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z5783,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩,⟨⟨Z547,Z5001,Z547,Z547⟩,⟨Z1424,(R Z5515 u96 96),Z1424,Z1424⟩,⟨(R u57 Z2518 57),(R (R Z5851 u48 48) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7432 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z779 u15 15),(R Z5242 u96 96),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1734,(R Z5613 u96 96),Z1734,Z1734⟩,⟨Z2735,(R Z6859 u98 98),Z2735,Z2735⟩,⟨Z4419,(R (R Z7589 u28 28) u98 98),Z4419,Z4419⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4824 u76 76),(R Z7765 u28 28),(R u1 Z42 1)⟩,⟨Z1032,Z5376,Z1032,Z1032⟩,⟨(R (R Z1973 u98 98) u118 118),Z5713,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z3057 121),(R Z7007 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5451,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2245,Z2245⟩,⟨Z3417,(R (R Z7249 u28 28) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z609,(R Z5026 u107 107),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5544 u48 48) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z5868,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3691,Z7454,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R Z5633 u48 48) u96 96) u112 112),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2827,Z6890,Z2827,Z2827⟩,⟨(R (R Z4653 u48 48) u112 112),Z7623,(R (R Z4653 u48 48) u112 112),(R (R Z4653 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4844 u76 76),(R Z7785 u116 116),(R Z162 u20 20)⟩,⟨Z1077,Z5392,Z1077,Z1077⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7051 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z443,Z4949,Z443,Z443⟩,⟨Z1316,Z5472,Z1316,Z1316⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5818 u48 48) u112 112),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3471,(R Z7276 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z653,Z5048,Z653,Z653⟩,⟨Z1592,(R (R Z5567 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2632,Z6760,Z2632,Z2632⟩,⟨Z3821,Z7482,Z3821,Z3821⟩⟩,⟨⟨(R Z888 u20 20),Z5298,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1831,(R Z5651 u96 96),Z1831,Z1831⟩,⟨(R Z2872 u103 103),Z6911,(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨(R Z4741 u76 76),Z7659,(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨Z270,(R Z4867 u76 76),(R (R Z7813 u98 98) u116 116),Z270⟩,⟨(R (R Z1128 u94 94) u118 118),Z5410,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z5762,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7118 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z485,Z4971,Z485,Z485⟩,⟨(R (R Z1366 u28 28) u155 155),Z5494,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5835,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,(R Z7359 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5208,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1678 1),Z5586,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2667,Z6828,Z2667,Z2667⟩,⟨Z4255,(R Z7528 u28 28),Z4255,Z4255⟩⟩,⟨⟨Z910,Z5322,Z910,Z910⟩,⟨(R Z1869 u116 116),(R Z5674 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2914,Z6943,Z2914,Z2914⟩,⟨(R Z4778 u76 76),(R Z7730 u116 116),(R Z4778 u76 76),(R Z4778 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4809 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5357,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1924,Z5699,Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R Z6990 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4892 u76 76),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1221 84),(R (R Z5434 u96 96) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5787,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3376,Z7203,Z3376,Z3376⟩⟩,⟨⟨Z553,Z5009,Z553,Z553⟩,⟨Z1447,(R Z5520 u96 96),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7439,Z3644,Z3644⟩⟩,⟨⟨Z811,(R Z5249 u107 107),Z811,Z811⟩,⟨Z1765,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1765,Z1765⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6866,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4491,(R Z7593 u28 28),Z4491,Z4491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R Z7769 u98 98),(R u65 Z62 65)⟩,⟨Z1046,Z5380,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3079,Z7016,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z398 1),Z4931,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5457 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,(R Z5806 u107 107),Z2252,Z2252⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z625 u15 15),Z5033,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1555,Z5549,Z1555,Z1555⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z6713,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨Z3726,(R Z7459 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z856 65),(R Z5283 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1819,Z1819⟩,⟨Z2832,Z6894,Z2832,Z2832⟩,⟨(R (R Z4665 u48 48) u112 112),Z7631,(R (R Z4665 u48 48) u112 112),(R (R Z4665 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4849 u76 76),Z7791,(R Z166 u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5397 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2068,Z5743,Z2068,Z2068⟩,⟨(R u128 Z3243 128),Z7069,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z453,Z4955,Z453,Z453⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5478 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2310,(R (R Z5822 u48 48) u112 112),Z2310,Z2310⟩,⟨Z3489,Z7291,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5053,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R (R Z5571 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2652,Z6779,Z2652,Z2652⟩,⟨Z3854,Z7487,Z3854,Z3854⟩⟩,⟨⟨(R u84 Z894 84),Z5304,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1835,Z5659,Z1835,Z1835⟩,⟨(R (R Z2877 u87 87) u103 103),Z6920,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨(R Z4746 u76 76),(R (R Z7689 u28 28) u98 98),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4871 u76 76) u107 107),(R Z7825 u116 116),Z292⟩,⟨(R u7 Z1139 7),Z5414,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R (R Z5771 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),Z4978,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2415,(R (R Z5839 u48 48) u112 112),Z2415,Z2415⟩,⟨Z3546,Z7408,Z3546,Z3546⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5219,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1703 65),(R Z5592 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,(R (R Z6840 u28 28) u98 98),Z2672,Z2672⟩,⟨(R (R Z4287 u48 48) u112 112),Z7532,(R (R Z4287 u48 48) u112 112),(R (R Z4287 u48 48) u112 112)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5331 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1876,(R Z5678 u107 107),Z1876,Z1876⟩,⟨(R u57 Z2940 57),Z6953,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4788 u76 76),(R Z7734 u28 28),(R Z4788 u76 76),(R Z4788 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4794 u76 76),(R Z7740 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),(R Z5340 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,(R (R Z5688 u48 48) u112 112),Z1894,Z1894⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6972 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4880 u76 76),Z7834,(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),Z5420,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z5776,Z2145,Z2145⟩,⟨Z3327,Z7158,Z3327,Z3327⟩⟩,⟨⟨Z503,(R Z4989 u96 96),Z503,Z503⟩,⟨Z1388,Z5506,Z1388,Z1388⟩,⟨(R u79 Z2443 79),(R (R Z5844 u48 48) u112 112),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3608,Z7417,Z3608,Z3608⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5228 u48 48) u112 112),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1723,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1723,Z1723⟩,⟨Z2683,(R Z6845 u28 28),Z2683,Z2683⟩,⟨Z4315,(R Z7542 u98 98),Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z35,(R Z4814 u76 76),(R (R Z7757 u28 28) u116 116),Z35⟩,⟨(R (R u84 Z1018 84) u116 116),Z5363,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5705,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3032 57),(R Z6997 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4897 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z5442 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z5794 u107 107),Z2204,Z2204⟩,⟨Z3385,(R Z7225 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z564,Z5017,Z564,Z564⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5530,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2551 121),Z5860,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R (R Z7445 u28 28) u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z5624 u96 96) u107 107),Z1788,Z1788⟩,⟨Z2764,(R Z6879 u116 116),Z2764,Z2764⟩,⟨(R Z4613 u107 107),Z7598,(R Z4613 u107 107),(R Z4613 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4836 u76 76) u96 96),(R Z7775 u98 98),(R u65 Z69 65)⟩,⟨Z1067,(R Z5385 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R (R Z5725 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 Z3103 128),(R Z7025 u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4941,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z5465,Z1282,Z1282⟩,⟨(R Z2264 u48 48),(R Z5811 u107 107),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3443,Z7260,Z3443,Z3443⟩⟩,⟨⟨Z632,(R (R Z5040 u48 48) u112 112),Z632,Z632⟩,⟨Z1564,(R Z5556 u107 107),Z1564,Z1564⟩,⟨Z2613,Z6743,Z2613,Z2613⟩,⟨Z3756,(R Z7465 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z881,Z5290,Z881,Z881⟩,⟨Z1824,(R Z5642 u96 96),Z1824,Z1824⟩,⟨Z2843,(R Z6899 u116 116),Z2843,Z2843⟩,⟨Z4691,(R Z7648 u28 28),Z4691,Z4691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4857 u76 76),(R Z7796 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5402 u48 48) u112 112),Z1105,Z1105⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5750,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z3254,Z7075,Z3254,Z3254⟩⟩,⟨⟨Z461,Z4962,Z461,Z461⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5827,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7304,Z3500,Z3500⟩⟩,⟨⟨Z680,Z5198,Z680,Z680⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5577,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z6789,Z2659,Z2659⟩,⟨Z4205,(R Z7510 u116 116),Z4205,Z4205⟩⟩,⟨⟨(R u84 Z903 84),Z5312,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨Z2897,Z6931,Z2897,Z2897⟩,⟨(R Z4768 u76 76),(R Z7696 u28 28),(R Z4768 u76 76),(R Z4768 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4800 u76 76) u96 96),(R (R Z7744 u28 28) u98 98),(R u1 Z14 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5347 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1905,(R (R Z5692 u48 48) u112 112),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z6979,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4885 u48 48) u76 76) u112 112),(R Z7844 u116 116),(R u7 Z305 7)⟩,⟨Z1191,Z5425,Z1191,Z1191⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5780,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7188,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u15 15),Z4996,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1392,(R Z5511 u96 96),Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R (R Z5848 u48 48) u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7422,Z3613,Z3613⟩⟩,⟨⟨Z770,(R Z5237 u96 96),Z770,Z770⟩,⟨Z1730,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1730,Z1730⟩,⟨(R Z2691 u20 20),Z6853,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4399,(R Z7578 u28 28),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4821 u76 76),(R Z7762 u28 28),(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5370,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,(R (R Z5710 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4901 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),Z5448,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2215 u171 171),(R (R (R Z5798 u48 48) u107 107) u112 112),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3412,Z7239,Z3412,Z3412⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R Z5022 u48 48) u107 107) u112 112),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5540,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2564,Z5864,Z2564,Z2564⟩,⟨Z3670,(R Z7450 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R Z5630 u96 96),Z1794,Z1794⟩,⟨(R (R Z2770 u118 118) u125 125),Z6887,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4625,Z7604,Z4625,Z4625⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4840 u76 76) u107 107),(R Z7780 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5389 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1997 7),(R (R Z5736 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,(R Z7043 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4946,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5469,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z5815 u107 107),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3449,(R Z7268 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z644,Z5044,Z644,Z644⟩,⟨(R Z1578 u15 15),Z5563,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2622,Z6753,Z2622,Z2622⟩,⟨Z3795,Z7473,Z3795,Z3795⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5295 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R Z5648 u96 96),Z1828,Z1828⟩,⟨Z2852,Z6905,Z2852,Z2852⟩,⟨(R (R Z4738 u76 76) u96 96),Z7656,(R (R Z4738 u76 76) u96 96),(R (R Z4738 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z267,(R Z4863 u76 76),(R Z7808 u98 98),Z267⟩,⟨(R Z1125 u118 118),Z5406,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2093 57),(R Z5759 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3263 u125 125),Z7079,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z476,(R Z4966 u96 96),Z476,Z476⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5491 u48 48) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5832,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,(R (R Z7354 u28 28) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5204,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1668 1),Z5582,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2663 u116 116),Z6802,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4243,(R Z7522 u28 28),Z4243,Z4243⟩⟩,⟨⟨Z907,(R Z5318 u107 107),Z907,Z907⟩,⟨(R Z1866 u98 98),Z5670,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6937,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R Z4774 u76 76),Z7723,(R Z4774 u76 76),(R Z4774 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4806 u48 48) u76 76) u112 112),(R Z7749 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),Z5353,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5696,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3018,Z6983,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R Z4889 u76 76),Z7850,(R u7 Z310 7)⟩,⟨(R Z1203 u20 20),(R Z5431 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5784,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩,⟨⟨Z548,Z5002,Z548,Z548⟩,⟨(R u84 Z1429 84),(R Z5516 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),(R (R Z5852 u48 48) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,Z7433,Z3637,Z3637⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5245 u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1735,(R Z5614 u96 96),Z1735,Z1735⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6861 u98 98) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4435 u96 96) u107 107),(R Z7590 u28 28),(R (R Z4435 u96 96) u107 107),(R (R Z4435 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4825 u76 76),(R (R Z7766 u28 28) u116 116),(R u1 Z43 1)⟩,⟨Z1034,Z5377,Z1034,Z1034⟩,⟨(R (R Z1974 u110 110) u118 118),Z5715,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),(R Z7010 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4922,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,(R Z5802 u107 107),Z2246,Z2246⟩,⟨Z3420,(R Z7250 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z620 u15 15),(R Z5027 u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1499 u125 125),Z5545,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z5869,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3692,Z7456,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z851 65),Z5276,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z5634 u48 48) u96 96) u112 112),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2828,(R Z6891 u28 28),Z2828,Z2828⟩,⟨(R (R Z4655 u48 48) u112 112),Z7627,(R (R Z4655 u48 48) u112 112),(R (R Z4655 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨Z163,(R Z4846 u76 76),Z7787,Z163⟩,⟨Z1079,Z5394,Z1079,Z1079⟩,⟨(R Z2052 u48 48),Z5740,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7053,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z446,Z4950,Z446,Z446⟩,⟨Z1317,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5819 u48 48) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3472,Z7283,Z3472,Z3472⟩⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨(R u79 Z1595 79),(R (R Z5568 u48 48) u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2634 u179 179),(R Z6762 u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3823,Z7483,Z3823,Z3823⟩⟩,⟨⟨(R Z890 u20 20),Z5300,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1832,(R Z5652 u96 96),Z1832,Z1832⟩,⟨(R (R Z2874 u87 87) u103 103),Z6913,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨(R Z4743 u76 76),(R Z7663 u98 98),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨Z272,(R (R Z4868 u76 76) u107 107),Z7818,Z272⟩,⟨(R u7 Z1132 7),Z5411,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z5768 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7128 u28 28),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z486,(R (R Z4972 u48 48) u112 112),Z486,Z486⟩,⟨Z1368,Z5495,Z1368,Z1368⟩,⟨Z2401,Z5836,Z2401,Z2401⟩,⟨Z3522,Z7388,Z3522,Z3522⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5209 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5588 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6829 u28 28),Z2668,Z2668⟩,⟨Z4265,(R (R Z7529 u28 28) u116 116),Z4265,Z4265⟩⟩,⟨⟨Z915,Z5325,Z915,Z915⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z5675 u107 107),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u128 Z2924 128),(R Z6944 u116 116),(R u128 Z2924 128),(R u128 Z2924 128)⟩,⟨(R Z4782 u76 76),Z7731,(R Z4782 u76 76),(R Z4782 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4810 u76 76),(R Z7753 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),Z5358,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z6992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4893 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z5436 u48 48) u96 96) u112 112),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2194,Z5788,Z2194,Z2194⟩,⟨Z3378,Z7204,Z3378,Z3378⟩⟩,⟨⟨Z555,Z5010,Z555,Z555⟩,⟨Z1461,(R Z5523 u107 107),Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7440,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5251 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5619 u96 96) u107 107),Z1773,Z1773⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z6867 u116 116),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,⟨(R (R Z4527 u48 48) u112 112),(R Z7594 u28 28),(R (R Z4527 u48 48) u112 112),(R (R Z4527 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4832 u76 76) u96 96),(R Z7771 u98 98),(R u65 Z63 65)⟩,⟨Z1049,Z5381,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5720 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7019,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z415 65),Z4933,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5461,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R Z5807 u107 107),Z2256,Z2256⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5036 u48 48) u112 112),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1557,Z5550,Z1557,Z1557⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6725,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3729,Z7460,Z3729,Z3729⟩⟩,⟨⟨Z859,(R Z5284 u107 107),Z859,Z859⟩,⟨Z1820,(R Z5638 u96 96),Z1820,Z1820⟩,⟨Z2836,Z6895,Z2836,Z2836⟩,⟨(R (R Z4667 u48 48) u112 112),(R Z7633 u28 28),(R (R Z4667 u48 48) u112 112),(R (R Z4667 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4852 u48 48) u76 76) u112 112),(R Z7792 u116 116),(R u84 Z183 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5398 u48 48) u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5744,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u128 Z3244 128),Z7070,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z454,Z4956,Z454,Z454⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5479 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2313,Z5823,Z2313,Z2313⟩,⟨Z3491,Z7294,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5054,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5572,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2655,(R Z6783 u28 28),Z2655,Z2655⟩,⟨Z3866,(R Z7488 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z895,Z5305,Z895,Z895⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2878,(R Z6922 u28 28),Z2878,Z2878⟩,⟨(R Z4747 u76 76),(R Z7690 u28 28),(R Z4747 u76 76),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4873 u76 76) u107 107),Z7827,Z293⟩,⟨(R u7 Z1141 7),Z5415,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R (R Z5772 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7133 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z490 u76 76),(R Z4981 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1377,Z5500,Z1377,Z1377⟩,⟨Z2418,(R (R Z5840 u48 48) u112 112),Z2418,Z2418⟩,⟨Z3547,(R Z7413 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5220,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1704 65),(R Z5594 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z6841 u28 28),Z2674,Z2674⟩,⟨Z4291,Z7535,Z4291,Z4291⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5333 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1877,(R Z5679 u107 107),Z1877,Z1877⟩,⟨(R u57 Z2941 57),(R Z6957 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4789 u76 76),(R Z7736 u28 28),(R Z4789 u76 76),(R Z4789 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38799 ok38799)
