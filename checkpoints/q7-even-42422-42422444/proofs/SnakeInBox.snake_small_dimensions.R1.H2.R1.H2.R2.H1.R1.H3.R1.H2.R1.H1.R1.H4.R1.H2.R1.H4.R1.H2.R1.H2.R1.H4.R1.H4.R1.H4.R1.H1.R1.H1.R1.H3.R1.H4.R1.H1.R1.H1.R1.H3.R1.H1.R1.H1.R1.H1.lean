import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 111059801817096) (lf 57349)) (node (lf 123156108083344) (lf 1080989262411497479) (lf 123156108083344) (lf 123156108083344)) (node (lf 119310502109321) (lf 8043600170231632674868) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574767) (lf 126452293746772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13490069641) (lf 13422878748) (lf 93468420816916) (lf 13490069641)) (node (lf 58827831894059) (lf 864774696976515096) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 1035927976698921014) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1117024657439916144) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 100059450884107) (lf 8781650062872800903194) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1080962874132037660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 123151745450042) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 1130514567479771162) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 1080969473014235200) (lf 118760007204926) (lf 119307280507017)) (node (lf 11584834533905444192282) (lf 1035947767908483100) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 123158724870228) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 16846143582) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3539321) (lf 84671790792716) (lf 1204359)) (node (lf 1351717) (lf 128652189614186) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 8855301945472603127860) (lf 15772246211) (lf 15772246211)) (node (lf 1080995317913796782) (lf 8855446079352376918102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887652997286160605194) (lf 126453166161948) (lf 972858889278636052) (lf 9887652997286160605194)) (node (lf 1351106279510458404) (lf 1053925882802634776) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610110882003) (lf 1008916279908368438) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905708437720) (lf 1130534357481406472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 7969759141945038684196) (lf 46732801155093)) (node (lf 16174817457) (lf 105557411708956) (lf 16174817457) (lf 16174817457)) (node (lf 69825364451415) (lf 1035951066443415610) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 16443015204) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 119852807913483) (lf 999903577189695550) (lf 50031738707987)) (node (lf 12886466742) (lf 1053968763756265500) (lf 12886466742) (lf 12886466742)) (node (lf 6912794663) (lf 1026943873765376096) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 16844980294) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 819738704393715736) (lf 96766418878476) (lf 4630618117)) (node (lf 15369281669) (lf 1026904284635299864) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 98964502904884) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525040) (lf 9150593986731289870426) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1187975) (lf 109962705862663) (lf 111060741341206) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1008889887871205400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769431) (lf 963870384271835190) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640382) (lf 1130500273425743892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 119852807700491) (lf 111061815083046) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 1026926274868150300) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510338137) (lf 1035937878343729216) (lf 6510338137) (lf 6510338137)) (node (lf 3326241) (lf 1130525563401519142) (lf 3326241) (lf 3326241))) (node (node (lf 2214830093) (lf 9060728916) (lf 2214830093) (lf 2214830093)) (node (lf 869299194305052832) (lf 900825490133614636) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 197920146980966) (lf 1117024662405972080) (lf 197920146980966) (lf 197920146980966)) (node (lf 3293515) (lf 81372987424776) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 6125012668180596998164) (lf 319495)) (node (lf 15503581351) (lf 8855247886883911794712) (lf 15503581351) (lf 15503581351)) (node (lf 1513271053890756624) (lf 8486529193584326639668) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2056371) (lf 1035951068054077536) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 98961684070411) (lf 7010528444612839030810) (lf 5435957257)) (node (lf 7449600047) (lf 981879282806915100) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930329) (lf 963875879145439290) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260675) (lf 1130507970141470742) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 109964048785472) (lf 130853293113386) (lf 13745439023113)) (node (lf 105015642841239) (lf 119852807913500) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589619360) (lf 8855419045659984740416) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375405) (lf 134701986218032) (lf 3375405) (lf 3375405))) (node (node (lf 53328528777241) (lf 1080983766665396314) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459212463387459588) (lf 9150548925446248644652) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224444022773874507946) (lf 1117012562409111636) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3318163) (lf 8191075019440519381000) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 8781505937789120135176) (lf 155659)) (node (lf 1335331) (lf 1117018061242564708) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 109963242848308) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438291535) (lf 1117024657037197396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 106507) (lf 9328820252) (lf 104463537258516) (lf 106507)) (node (lf 129204361715875) (lf 109961364013080) (lf 129204361715875) (lf 129204361715875)) (node (lf 52232775721043) (lf 864791189650931766) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712130775) (lf 1130491476527284232) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 109963377696822) (lf 111061412429856) (lf 12013707411)) (node (lf 11216124835161333661712) (lf 864791188308672540) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1126020317460381850) (lf 136347495596090) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 1130494776672829472) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394313) (lf 13422911572) (lf 14496235590) (lf 119307817394313)) (node (lf 105565801316524) (lf 119855223881756) (lf 105565801316524) (lf 105565801316524)) (node (lf 125909316706469) (lf 131954818023508) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 138001460543550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3359103) (lf 8781343810401557757964) (lf 1335435)) (node (lf 55528894275589) (lf 131950724497520) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058124478159274122) (lf 1035937877538422836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 9150611998930776129622) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774698310208405636) (lf 131948911755275) (lf 5903651740395191353366) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8043744270026546003992) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631447) (lf 109963377623094) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 1130493675819008012) (lf 2105595) (lf 2105595))) (node (node (lf 83418980840614172431630340) (lf 1080963975456096310) (lf 111061680865316) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 119852807700508) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424395685918) (lf 1080990361923141690) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490073) (lf 1130514568150859812) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 125353654517844) (lf 1071967769371164742) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1080992560946429980) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 123158725116000) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 138004682096710) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 109961364430872) (lf 9395896332) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 1116976278524887064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 8855401024664405458996) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 8855473103149164445786) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 855766397270605846) (lf 1695883)) (node (lf 8707709974640019669132) (lf 1026904286380720152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 981884782781349942) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 1103492969312894996) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546408279781031942) (lf 125351036928011) (lf 130853024677926) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 105561572507676) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 963875879145603136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 1130507971483648042) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096835744) (lf 1008916279237279788) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1630363545429098538) (lf 1008923970718318676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3260753) (lf 6272568599774962565128) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 94560953008139) (lf 693635711173345300) (lf 1368199)) (node (lf 11208532105) (lf 7084369463003828371480) (lf 11208532105) (lf 11208532105)) (node (lf 5839151171) (lf 8855473082258443518004) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 9150621013826612281444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 963869285632622644) (lf 111061009776666) (lf 9731940489)) (node (lf 16040468655) (lf 1116987273641295900) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454570648) (lf 1080969471201902650) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3514795) (lf 137998776270870) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 105562445086784) (lf 1071950177185087530) (lf 48929945346057)) (node (lf 855784546461073558) (lf 128649974677532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181492323) (lf 1008911878103760960) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 1130534360165761072) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293657) (lf 1026943867054456839) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571876035) (lf 8855464070661142249516) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906726061) (lf 1053965465221333076) (lf 15906726061) (lf 15906726061)) (node (lf 3457381) (lf 7453232278088559411208) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 6272559594774731063308) (lf 548883)) (node (lf 11208532131) (lf 1053968765970890854) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1053941275965210676) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 8412697199984778100822) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1155211) (lf 119855827861532) (lf 9932767252) (lf 1155211)) (node (lf 1053936882281627786) (lf 1080973871933161496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232775720983) (lf 8412580088802280210486) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 16442785800) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 100064886947894) (lf 8781505950983259668512) (lf 14161207443)) (node (lf 16174686383) (lf 981884780365135900) (lf 16174686383) (lf 16174686383)) (node (lf 745501) (lf 1080981565829988410) (lf 745501) (lf 745501)) (node (lf 3326223) (lf 1130507970812559392) (lf 3326223) (lf 3326223))) (node (node (lf 972861642219094152) (lf 123158725189728) (lf 118760812511306) (lf 972861642219094152)) (node (lf 35738356211759) (lf 1080987063388209180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099004218327990436) (lf 1026938376207237206) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211583) (lf 1103512763341062206) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3473791) (lf 7453205258689818394636) (lf 1597603)) (node (lf 12148056227) (lf 810731499300290584) (lf 12148056227) (lf 12148056227)) (node (lf 15839346884) (lf 963869282075836468) (lf 15839346884) (lf 15839346884)) (node (lf 62129856716849) (lf 1035945570495938646) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 136347495137291) (lf 87970996813846) (lf 385041)) (node (lf 130303739125901) (lf 8855401009271242670104) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571222) (lf 1035927976699134006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 16845471756) (lf 2105581) (lf 2105581))) (node (node (lf 83572884127876) (lf 105557411708939) (lf 8781505953182282924068) (lf 83572884127876)) (node (lf 3959873587) (lf 131948912001052) (lf 3959873587) (lf 3959873587)) (node (lf 123710025162959) (lf 1117024657037197370) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 1130500274633703462) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 128652189450324) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 136347898544156) (lf 175926222913568) (lf 175926222913568)) (node (lf 135255434215590) (lf 125357748371556) (lf 135255434215590) (lf 135255434215590)) (node (lf 3211591) (lf 138003205521488) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 83572212531224) (lf 7969849200743446724620) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 774702704428941336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 8486484157588052852788) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 1053962168028708954) (lf 2007251) (lf 2007251))) (node (node (lf 927837190414745734) (lf 1116987274916986924) (lf 6493974574551758274586) (lf 927837190414745734)) (node (lf 3288719399) (lf 9150638986443679940632) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509769) (lf 8855473083357955145782) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1130488178931875862) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145171) (lf 128652189450298) (lf 909818389160575014) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 123158724870172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287299617) (lf 1035933474257272896) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 1130525563669954602) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1080981567373705302) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 109962706534444) (lf 5033746499) (lf 5033746499)) (node (lf 131407546245347) (lf 1080981565829988436) (lf 131407546245347) (lf 131407546245347)) (node (lf 3391829) (lf 6125012661583527231496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188959098322862084) (lf 98959536390155) (lf 6493974571253223391252) (lf 1188959098322862084)) (node (lf 11812520100) (lf 109961363800088) (lf 11812520100) (lf 11812520100)) (node (lf 14430134419) (lf 1080962875072053300) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1117018060370149476) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1026919677798285323) (lf 7969849208440028119066) (lf 11879456905)) (node (lf 12819226791) (lf 109963242799132) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 119860189937722) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1103469879971020826) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 1008911876090232839) (lf 118759067680816) (lf 48930482233353)) (node (lf 1107989974220062870) (lf 981902372551442460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789635) (lf 8855473088855513284672) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 2007110) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 1053965467436007520) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 8855491092258906521644) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941733) (lf 1035953265466703956) (lf 1941733) (lf 1941733)) (node (lf 3309929) (lf 7010528434717234380808) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7969660049559096819724) (lf 1138821)) (node (lf 11476983971) (lf 126452897923174) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 864790090139303988) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058031) (lf 9150566962934502342742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 123154631229468) (lf 855765297758978068) (lf 1155085)) (node (lf 26941055131661) (lf 981868287690965016) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 864791192469504054) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 1130514566271811592) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 8781559994178788212768) (lf 1220629)) (node (lf 16174686381) (lf 1053942375476805660) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 1053962166686400570) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1130525562998865952) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 136352864755832) (lf 130856782774366) (lf 32437673631771)) (node (lf 69823216705583) (lf 1053967664244621340) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913024071) (lf 1035947774485250138) (lf 6913024071) (lf 6913024071)) (node (lf 3350935) (lf 138001863278660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 83572212072472) (lf 93467883945996) (lf 2483101701)) (node (lf 11611185285) (lf 83568521084952) (lf 11611185285) (lf 11611185285)) (node (lf 15839297676) (lf 1035926877187506228) (lf 15839297676) (lf 15839297676)) (node (lf 1153054011731837104) (lf 8412724223781565628506) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385055) (lf 810742494416699403) (lf 7453223278585886048278) (lf 385055)) (node (lf 103915728511117) (lf 8412724187497681911832) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 100064014532662) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 1130534357749841932) (lf 1941693) (lf 1941693))) (node (node (lf 98966248267908) (lf 5637619723) (lf 96768163708966) (lf 98966248267908)) (node (lf 12282388643) (lf 105558753935388) (lf 12282388643) (lf 12282388643)) (node (lf 123160269373646) (lf 963880284305670208) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 137999849930790) (lf 3178785) (lf 3178785))) (node (node (lf 1946378261) (lf 136347495596039) (lf 1946378261) (lf 1946378261)) (node (lf 141300197744817) (lf 900819992575393836) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016421) (lf 126457259999334) (lf 8121016421) (lf 8121016421)) (node (lf 3342663) (lf 1130525566756962392) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 1008889888743620632) (lf 82473304375316) (lf 13221666949)) (node (lf 11745419427) (lf 810731501447970840) (lf 11745419427) (lf 11745419427)) (node (lf 1513262256791076880) (lf 8486511179185817124916) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023635) (lf 8486529217773582450784) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 98965375107124) (lf 7453223280784909303834) (lf 3288473613)) (node (lf 4228243499) (lf 810742494416699420) (lf 4228243499) (lf 4228243499)) (node (lf 119311441666201) (lf 1080963974583681078) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 1103478675795738646) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198214) (lf 136348770959418) (lf 8781442906086034505770) (lf 963870386017198214)) (node (lf 34638307581975) (lf 131954818023452) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668568) (lf 963875881829974080) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244331) (lf 1130507971886301232) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 1008926172627337306) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1080958476085788716) (lf 15235326147) (lf 15235326147)) (node (lf 9224444023324234498250) (lf 1026940568519524436) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3162463) (lf 6125039683181291503624) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10268778629) (lf 3892543499) (lf 7969714097152671875092) (lf 10268778629)) (node (lf 11812503688) (lf 1080947480969297944) (lf 11812503688) (lf 11812503688)) (node (lf 5704933445) (lf 963870381587251254) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 1080990362862747750) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1116991672695062580) (lf 1071941381092065306) (lf 1543675923)) (node (lf 35737416622125) (lf 1008905279020367900) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107521051) (lf 136352864600122) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 1130500273828397082) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1026926277485690944) (lf 8781650074967428808752) (lf 84122774184073)) (node (lf 1414164371814629418) (lf 1080981565829988380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1080969472141819968) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 2007120) (lf 3424565) (lf 3424565))) (node (node (lf 123705863905425) (lf 1117015861950873696) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027664488512300269574) (lf 1116987274044571692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856929895) (lf 125352782102612) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441003) (lf 8781415865796572561416) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 118756383326216) (lf 155653)) (node (lf 123158188531864) (lf 1080989263955099748) (lf 123158188531864) (lf 123158188531864)) (node (lf 14497161412) (lf 8486322028001467220020) (lf 14497161412) (lf 14497161412)) (node (lf 69826438324327) (lf 1080992560946430036) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 13490135177) (lf 13422911516) (lf 96766955749396) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 7896071238244798824472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704818709) (lf 1080963973643714614) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 1130480481410842632) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 100064886734902) (lf 91270202834976) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 1116991671687872540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1126021967331868874) (lf 125351037141050) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 137999044706330) (lf 3293453) (lf 3293453))) (node (node (lf 88520954912905) (lf 1116998270033264704) (lf 122058542137406) (lf 88520954912905)) (node (lf 12953559221) (lf 1053962166686400540) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 125357748158548) (lf 6778806309) (lf 6778806309)) (node (lf 3424567) (lf 16443621486) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3187075) (lf 7010456379322219577356) (lf 1335431)) (node (lf 29140078338083) (lf 1117024658043895920) (lf 29140078338083) (lf 29140078338083)) (node (lf 15772377291) (lf 109963243061300) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 9150593984532266614870) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940485) (lf 128649974218763) (lf 972858889278717972) (lf 9731940485)) (node (lf 1351106279510458380) (lf 1080947480969510936) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748119) (lf 1026930678417883190) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200461528) (lf 1103466580496564236) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801187861) (lf 1035927979182309430) (lf 8781415881189735350308) (lf 46732801187861)) (node (lf 16174686353) (lf 13422247964) (lf 16174686353) (lf 16174686353)) (node (lf 69825364418591) (lf 1080989262411497530) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293463) (lf 16845668388) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 119856096297044) (lf 8191327250706466537534) (lf 85231410240267290920763402)) (node (lf 12886466734) (lf 1080990361923141660) (lf 12886466734) (lf 12886466734)) (node (lf 61029808365639) (lf 1035951073020133472) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 134705073340486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 864774695634010119) (lf 7969786150348663422988) (lf 2483200005)) (node (lf 125906229502117) (lf 1035911484024258584) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 8043744285419708792884) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 1008926171754922074) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 94563637493771) (lf 118757322850326) (lf 1433745)) (node (lf 8707709976289488486564) (lf 8486529178191163850776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348761) (lf 8265123229802647207990) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563509310) (lf 16442884116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 119856096297018) (lf 11140726822) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 1035933474257109020) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338129) (lf 1053952276853243968) (lf 6510338129) (lf 6510338129)) (node (lf 3178789) (lf 1130534359494672422) (lf 3178789) (lf 3178789))) (node (node (lf 1946329101) (lf 8456405003) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231151792) (lf 864785692092792876) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925227) (lf 131954818138224) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 7010429355525432049672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 1116976279800709144) (lf 6272586620770541846548) (lf 581639)) (node (lf 15503646887) (lf 9150395792063801491480) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 8855464075059188760628) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1080987064327864416) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 98965375320116) (lf 7969759136447480545306) (lf 3288604689)) (node (lf 11879702699) (lf 1008900880973791260) (lf 11879702699) (lf 11879702699)) (node (lf 136903761928345) (lf 981890277923356730) (lf 136903761928345) (lf 136903761928345)) (node (lf 3318163) (lf 134700241305622) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 109964048818240) (lf 855777392386883626) (lf 48929945346069)) (node (lf 105015642742935) (lf 123151745450012) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 981890280339488832) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 138000521101360) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 1117012563684425818) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221259480481796) (lf 8486484153190006341676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 119855223881812) (lf 16175177963) (lf 16175177963)) (node (lf 3342687) (lf 6272640657369000624136) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 8191264170624869285896) (lf 286731)) (node (lf 2617548835) (lf 125353386295396) (lf 2617548835) (lf 2617548835)) (node (lf 14497161352) (lf 98961684119604) (lf 14497161352) (lf 14497161352)) (node (lf 69826438291503) (lf 131949851967572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 221195) (lf 117656804573212) (lf 107762072190996) (lf 221195)) (node (lf 783720904639398026) (lf 963880281621315608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106587207) (lf 7896071254737473241142) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 1130494775062216712) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 109963377729590) (lf 118757993938976) (lf 14161191059)) (node (lf 11879702701) (lf 109963377033244) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956382669815962) (lf 8456405050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 1130496975696117792) (lf 3244303) (lf 3244303))) (node (node (lf 720660063086346376) (lf 117661167050838) (lf 14898937926) (lf 720660063086346376)) (node (lf 1564735) (lf 1026943867054456860) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 136352864600148) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 1130514569895690302) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3383707) (lf 6272613637970259607564) (lf 1597579)) (node (lf 10773132750418740527108) (lf 136348502573176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713357) (lf 1080973873812209716) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 1026938371241181270) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 131950724382748) (lf 6125012669280108625942) (lf 139275)) (node (lf 97318390292621) (lf 8265105198911463276568) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068439) (lf 981884780365381686) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056429) (lf 1130494775330652172) (lf 2056429) (lf 2056429))) (node (node (lf 99516071190675) (lf 1116992772206690358) (lf 118758262374436) (lf 99516071190675)) (node (lf 3691421747) (lf 123151745237020) (lf 3691421747) (lf 3691421747)) (node (lf 105785658223678075989245982) (lf 126452293746746) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162395) (lf 1130525563267301412) (lf 3162395) (lf 3162395))) (node (node (lf 10403070090) (lf 126452897726548) (lf 122052099571782) (lf 10403070090)) (node (lf 35738356162593) (lf 1117021358502264860) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255904018658) (lf 1035953272043389028) (lf 135255904018658) (lf 135255904018658)) (node (lf 3227973) (lf 138002265931850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 109961364463640) (lf 118756651761676) (lf 10000343173)) (node (lf 1368103) (lf 83571339657240) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 963869284760207412) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 9150621008329054142554) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 7969849206241004863510) (lf 1433735)) (node (lf 8707709976289488437388) (lf 8855473066865280729112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865689) (lf 8486529194683838267446) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 134700107169812) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615582834835) (lf 125353654517818) (lf 7231979452087373643814) (lf 100615582834835)) (node (lf 103915996881045) (lf 13422460956) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332689952801) (lf 981890277923520576) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 138000118366250) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 1026938371845161046) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1035937877001551916) (lf 1597507) (lf 1597507)) (node (lf 1630363545428901930) (lf 1026938369496236116) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3293521) (lf 82472499068936) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 94567328481308) (lf 7969687075554907602964) (lf 1122313)) (node (lf 11879637129) (lf 8855256894083166552088) (lf 11879637129) (lf 11879637129)) (node (lf 5839151123) (lf 9150620987438333214772) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 1035953267077333092) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 981883680853491723) (lf 118757591285786) (lf 10805715085)) (node (lf 11745452199) (lf 819754091852234780) (lf 11745452199) (lf 11745452199)) (node (lf 1117012018962432152) (lf 1116998268757737530) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3547567) (lf 1103500666028621846) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 963875882433953856) (lf 104465416306736) (lf 18143619751945)) (node (lf 1107989974220161190) (lf 131948912214044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6913024035) (lf 8486529200181396406336) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 16443228222) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 1026943869403299936) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369543875) (lf 9150611975841031946284) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 1080987063388209236) (lf 16175177957) (lf 16175177957)) (node (lf 3539301) (lf 8191102041038283653128) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 81373255860236) (lf 548899)) (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 1080962874132086836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090831) (lf 8486484176279750525014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269899) (lf 119852807454731) (lf 118757188632596) (lf 1269899)) (node (lf 1053937981793255562) (lf 1117002668952191000) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426915254343) (lf 8486367065097252634678) (lf 65426915254343) (lf 65426915254343)) (node (lf 1117028512710705334) (lf 16845438984) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013756563) (lf 963870384875814966) (lf 909815090625691680) (lf 12013756563)) (node (lf 132504104607919) (lf 1008906378532012060) (lf 132504104607919) (lf 132504104607919)) (node (lf 794709) (lf 117656200593466) (lf 794709) (lf 794709)) (node (lf 3178773) (lf 137999447277600) (lf 3178773) (lf 3178773))) (node (node (lf 972865490711134344) (lf 125357748445284) (lf 122059347443786) (lf 972865490711134344)) (node (lf 69823350956087) (lf 1117015860944044060) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 1080981571735781462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 1130534361105285182) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7969714092754625363980) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 83566776254488) (lf 15369281699) (lf 15369281699)) (node (lf 13557596300) (lf 981883680853753908) (lf 13557596300) (lf 13557596300)) (node (lf 7583965233) (lf 9150666042126304673878) (lf 7583965233) (lf 7583965233))) (node (node (lf 647185) (lf 136348770959388) (lf 7010483406417541988374) (lf 647185)) (node (lf 103915728511141) (lf 9150548914451132366872) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108004270019068054) (lf 1053942375477051446) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105533) (lf 1130507969470382092) (lf 2105533) (lf 2105533))) (node (node (lf 98966248267922) (lf 105562444922938) (lf 93469628776486) (lf 98966248267922)) (node (lf 12282405043) (lf 136347495383068) (lf 12282405043) (lf 12282405043)) (node (lf 122610245099727) (lf 131949851967546) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293467) (lf 16443031590) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 131948912214023) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 900818893063749676) (lf 106115691421873) (lf 106115691421873)) (node (lf 135255904018598) (lf 1053968770064531558) (lf 135255904018598) (lf 135255904018598)) (node (lf 3227975) (lf 138003608223824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 8781505939988143390732) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 9150359763266782461976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714443) (lf 8855419039062914973748) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 9150666044325327929434) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 94567329153068) (lf 87971265249306) (lf 1187857)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930391) (lf 1035927978309894198) (lf 136904298930391) (lf 136904298930391)) (node (lf 1157561459784024256) (lf 1130491477466808342) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819738705199775878) (lf 131948912001035) (lf 8781559997477323096102) (lf 819738705199775878)) (node (lf 9002857884217955877012) (lf 125357748158492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025179297) (lf 1080969471202066496) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 1130534359763107882) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 963864884029325356) (lf 5570650179) (lf 5570650179)) (node (lf 131407411962059) (lf 1117010363385823316) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359063) (lf 6272586614173472079880) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188963496369373188) (lf 98965375057948) (lf 87970862596116) (lf 1188963496369373188)) (node (lf 96768164659336) (lf 83568521330712) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569923) (lf 864791188308705334) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 8855491124144743727206) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879587985) (lf 1035926879670681652) (lf 8191210137324945391642) (lf 11879587985)) (node (lf 16040452263) (lf 98961684070428) (lf 16040452263) (lf 16040452263)) (node (lf 6376087627) (lf 123158724870202) (lf 6376087627) (lf 6376087627)) (node (lf 3227913) (lf 1130491477735243802) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454868) (lf 1008911878707740736) (lf 130853695766576) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 1008923970718318620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 1035933475868033088) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 2056262) (lf 3326257) (lf 3326257))) (node (node (lf 87046201075363972919787536) (lf 1080987064931844192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543813) (lf 9150638997438796218412) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 1053967664244621396) (lf 15906676909) (lf 15906676909)) (node (lf 3342697) (lf 765686708141637640) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 5682272791614206427148) (lf 1204357)) (node (lf 12013887651) (lf 126453166358630) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 8043645206227906461748) (lf 14698537163) (lf 14698537163)) (node (lf 131407411994831) (lf 981902374967394390) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 125351036682251) (lf 855765298430066708) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1008889885857841176) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 109963377279030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 137997836746760) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801122323) (lf 1008906381418037302) (lf 91270471270436) (lf 46732801122323)) (node (lf 132504104607917) (lf 1080963973643681820) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 1080983764853276730) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 1130534359092019232) (lf 3326229) (lf 3326229))) (node (node (lf 50029725442067) (lf 13422878846) (lf 882809985267433534) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 1080989262411497500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449927751) (lf 1053962172994764890) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 1130534361507938372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 810731504870522904) (lf 7010528436916257636364) (lf 4630585349)) (node (lf 15369347237) (lf 963853888912588824) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 1053941275965423668) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 8486511200076538052698) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647199) (lf 819749693805658123) (lf 91269531746326) (lf 647199)) (node (lf 130304007577741) (lf 8486511163792654336024) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 8043744286519220420662) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058959936815292) (lf 1130494775867523092) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 9328820282) (lf 104464745218086) (lf 1237015)) (node (lf 12282388627) (lf 963875879145439260) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340878) (lf 981894682815184960) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211553) (lf 1130514568285077542) (lf 3211553) (lf 3211553))) (node (node (lf 1946378253) (lf 136348502523988) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744801) (lf 819749695819005996) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121098343) (lf 1080992566852059242) (lf 8121098343) (lf 8121098343)) (node (lf 3162443) (lf 1103512765085892696) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 1026904286984699928) (lf 7010438369321756573716) (lf 13221798021)) (node (lf 12282290339) (lf 8043591147639215128600) (lf 12282290339) (lf 12282290339)) (node (lf 1513271052884099088) (lf 8855446060660679245876) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023603) (lf 9150612004428334268512) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 864790088797028363) (lf 91269800181786) (lf 5435957261)) (node (lf 7449468971) (lf 819749693805658140) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043033) (lf 1116992771602710582) (lf 136903762043033) (lf 136903762043033)) (node (lf 3219847) (lf 1130500273559961622) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 8456192011) (lf 104465013653546) (lf 963870385950048390)) (node (lf 11437512784544503578662) (lf 136352864600092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709958062240) (lf 8265123235300205346880) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 134701986136112) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1116987273641623596) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498218) (lf 1035947767908483156) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3211615) (lf 87970057289736) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13490004101) (lf 9328607260) (lf 90169885884436) (lf 13490004101)) (node (lf 1400875) (lf 1116976278525132824) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 981884780365168694) (lf 5704933397) (lf 5704933397)) (node (lf 8523800679) (lf 1117019159881777254) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 98965107228724) (lf 7969903251635556663322) (lf 1812111379)) (node (lf 62126769446959) (lf 1026919677798285340) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909840411) (lf 13422805050) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 16845586458) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507029) (lf 1035933476740448320) (lf 12751257662) (lf 119307280507029)) (node (lf 1414164371814629402) (lf 1117010363385823260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442819) (lf 1116998269160849472) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 2056272) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454617) (lf 123154363039840) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736546106338197510) (lf 7084369478396991160372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574827) (lf 1053968763756265556) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457387) (lf 7010555456314998652936) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 130851011411976) (lf 286725)) (node (lf 123158188531856) (lf 1080989262411497483) (lf 123158188531856) (lf 123158188531856)) (node (lf 118760746287240) (lf 8855256909476329340980) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438324303) (lf 1117021358502264916) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379382255801213173892) (lf 9060384796) (lf 7010555462912068419604) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 8855301930079440338968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544182333624451366932) (lf 1116992771199549494) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 1130485978969063432) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 747685504442744864) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 98964502642716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1126021967331868826) (lf 126450682986554) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 1130525562596212762) (lf 3326221) (lf 3326221))) (node (node (lf 119307817394325) (lf 105562445430848) (lf 130854635290686) (lf 119307817394325)) (node (lf 12953559213) (lf 1080983764853276700) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 126457259802708) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 16846274670) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3219847) (lf 7453178237092054122508) (lf 1597575)) (node (lf 55528894275619) (lf 1117024658312331376) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314800843) (lf 981894682009878580) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 8486529212276024311894) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 11611021453) (lf 128652189450268) (lf 8191327227616722354196) (lf 11611021453)) (node (lf 1351104630041640972) (lf 1116976278525345816) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804653084887) (lf 1035937877672640566) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056427) (lf 1103469879031496716) (lf 2056427) (lf 2056427))) (node (node (lf 83417800140907063963435012) (lf 1053942377691824182) (lf 7969786163542802956324) (lf 83417800140907063963435012)) (node (lf 132504104607889) (lf 5637619740) (lf 132504104607889) (lf 132504104607889)) (node (lf 105784551419033653416149022) (lf 125352782102586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 1130507971080994852) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 123154362794068) (lf 8781623061066245931070) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 1117019159478976540) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 1080987069293920352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 138003608223814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 864774700399067160) (lf 104463000387596) (lf 4630683653)) (node (lf 125905692565637) (lf 1053925882802176024) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 8265105214304626065460) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1026940570264436826) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 94567328809004) (lf 122055857782806) (lf 1695889)) (node (lf 8707655931444491223180) (lf 8855464059666025971736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882073) (lf 8486484158687564480566) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 16845537300) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546404981246148614) (lf 123154362794042) (lf 118758396592166) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 1080969471201902620) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510338081) (lf 1117002671636545600) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 1130500274902138922) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 9329164372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231151776) (lf 109962706190380) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 61030076604459) (lf 136352864649336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211601) (lf 7969660047360073564168) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 83571944439832) (lf 84672327663636) (lf 1122439)) (node (lf 8486322024707295297670) (lf 810731504266543128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 9150611980239078457396) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1117015861346893920) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 963869285364187188) (lf 8781415875692177211418) (lf 5436088337)) (node (lf 11879702695) (lf 1026915279751708700) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454570696) (lf 1026926274868150330) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 137998776188950) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 105562176651328) (lf 7453340383171314171946) (lf 18143619768329)) (node (lf 135802505322663) (lf 125351037141020) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 8412724209487914467392) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 1130522265537675312) (lf 3440941) (lf 3440941))) (node (node (lf 35736342700049) (lf 119855828156506) (lf 35736342700049) (lf 35736342700049)) (node (lf 1459221260487139332) (lf 9150566939844758159404) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906726117) (lf 1026943867054456916) (lf 15906726117) (lf 15906726117)) (node (lf 3514795) (lf 91268592222216) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 8781650052977196253192) (lf 548875)) (node (lf 2885984291) (lf 125352782102539) (lf 2885984291) (lf 2885984291)) (node (lf 118760746287240) (lf 981883680853540916) (lf 118760746287240) (lf 118760746287240)) (node (lf 110620845065368920025317422) (lf 136347898544212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352267) (lf 117653515763723) (lf 9932685332) (lf 352267)) (node (lf 8633859947400709554314) (lf 1008916277895102488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587159) (lf 8043645207327418089526) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1130496974085505032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 100064618512438) (lf 130852622024736) (lf 10403111059)) (node (lf 132503030849709) (lf 100061195714588) (lf 132503030849709) (lf 132503030849709)) (node (lf 794715) (lf 981902372551442490) (lf 794715) (lf 794715)) (node (lf 3260687) (lf 16442982432) (lf 3260687) (lf 3260687))) (node (node (lf 7969714099905612644488) (lf 119860190306394) (lf 15972810822) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 1035951066443415580) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 13422805076) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 138001460625470) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3408255) (lf 6493974566855176880140) (lf 1335443)) (node (lf 10773348923200854310916) (lf 136348771008632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463885) (lf 1117002670831239220) (lf 15906463885) (lf 15906463885)) (node (lf 7584211025) (lf 8855473100950141190230) (lf 7584211025) (lf 7584211025))) (node (node (lf 139271) (lf 136347495137287) (lf 7010456384819777716246) (lf 139271)) (node (lf 103915460059301) (lf 8412679151501408124952) (lf 103915460059301) (lf 103915460059301)) (node (lf 1108007568621101266) (lf 1008906378532257846) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056381) (lf 1130496974353940492) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190661) (lf 1116992772475125814) (lf 855774093852000292) (lf 99516071190661)) (node (lf 3959857203) (lf 125351036928028) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195735) (lf 1080992560946430010) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 1130534359360454692) (lf 3195163) (lf 3195163))) (node (node (lf 14631002250) (lf 126450682986507) (lf 130849266335814) (lf 14631002250)) (node (lf 175926223028272) (lf 1117024657037197340) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 1080989268317175908) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342661) (lf 1130525565817438282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 83571944095768) (lf 130851279847436) (lf 11074084997)) (node (lf 56628540203047) (lf 6641602569237720039448) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 8265123228703135580212) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1035947769519194202) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 1053936880133685292) (lf 6125039693076896153626) (lf 1695879)) (node (lf 1433647) (lf 9150620972045170425880) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 8855464076158700388406) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248952545) (lf 1103512760522489876) (lf 17248952545) (lf 17248952545))) (node (node (lf 118207768879251) (lf 126453166161978) (lf 8191210143922015158310) (lf 118207768879251)) (node (lf 1098981675319574692) (lf 117661166649372) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288929) (lf 1008911876090396736) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 1130514568553513002) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 1026938369496236043) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1053952275511066668) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 1035945568885194836) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342673) (lf 7453160220494521352200) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 98959536390151) (lf 6125039689778361270292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 819738703521300504) (lf 11879620745) (lf 11879620745)) (node (lf 14698602707) (lf 1035926878798266420) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 9150666049822886068324) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 981883684142137396) (lf 855768596293861402) (lf 11879456909)) (node (lf 12819226795) (lf 98959939239964) (lf 12819226795) (lf 12819226795)) (node (lf 9150593986187843141784) (lf 105561572507706) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3383707) (lf 1130525562327777302) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 963875882702389312) (lf 111062486171696) (lf 48930482233365)) (node (lf 1107989974220161174) (lf 136347495596060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504023779) (lf 8855464081656258527296) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 16845881406) (lf 3211569) (lf 3211569))) (node (node (lf 87045020344130017658339344) (lf 1026943867054456843) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369576645) (lf 8855473077860397006892) (lf 15369576645) (lf 15369576645)) (node (lf 1974509) (lf 1117015860944044116) (lf 1974509) (lf 1974509)) (node (lf 3178857) (lf 8781397851398063046664) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7010429357724455305228) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 98964502691892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 8634058128869695373398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1400971) (lf 119856096296988) (lf 122055723565076) (lf 1400971)) (node (lf 1417261) (lf 109961364357144) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 8855301946572114755638) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1130507969201946632) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 909815091028377632) (lf 14161240211)) (node (lf 12953460909) (lf 1026920777309929500) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 1008926169741606970) (lf 794653) (lf 794653)) (node (lf 3195157) (lf 1130514567882424352) (lf 3195157) (lf 3195157))) (node (node (lf 972865490711117960) (lf 131954818211952) (lf 122060286967896) (lf 972865490711117960)) (node (lf 69823350956063) (lf 123153758814236) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820014244) (lf 1117010368754810966) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277119) (lf 134703328313412) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 83571943637016) (lf 7969732107153134878732) (lf 872488965)) (node (lf 125906229436579) (lf 864774695634042904) (lf 125906229436579) (lf 125906229436579)) (node (lf 15839346828) (lf 1008905279020630068) (lf 15839346828) (lf 15839346828)) (node (lf 141303419363505) (lf 1080981566769725526) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385035) (lf 8455946251) (lf 7453205264187376533526) (lf 385035)) (node (lf 97318390243469) (lf 8265123213309972791320) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101206) (lf 1080963973643927606) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007277) (lf 137998105100300) (lf 2007277) (lf 2007277))) (node (node (lf 810731505810817156) (lf 13422911546) (lf 765703200816054310) (lf 810731505810817156)) (node (lf 12148170915) (lf 8456192028) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708973774) (lf 136347898544186) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440925) (lf 16845684774) (lf 3440925) (lf 3440925))) (node (node (lf 2214830107) (lf 131948912214027) (lf 2214830107) (lf 2214830107)) (node (lf 106115691421857) (lf 810742496564248620) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846502) (lf 1080990367828803686) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 138004682096720) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 981868290979348504) (lf 5682272796012252938260) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 810731499703140376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 9150566944242804670516) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1080983765792981082) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 819754091852234763) (lf 7010483408616565243930) (lf 1140957193)) (node (lf 7449485359) (lf 1080947481909264408) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509721) (lf 1053942376819408950) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 1130494776001740822) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 131950724382778) (lf 96768432144426) (lf 963853893275631750)) (node (lf 1098981675319459988) (lf 126457259802652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 141302345490593) (lf 1116998268757901376) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162411) (lf 16443113520) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 981879282807242796) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 117656200593492) (lf 131407411962027) (lf 131407411962027)) (node (lf 3490135) (lf 7010456377123196321800) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188963496839159814) (lf 100059182235659) (lf 7010483405318030360596) (lf 1188963496839159814)) (node (lf 11141415048) (lf 963853888912834584) (lf 11141415048) (lf 11141415048)) (node (lf 14698569875) (lf 109963377066038) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 9150639029324633423974) (lf 8121147495) (lf 8121147495))) (node (node (lf 792721505079361672) (lf 1080962874132037643) (lf 8781505947684724785178) (lf 792721505079361672)) (node (lf 16040583343) (lf 963869282075574300) (lf 16040583343) (lf 16040583343)) (node (lf 6376087579) (lf 126457259802682) (lf 6376087579) (lf 6376087579)) (node (lf 3260681) (lf 1130494776270176282) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421438472) (lf 1008911876090232843) (lf 8191210149419573297200) (lf 10330573015638421438472)) (node (lf 34638576050203) (lf 1026938369496236060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 9150639008433912496192) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 16443326538) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972785569808) (lf 1080987063388209163) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026930679425286276) (lf 9150666019036560490540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941677) (lf 1080989262411497556) (lf 1941677) (lf 1941677)) (node (lf 3359083) (lf 7453250292487068925960) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 6125012663782550487052) (lf 1335429)) (node (lf 15235113123) (lf 1080992562758418538) (lf 15235113123) (lf 15235113123)) (node (lf 15772278987) (lf 8265006135112823734324) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994799) (lf 8412724221582542372950) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887580933094851559428) (lf 125353654517788) (lf 7969849205141493235732) (lf 9887580933094851559428)) (node (lf 26941055082509) (lf 1026904284635758616) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 963880283634581558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477940) (lf 1130522262853320712) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004497941) (lf 1026920777309929483) (lf 7010510435711887654948) (lf 29139004497941)) (node (lf 132503030833297) (lf 1116992771199516700) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701915) (lf 119855223881786) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 1130494776941264932) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 13422911614) (lf 8781532989073698357310) (lf 50031738724379)) (node (lf 106115691372719) (lf 1117018059967332380) (lf 106115691372719) (lf 106115691372719)) (node (lf 7449927719) (lf 1080983770759037018) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 138002265882694) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 810731505138958360) (lf 7969759128750899150860) (lf 1409392645)) (node (lf 12148056197) (lf 981868287690506264) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 1080962874132299828) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731837104) (lf 8634085152666482901082) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723245044590002182) (lf 94561892663307) (lf 104463671476246) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 8855446045267516456984) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 8855401025763917086774) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 1130496974890811412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238247673875) (lf 117656804573242) (lf 107763280150566) (lf 30238247673875)) (node (lf 1482805) (lf 981890277923356700) (lf 1482805) (lf 1482805)) (node (lf 122610177982670) (lf 1008916280579457088) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244321) (lf 137999850012710) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 136347495596043) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557105825) (lf 864785690750566444) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098341) (lf 1117021363871088746) (lf 8121098341) (lf 8121098341)) (node (lf 3195211) (lf 1130534363252768862) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 1035911486239457304) (lf 675621312663830548) (lf 73735)) (node (lf 15503515811) (lf 8412526029114077249560) (lf 15503515811) (lf 15503515811)) (node (lf 12396716473473078771728) (lf 9150593965840568942644) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056419) (lf 1026943868799320160) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 109963243511860) (lf 7010510430214329516058) (lf 2214731785)) (node (lf 4228243495) (lf 109962705862684) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 109964048203834) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 16442900502) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 9329164346) (lf 111062083518506) (lf 1253401)) (node (lf 11437512784544503578646) (lf 13422805020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564909216) (lf 8412697187890150195264) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309867) (lf 138000521019440) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749209) (lf 1035947770391609434) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 94566456393772) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234301610) (lf 1053962166686400596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244383) (lf 7010483398720960593928) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10268844169) (lf 105557411463179) (lf 91269397528596) (lf 10268844169)) (node (lf 58827831877675) (lf 83571339903000) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973385285) (lf 1008906378532044854) (lf 5973385285) (lf 5973385285)) (node (lf 8523800663) (lf 9150666053121420951658) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422724115) (lf 98964502642699) (lf 8781559990880253329434) (lf 3422724115)) (node (lf 35737416605713) (lf 1035926877187244060) (lf 35737416605713) (lf 35737416605713)) (node (lf 50033349713947) (lf 117653516222522) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1130507970409906202) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 1053947875249963072) (lf 111063425695806) (lf 88520954929289)) (node (lf 1414164371814563866) (lf 1008926169741606940) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772442787) (lf 117661166649428) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 16443441240) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454609) (lf 123154631475296) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504854511622) (lf 900819993112264756) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826572574823) (lf 1080990361923141716) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539307) (lf 104462731952136) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 7453340364479616499720) (lf 548869)) (node (lf 1008911880453030032) (lf 1117018060974129252) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490487432) (lf 864790088797077556) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324271) (lf 128651317035092) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1138699) (lf 5637373963) (lf 7969786154746709934100) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 864774699795087384) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 900825490804703286) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1130488177992351752) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 104464342564896) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 100059450884124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1126021967331803290) (lf 131948912214074) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 1130534358689366042) (lf 3162383) (lf 3162383))) (node (node (lf 119307280490633) (lf 13422878804) (lf 13556596806) (lf 119307280490633)) (node (lf 12685058221) (lf 1117012562409111580) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 128656283091028) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 1130511271360757822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7969687071156861091852) (lf 1204363)) (node (lf 55528894341157) (lf 131950456062064) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 1008916279774150708) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317645164718) (lf 8855464093750886432854) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11610988677) (lf 131948911755271) (lf 8781623037976501747732) (lf 11610988677)) (node (lf 1351106279510409228) (lf 83571340115992) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881943) (lf 1117002670965456950) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 1130491476795719692) (lf 2056411) (lf 2056411))) (node (node (lf 83418980732527781374738436) (lf 1080963973643681803) (lf 104464611000356) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 117653516009500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 105785658228184424664121374) (lf 1053968763756265530) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408153) (lf 137999715713060) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897477251082) (lf 125351037141003) (lf 8781650082664010203198) (lf 85232590957989897477251082)) (node (lf 12819284142) (lf 126452293746716) (lf 12819284142) (lf 12819284142)) (node (lf 131407143526567) (lf 1117015866312949856) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178821) (lf 134706147213382) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 864774700667502616) (lf 111060070252556) (lf 4630814725)) (node (lf 125906229436549) (lf 1080947480969052184) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 8412679166894570913844) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8634112174264247173210) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 981879286095626284) (lf 130851950936086) (lf 1433739)) (node (lf 8707709976289488486540) (lf 9150611964845915668504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 9150566945342316298294) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018097) (lf 134700107087892) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546408279848181766) (lf 123154631229498) (lf 122056931524646) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 1116998268757737500) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690018385) (lf 109964048711744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 16845717546) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 981902375571374166) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 963880282963492908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1630363545429098570) (lf 981902372551442516) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244369) (lf 5682272789415183171592) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 83572212875288) (lf 7010456383720266088468) (lf 1237127)) (node (lf 11879637157) (lf 819738698957897752) (lf 11879637157) (lf 11879637157)) (node (lf 6107619411) (lf 1026919679543509044) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8855473108646722584676) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 963869282075574283) (lf 104463939911706) (lf 5436219409)) (node (lf 12819243183) (lf 1080958476085461020) (lf 12819243183) (lf 12819243183)) (node (lf 1008925627905540248) (lf 1035933474257109050) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 1130514567211335702) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 105558753935371) (lf 8781505956480817807402) (lf 48930482233367)) (node (lf 135802505322647) (lf 126450682986524) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 8486511185782886891584) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 1130525564072607792) (lf 3457325) (lf 3457325))) (node (node (lf 53328528744465) (lf 119856096591962) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490495683) (lf 981879285223211052) (lf 13490495683) (lf 13490495683)) (node (lf 1941739) (lf 1035951066443415636) (lf 1941739) (lf 1941739)) (node (lf 3391845) (lf 7010510420318724866056) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 6124985642184786214924) (lf 286739)) (node (lf 2886000675) (lf 125353654730852) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1026919677798334516) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 8265123247394833252438) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 614411) (lf 117657073008668) (lf 111060607123476) (lf 614411)) (node (lf 1053937981860438154) (lf 1035937875659374616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 52232775721031) (lf 8265006136212335362102) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 1130500272620437512) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 100061195714571) (lf 7969849211738563002400) (lf 12013723795)) (node (lf 12953460911) (lf 963870381587218460) (lf 12953460911) (lf 12953460911)) (node (lf 745557) (lf 1026938369496236090) (lf 745557) (lf 745557)) (node (lf 3293455) (lf 16845635616) (lf 3293455) (lf 3293455))) (node (node (lf 972865490711134356) (lf 123158724870151) (lf 13556645962) (lf 972865490711134356)) (node (lf 69823350956091) (lf 1053965465221333020) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 1008923977697722454) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 1130525565012131902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7010483400919983849484) (lf 1597587)) (node (lf 11611185315) (lf 774702701744455704) (lf 11611185315) (lf 11611185315)) (node (lf 15906414733) (lf 109963243405364) (lf 15906414733) (lf 15906414733)) (node (lf 7584210993) (lf 9150621006130030886998) (lf 7584210993) (lf 7584210993))) (node (node (lf 253969) (lf 136348502523932) (lf 6125039690877872898070) (lf 253969)) (node (lf 95119232770189) (lf 8486466127796380549144) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962176150) (lf 1026920777310175286) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105589) (lf 16442818572) (lf 2105589) (lf 2105589))) (node (node (lf 810731505810817156) (lf 100064887291958) (lf 7453340379872779288612) (lf 810731505810817156)) (node (lf 3557187619) (lf 126450682773532) (lf 3557187619) (lf 3557187619)) (node (lf 123710025195727) (lf 128651317035066) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 1130496976098770982) (lf 3244315) (lf 3244315))) (node (node (lf 119857170497674) (lf 128649974677515) (lf 1071978764487606342) (lf 119857170497674)) (node (lf 175926223028256) (lf 131949851967516) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857387704486) (lf 1117018065336205412) (lf 130857387704486) (lf 130857387704486)) (node (lf 3162439) (lf 1130534361910591562) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 83568521052171) (lf 7453340366678639755276) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 900814493674995736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 8412697181293080428596) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8855491117547673960538) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1080958477897957420) (lf 6272613645666841002010) (lf 1695919)) (node (lf 3288719403) (lf 8855491081263790243864) (lf 3288719403) (lf 3288719403)) (node (lf 12691900407449987481624) (lf 1026920779055136822) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17248952513) (lf 1130534358286712852) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782161559) (lf 128649974464523) (lf 8781505954281794551846) (lf 118209782161559)) (node (lf 1098981675319574676) (lf 119860189937692) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510223393) (lf 1026926274868314176) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 138000118448170) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1117002670294368300) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164155175485482) (lf 1053959967663112276) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375445) (lf 8191029983444245594120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 98965106622492) (lf 6272613642368306118676) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 864774695634288664) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134467) (lf 9150666023434607001652) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 1080989263351119972) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 1008905281637974068) (lf 7453340374375221149722) (lf 10805715081)) (node (lf 16040452267) (lf 864790088797028380) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454455960) (lf 13422460986) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178761) (lf 1130534358420930582) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 981890281211904064) (lf 11811815472) (lf 48929945329673)) (node (lf 1107986125593821334) (lf 8456405020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772459235) (lf 1026926276613275712) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 16443277380) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 1035951068658057312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490495621) (lf 9150620983040286703660) (lf 13490495621) (lf 13490495621)) (node (lf 16175177901) (lf 123153758814292) (lf 16175177901) (lf 16175177901)) (node (lf 3228009) (lf 93467615510536) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 666609715362562060) (lf 1106053)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 900825490670485556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 8855419057754612645974) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 123151744991243) (lf 130851816718356) (lf 1663115)) (node (lf 26941055131685) (lf 963853888913047576) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470487) (lf 9150449851752004452406) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147481) (lf 137997836664840) (lf 8121147481) (lf 8121147481))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 8191264183819008819232) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 1035927976698888220) (lf 11879686289) (lf 11879686289)) (node (lf 696349) (lf 1035947767908483130) (lf 696349) (lf 696349)) (node (lf 3227925) (lf 137999447359520) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 136352864723064) (lf 130856380121176) (lf 1269787)) (node (lf 69823216705591) (lf 1035953265466703900) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 117661166977110) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 138001863196740) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 83564762955787) (lf 91268860657676) (lf 1409359877)) (node (lf 12148121765) (lf 109961363554328) (lf 12148121765) (lf 12148121765)) (node (lf 129755929673868) (lf 1026919677798547508) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753663541484) (lf 1117010363788755030) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 647179) (lf 9329164316) (lf 8191075027137100775446) (lf 647179)) (node (lf 130304007577765) (lf 981868290106933272) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951382) (lf 1116992771199762486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 137998105182220) (lf 2007229) (lf 2007229))) (node (node (lf 98966046916740) (lf 9060384826) (lf 8781415882289246978086) (lf 98966046916740)) (node (lf 12148170899) (lf 109964048203804) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373654) (lf 109964048367680) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522845) (lf 1130507971215212582) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 131950724382804) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 8412526040109193527340) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145509) (lf 1117019164847833190) (lf 7584145509) (lf 7584145509)) (node (lf 3293511) (lf 1103503968992739416) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 6051207677487115059220) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 900818891721572376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130856783569098) (lf 981883683269722164) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023651) (lf 1117012562812010586) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 98959939239947) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 3154468903) (lf 1116976278928293912) (lf 3154468903) (lf 3154468903)) (node (lf 136903762043081) (lf 9150666024534118629430) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 1130496975025029142) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 136348502523962) (lf 7969786166841337839658) (lf 7896026202252887867526)) (node (lf 1499191) (lf 128656283090972) (lf 1499191) (lf 1499191)) (node (lf 141302345441441) (lf 105561572671552) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 16845766704) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 117656804900950) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1008900880974118956) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 1008926169741606996) (lf 131407411765419) (lf 131407411765419)) (node (lf 3227993) (lf 8191047997842755108872) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9731907717) (lf 100064886702108) (lf 720657308937617428) (lf 9731907717)) (node (lf 11812520072) (lf 981868287690752024) (lf 11812520072) (lf 11812520072)) (node (lf 981902380672499858) (lf 100061195747382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 9150666050922397696102) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1080962875944468532) (lf 909811792090808346) (lf 1204243)) (node (lf 1450033) (lf 981883680853491740) (lf 1450033) (lf 1450033)) (node (lf 6107586635) (lf 131954818023482) (lf 6107586635) (lf 6107586635)) (node (lf 3293449) (lf 1130496975293464602) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 1008911878976176192) (lf 8781505959779352690736) (lf 88520954929301)) (node (lf 32439015923739) (lf 1035945568885194780) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 9150666030031676768320) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 16845979722) (lf 3391797) (lf 3391797))) (node (node (lf 106113677861009) (lf 1080987065200279648) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687883331) (lf 1080958477025542188) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1117018059967332436) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 8191120055436793167880) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 6272586616372495335436) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1117021359777448042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 8486367063997741006900) (lf 14698504387) (lf 14698504387)) (node (lf 1080995317913796814) (lf 8486511197877514797142) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9887652990688889487364) (lf 126450682527755) (lf 8781505944386189901844) (lf 9887652990688889487364)) (node (lf 11068262641749675245580) (lf 1035911484024717336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511405016791359471638) (lf 981894682144096310) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315284696) (lf 1130525561388253192) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 1026920779927552054) (lf 93469494558756) (lf 46731190542357)) (node (lf 12953460881) (lf 100064014286876) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701911) (lf 1026943867054456890) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 1130500274499485732) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 117656804573268) (lf 909831583300108350) (lf 50031738740763)) (node (lf 105565935550638) (lf 125352782102556) (lf 105565935550638) (lf 105565935550638)) (node (lf 7986798663) (lf 119860190232666) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 16442327110) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 8781415867995595816972) (lf 2483134469)) (node (lf 15369412773) (lf 1008889885857382424) (lf 15369412773) (lf 15369412773)) (node (lf 5436465223) (lf 1116991671688134708) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541424) (lf 8855446081551400173658) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1187979) (lf 94567328596012) (lf 10066903062) (lf 1187979)) (node (lf 130303739076749) (lf 9150593950447406153752) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 9150548930943806783542) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563640414) (lf 1103478675661520916) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 117657073008698) (lf 11140644902) (lf 47832447000599)) (node (lf 169328347856932) (lf 1008911876090232860) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 1026930679088971840) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 1130522264866586662) (lf 3277089) (lf 3277089))) (node (node (lf 2214830101) (lf 136348770959444) (lf 2214830101) (lf 2214830101)) (node (lf 141300197630113) (lf 981879282807029804) (lf 141300197630113) (lf 141300197630113)) (node (lf 197919610028132) (lf 128656283254890) (lf 197919610028132) (lf 197919610028132)) (node (lf 3244363) (lf 7010393326728413020168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 1080947482513244184) (lf 7969669061156398088212) (lf 188423)) (node (lf 12282355879) (lf 8486313005409049673752) (lf 12282355879) (lf 12282355879)) (node (lf 12396716473473078771728) (lf 1008905281033994292) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056403) (lf 8855473106447699329120) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 98965106884660) (lf 93468823470106) (lf 3288473609)) (node (lf 7449468967) (lf 94563637493788) (lf 7449468967) (lf 7449468967)) (node (lf 123709622395033) (lf 105558753935418) (lf 123709622395033) (lf 123709622395033)) (node (lf 3252619) (lf 16845553686) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 109964048203783) (lf 118758665027626) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 117653516222492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668512) (lf 8486484164185122619456) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326251) (lf 1130514568956166192) (lf 3326251) (lf 3326251))) (node (node (lf 35736342732825) (lf 1053962168901124186) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 1080983764853276756) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3277151) (lf 720650711867850760) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110511187435657) (lf 105562444922908) (lf 7010510426915794632724) (lf 110511187435657)) (node (lf 32438747488291) (lf 900825488791437336) (lf 32438747488291) (lf 32438747488291)) (node (lf 5973385237) (lf 1026920777309962294) (lf 5973385237) (lf 5973385237)) (node (lf 8523800631) (lf 1117021358905032810) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 98965375664180) (lf 8781623041275036631066) (lf 5570207763)) (node (lf 62126769446957) (lf 1053941275965161500) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066955) (lf 119852807913530) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 137999044624410) (lf 3244301) (lf 3244301))) (node (node (lf 119307817394327) (lf 1080969471201902603) (lf 12751339582) (lf 119307817394327)) (node (lf 1414162721943142426) (lf 1026940568519524380) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8634112179769926238370) (lf 119860189937748) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 16443490398) (lf 3359031) (lf 3359031))) (node (node (lf 105563922038928) (lf 1035953267681312868) (lf 105563922038928) (lf 105563922038928)) (node (lf 98531217821735768159698950) (lf 819754093865517108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 1117019159478976596) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162479) (lf 9127378952) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p35658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc7c292b51ead4ade38580bca56b1aac354863d25614ace04886a505da0a3c157826ea5634a5416a86a7252e3bdc7a58f4f1d1a11343188e491a52067c954c0bd0e0e1c2c36b86df0dde1ecc94dd29b00e102b632681af1f0a3d5c0568eb125514abe05e83fb0e164ab640a87b2a5570bb47a35293835e0e8c1d383a906ae0c1c3b586d70e0e1d2405e825525254aa604886a504e23d1c17692a7855e0a3a952c7510fc21eda758c08d2542195432e85b505aa1aac354863d1d624a947d887490e9a1b5c36f876b0e164a9c3188fa11e063ecc22681d301794a9e3528e731a5209f418152a5811a0b543528f3d1dea3d04221863103a639cc69480bd04fa1c3c951c77106054a8603080631e713ac604682d50d4e1a9475884430c6239cc7248d2904fa0c0c3b586d70e0e1d2405e8fb12527067c77a4eb18d4e3cf47d08fb1089a4a82056c0e9012219347c28f5705aa1a9c05680b301ce3ac49498f3d1f423ec4950c7510dc61edc1fd83fd07a2121c7d584510a794a4e0338f4f1e7a3e8417683a701a20d5c22882551f561d441e88f998dc61edc1fd4eb181ce02b4024809105aa1a949498eb11f323d3c79e82ed253f094494cc20905253ac604886a51d623d42949cf81015a0b547cc8f351f63083c1284f9981ce038c05980ad0ea21b8c3db8f7307f60ff41e6848f1e2e3e648eb8fb09d630bb41478bf1855e09c25f6c0610d4a093c92d82091e8a0bb414941af812606ba326cf8505e2193493d9293074e098c7ab8eb105321aac354863d0c5e1a945f68bf10c062fda949c64d24f6499c7a3529181ee04049228ef6860b0c1405e528b81360c0437e876d904a1db2924c8150e3d3be624c8ede9dd31c7c3ffc8150e15193617892492522024494580691f0a0e8c1d380d107520d8c935864d052a1ffa182c70f060a1dc637187708fff10ec35586a90d4e1a9494c80af01724a4c77c83010ed61b5c3ff929f08a218f495081cf1dd23b9c31885c51a5a067c72752a19e063c0477f86310b8a166c306529fa53a3c140eb8ed0a53b073c0e98eeca5334a647ab529b800e0fea94cd29708764a641349294a5330b5492c805f00c63b9294bc08b011a3bda94ac0e701be3a6a326c21100a61ab435586610cbe19743269251069e045c12491eb07d61632948c2f101224a2c0348f8507460e9c1d483632492034493592911e8e3b7c7ab8efb05b6073c045843b00be49640738f7a9df33be40e78edaa5273bdc0e78ed6a5233d5c9488f22a4a302449285291852e3d1a38ec8230e391b6e02f86daa4ab02f492a86eea51f12640a4528d90061cc2924c6ad0d5203ac924528b8d4a086414951f9a3f20c02944c2e7062a0e8a943c1cf02814a161d1928385e20dba940c30123f2093a93fc8230e9149f6412872ca4f71ab435586a5058e0b2c04a82ed24f3084c149527790461eba93ac72d24e72094384527185ce0edc1d1526f8e7207ba936d2550e7149ae35381ad812606b2929d2530366024475c524f8cc21954033806906de493a36dc101017a1c1c384870b0dae1b6c36f87390e5a1c7c0f781a50a36050a3a7c10502a51c8639088030e9d49a639d8715904a1c52933c6a524bf025492f51e9812e47a2932c6e30ea1498e41687f7904e1fda930c751017a1b8c38741af8d4e06ba92fc2ed051d497604981aea4b7083c12741af821a06ba92cc30124af02f43b5925590461c1a929c1b103663b3c75c925180a202a2927c0cb074d493606183a6a49714642af524987920e8a923c23f23fd49163539243812606ba920c2f5074548fe35586a90f0b0c8432046eb8dd61e1290cd2190f0d48f691186ed8dda20a291dc14f06dd48e633986c2a427484c3c35237865a48d634c8341246720643bbc8270eed48c633792308fa71f4c376c6ed102e1a62918c333069d48be345869f8cd61b2c34f522d8cd61b1c34e522b8cd61b1c34d52298ce61a62913c21700654896376879aa44719fc361522183d20eba90fc6ed0f360eba90ec3af06ba1dfe3cd877990561dfa0c6c13b03191b9e3bc83af0dce1e7a90dc829243320ac3ba521786560d0290ac0830815203e09f835c8e53203c32446e98dd21ca2909c82b102d4846335869aa41f1b9c3c1835ca41b20ac3e94325903a1de2189c32506260342905c02d005e15fa904c21d05de0a32903c2ed051548162f384230861480e33f839306b50ab610982ad051548061a48109025d47fe3378383069947f6082812e8d471b2435151fb860647e63a491f790461daa8fac3850d7547ce0628200a3e301940778183010947be3da91ed90061c828f5c0c9019a00ca10bc215042e19a28f4c4510851479e077817d03fd479631b864105d2478e22a80d0a3c3042c23b51df8cae198c25851dd8d961a8a8edc6870d41117621e845ca3b303bc0be8200a3af03bc0328189080202128eac18509dd1f6641187d8a3a7041409851d189ba1a8a8e7c66b0d4547361de91cb81e60c9a8e4c3f9238f11648e2c7af2387208c3e151c185d2189a25ac4b50cb212ba74fce9909f63a7a8dfc66f047e1652123c1ff04021b4435d423588de11c43338651069a091c11a8032a37b086414547e7904e1f9a8ddc6c12373205c8dbc82b105146d633b84c50d3146ce33c8698a3430cc41c68378a29b469c8d085a5229946c610c82eb04c9) (ReplayFast.packedGroup 6 0x1dac9b786209e5701743528aa105263d0410982dd26c63caa927d24f06254dc6243815d02a94dbe3158306a5bb022c35283751ea2025455082ef26da0a4c7a08fad0412084c16e8f2b00723ecc02e80e1087a02f438488250db24b747d2536d812a1a94177829300621a9c2298428a6d701743528f4d1f56025455082ef01c20a4c79d821305ba3ca49b1c0bd00724d8a9b4cfbd09323bba929c37503513e4e98d8f4685073c6c7c9925306ea0a540d4800f05054d9e38880bca6af3bb427d8ee6a6634cc416c8f88a6634c6c7a552f9a6623d2416d8f929f0f10a49ab83d51f0d14ae94b86a70a5634740d4810125f114ae99383751dae3d4435e84990a554d9605e93638e0e208c3778070a6c33c2c0d88ebca6bf01740b28142a6b301749ac535d89323b9a9adc5c5082d4cc616c9330a6b302f49abc70710461bbc02e9355807601c29a9c6a70d4a1f1c3e688150f321ecc38883fb017a0f2c1e882d908523d329a8c54b26414d3e41187c308b54d3636f87c688230b641ba8011002606a42088286a553017495446d789321b5a981c16526054a6e94d8fa9088a3eba9a5c70701792ef61ba8bbca6930dd468a534786320a3a9a2d34505be0b8479b53459e860b747c95261a4c20942996c65d0caa1a942da8d26901b209c406864899c71a9c996838d07263472646c6a7191a358c1cb8ce2a673017499c534386ea0e6a9a0c6df0edd4cfe06e933d80ba01d299dc4870a7e14da99cc03900d94cde2cb8628a66b3d4c98b8f2ca6670b641678f58a6630b847a9532f8a96117a3ffc7ff04a94cb63538cc9071e31ea3cac8030f2949b605e926d03e549e617383a69e3f1a9478f8f45012a49e2995c2e90c514c9e9938f06a62f084c98b532980ce129c0aa532786ea3d4a399c1d101161cca3d5c8150f554c963cc87b88f2f024435282ab051d1cce1cd81a30f2e1f8439952aba55602f2991c709017949d61ba80bd24ea068a8e1d1c308b14c8605e845f2387470c383531f85d218da98ecf4506ea3d6298dc09515414c6697d83b0a62f1a9404a82a905214c5632e86550b614c4e36f86fea62304040a0530f85ce0e8a986c08d05054c2e1c783aca6130b8c1494aa18d4a2a82983c1d703aa48e41bd9305905a1e264138788a607017406e81c903da0504924873ca603200c3ad52ff8f9a1d763cc87048e071d743f08702a57f024407682b5257d4bf60fd8560a5f7206c3cf4aa184320bac1494a45948a04740908b68948b2a840918a44a5f33bb435e8eeea43f12dc0bf84ac8f0f487c3c3481b903a206a387c70f01791f4641387d0a5ef057c1a051f7865a0d023aac75523ee0c0297ac0610d4a496c12792991ded4ba697483a2a44b0eb49128786a5e7099c1b55233a4660cfa978c62b0c414bbe33e851f0d854bb6196833ea5d73a7c1e452e985ea0b9c05652e786620e5c1bd4e9f81d64942414c82b105248e25f2ce9f1d0d2f865f2852117c14b7e35486ab0d4a115491fc6410c491f0608086d681670bdc05682f5074e499c91f82f7015a0bd4330865506ae0dbc1d183a9035e4a5c97092a125be02cc0738f4f25ca114c22a8f3d1e063ecc7d58fa124b60f4427d87510fc21f0420952e58cba195435292e38b6218a2970c2cf05a23cba96fd2a106021dbc40a874d25be496c79a52dfa5423cbc7a585a104a94a4622a8538a47f0bdc05682f50d4a49041d38263247e1882947c05f1ea23d2c94881d7251d4b761e88014a5b703a494a43058d4a1884314862b08760c12969c32d25b53b4e9698ed1038e3b4a967cf0b038e072477b81af1dad49ce14280bd24e61d5a964c8230ea94b0e3ff925aa48b20543a64f998e7a1b7e40a86f28daf017c05e8ee9029102b63268f851eae02b436f8f39089a3b5402f92c905aa198432a836f07424b2c1d482ed259e3cbc04680bd0e0e3cf436b86310ed60c1a36fc0ad1f0a3d5c16a864d0d4e1a9403092cb018e033c17692c3085200bc1e592450dbe3b9476b844d0b4a3ec47cc87508dbf4a5c03082d51e8e3dcc77d820f089a16940e782510e9a1b7c3858f7b01ce02f2961d2c31eed4b6e19f921906f54b664158786a5af0f5421c52d581120a7404f52d38392073c779476d8eae1db418152d1a4d63bea961d26b1df63e1432680ad25960bb47a385c525a211240478f5705aa1aac354863d1ef6039c31892c2a3e3012c8f852d18c9a3cd2967c1cf24d63bd2965c6610caa0dbc1d352c79e7616947ce40ad815a4b1c96552cd904a1bf292bd25706054b2e3268f850b363ce2964c0e71e794b1e7c2859d01594b0e10780610d4e1a947278d2d2586067c36b80bd0ed61c2c18386df07521d341d092c586ae496a961c7070eaa02f40cf8286a58317f42fc8e50a57f014c05452bd811a01841078fb1050a1d2c95dc8250ead1ffe3ff874ca57301847d852b58bf63932959c0bd013a4aae38388230df54a56048804901514a4e2fd8ba69d631a9469585fb1a4d02b632692a10caa19742da81af1f0a3d5c16a86ab0d521a9c056927b24ce4a5c7588ead1e960364226863d1e9e18c47248d2925564a4a758c1af015a19347c28f571d62039c06c8eb6815b19340d78f571f0a02b495992951d614a6e224844d1f391b963dc80bd0dca1c42371c7490ea21b5c37186ef0f6e4a6a959c64d25664a8432a865d0b6a)) (q (ReplayFast.packedGroup 6 0x324045805d0cba19542da8eb71e2e3e5c0cd87971e923cbc93882df254e4b3c372419b80da3acc0cd9271038e3a9a7cbc6ab013210d278bc6a51e9a4b1c7c5828f1d620e8c18d8d289d6f4e6421d808b033e067475b86fd03361e5c7a3419ba73211547c2845108763ab40cd8eaa9d6f4e6422a8f8508a210ec7a68f3b03370b7c0cd46fd806a0f4404e86ff0dfa205441287b30f8a2a82036c06d01c23e849cc806d01ba03540708eb70122037c7b1938b06ea034c03586a70cba19547cb8539274a4e6c9ca8fb50b6a3c5c79e842b0aa616942028cf4a74b01a417280d09f2f4e642288f96a72b4e6c793cfab1f6a1714793538b9d6e1e5c7a74f9780da038427c8faa9e4f197432a86a527163cf2036cf2700da3e5a94dc6a90d561a94221933b1f513e5e04b86a70d4a4e64228842907aa3e5c1e5803b00ba01c437888250f52143c1f0406d80da10fc7bd406d8d4e4e6479384510a7214fc29e8487012e1a9421483cb00da0b640e8808b00ba02f4383870b104620543e187b3253611647d05383812e1a9c352842907aa009435582e527060342793cf27274a3e7479393a5274d4e4603a929f9f3207ca793d29f1e4d4b7e35385390a7e0bcc96f931785ca1a947d086250c56117a94fc06d05b24c5c94f538f8c62116a98bc08b03a2017405e870b102a1ecc38388230dde4e44971c05d000e01c294fd3990d521aac352929f262e4b8c7d7845526770bcc91f531780da0b6404581d100ba02f438588150e9a4b8c79d8fb18b423ec2971c06d05b2022c0e8805d017a1c2c40a87b30e1220943ab872d0e0e208c3e193990d4e10445508f2d262d4a7e03682d90116074402e80bd0e0e208c3e193990d4e1a9497182e5253e3ebc22a86250a7218ac7d593398a7e117a94fc06d05b2022c0e8805d017a1c2c40a87b30e1220943ab872d0e0e208c3e1939908222a8494f52e3a732197432a86a526723ebc22a92e2a67301b416c808b03a2017405e870b102a1ecc38488250eae1cb438388230f864e642088aa1253e0ba47da529f80ba1a9c3528f2d0a7a121c1ff85970c523ed2796c4551f692a8602e86a707f24cec22c406d83a24e64045806d15423cb49b6929f1f52110c7d0529f889a10fc7da4f2d9e9610fc7a74ea987562cda550c6a708a214f424380970d4a10a41ea83cb004a00c41c5805d1e5a2a849b68293268a0b8c05e87070e16208c40a86ef0f664d5494d8ea91e714a6e02e83f89e5b1a9c22885390a7e025c352842907963d2c99c87af10461f0c22c8f4e80db4e6494f929b1e5a0b840e8808b00ba02f438588150f6601b498d8f4d1eba3d2a99cc05d0d4e4c5a7aed31b1e9e166c9bb406d9e5a4e649d0806d1e4f13e47ce4ea9812a1c2c40a874d0e0e208c3b586ef05c201743528f5d1d520a54148802d0412084c1278f2706ae0d6499c8ee502ba054a754c2e1060618c47d0406d812a0b8404581d100ba02f438588150e9a1ecc38388230dde1a943a18f3b258e094412a8209002600141ab835905260ffc0368ee70196121c9c747438116017405e870b102a1ecc35383d11d521d0c06793178a7a121c1fc4743812a1c2441286d90e0e208c3a186ef01160174352828f05260a5400e802d0412084c78e8039002a01b411580fb02ba0cf409a8eba9d530f4404a805d017a1c2c40a87b30d4e1a942d283ff090e14f40678293041249820cdc0950116017405e86a505c64c5c3cb828f05260a54104819b0e0e208c37d808b26fe3ad20cdc08b00ba02f438488250db21c1c41186fb1d5200e47948f3b1d560f440cd4f2980ba4e52754c709104a1b6438388230df6022c02e8f291d520f4401a819b8336026a9d0c2e10116074402e80bd0e1620543d98f4d1e5e3d2c953c5a526ee3d3a796d399253e3ebc94d8f53012a2a841c5934503a2022c02e80bd0e0e1c2c41188150dde1ecc7d48eb987a2025402e86a70d4a0fe40388487006a00e429e8eb91e5a033c95353358e1620543a6870710461bbc7a9809515423d0c1c5934500ba1a9499a82e304164ce4149824f02ba008c016835706b2054c777529f83a2022c35386a508aa14e429f929f26360bcc3128f4b275218ac9d087af10461f0c22f8f4ea53f4e749d1929f27534e947ce93a7887a3e829d2c445087e3eaa9d1c2d305ba3cc294fc45503a2022c02e86a5017a1c2c40a87b30e9a4e847a5929f05de4cda94fc05d0d4a3ce47a5809505de4a7a9d0c6a708aa14f4243805d26d64e7e1e883f8a73b11549cdc65d0caa1a94971c2e925c54e6627a8f80a72f083c9cac5a524c14df69ca808b03a20dd49be539581c23eca9c9c6a90d561a94318863d1a66180c696537d9f7a3e9422682db00ba02f438388230e1620543d98709104a1d5c3e18fb326fa4e462cd9372a6fb0b6c009828726fa17ec22d538f82ba05629c6cf411f7a197432a86a51f4a4e2e2da93898b4a349a3cbc2e30f2d066e0cd8014a70f49c478b538586ae0e9a9c1c0ed08714e060ce8ba0a6ab01749aa8f9aa6fb1aa4355863726f94dfe01a809ea5531694954537d8d4a34bc32e86551a6617e42d58d2aa6f7017492d537989ea13e47d65377887a01741e883faa6eb1a943148597087a0384045805d05b202f4384870b104a205439687570f6610447d2937380ba0fea3a4d25b0e921b8c9b7c8230b2e) (q (ReplayFast.packedGroup 6 0x169405e8e4d1c8e1c1c38585fb104620543e187b308be147c76a43f78eba4e6c9a2843f00da022c0cb805d0d4e198432a86a503a202f4384870b0e1a209440a88030e5a1ecc3ef8ed5090e3ba407983f7012e10a4012802f01a20b8c91f852a87ef1c2c40a87b30e1220943de86550cba16d421f806d01160fdc9b992a708264b1a953c43f00da195432e85b507ee1c2441287bd0116104c7d743f78d4e0f441fb8fad1f5e1af47264ee980ba10fc9cd870b102a1ecc76a8709104a1ef4396870710461f0c37781d10caa19742da806d0d4e1a947958ee9012e10a41e5845b25824dca774c6a90abe10fc036808b1dd24dcc96385a5082e3d0478485f9265d3cae354855f00da1a9c7de8f1b266a152c9a44ee980da022c02e86a7000e00441e883f700de069478a81e11c753b561fc83fd07960f4499c92c71f5d1d7621f806d01160174353865d0caa1a943ae8f8f1e6e074c76a8f85268a16d42d280bd1c9a391c383870b0bf6208c40a87c30f66117c28f83fc9dab10fc036808b08a63e2c1e88ebb0b424dda75dc7b11d5720943de84128ebb10fc045805d03a21d749a280bd0e0e1c243858823104a2054377872d0f663ba42438ed51e563aac0ae817700de001c01b93731d9e169475d4f3f8a7e1162795c0cd00da4a9a76ac08b03a2017405e870d10061f7c38488250e5a033c064806d032e1a9429593691e560a4c24c82091e523b52774c70b102a1ecc38488250e5a1c1c41187c30dde0744062843f00da022c02e83f907fa001c008806f035206940ae837508b24cd429f81e10b4a0804784475d83a2033c06680c9087e022c02e86a51dd21d7424392dd017a0b6416e8f411e5e126424782931daa3cfc016817f02a94b763ae84871dd2114c0e880cf087e01b402e806b0d4e1a9438387090e16208c41288150dde1f0c39687b303364dcc2cb86210c56117c9818eab02ba05fc037840b000633c46cf851f25b93aae06687b98cc219541b581588ebb114c0e880cf019210fc045805d0d4a4cec05e82d905ba4dac79783d10f2e0a3c1fc8eab052a1ee43ae937ea6770174384870b104a205439687b303360fe2774c45303a210fc045805d0d563ba405e82d905ba3cbc3cb84349dd3114c066843f00da017433086550e121c2c41288150e5a1ecc0cd83f926e6121c77493038b423d0424c8ed4a5cb0334953c6610caa3ba6774923f86d6056a774c1d1019e032404586a5005a03dc0828293035206941ba936083370744036808b00220f440d4837526d501b6036819b01ba037c0708f8d270e3d8a0cdc19b1ee53ac635385390a7a198432a86a905ce49c41d38561094e0dba3e0c0bd1dd2050a388c2f5247d066e0cd806d0f821c4475891c30c9a3e328e1c6a90d561a9499d4eb18e221f040368eb1015a3e32758c711033601b497282f51f191c463e086a72732066c29c853f0a7a121c036808b00ba10fc758931b1f2e3e143268f491eb20b6c318845f0f8e1f3440a87990f661c441fe80bd033e4e4a7cbc2f326053ac621f87c10d4e4e640cd85390a7e14f4243806d011601743a88f851d6e3ac40cf91c301793ac632a865d0b6a3e5c7584751887e017498182cd05ea0bbc7a48f37041e1d441fc83cb07a24ce47c547518d4a1ebc3db88230fc21f0c3a8845f04a218ac2cb861e8f831f047bd4ed3832e071c7698f1123930d8c1d347c1a54e0b943539399033614e49c1931b0a7e14f4243806d0116017421f93031f0a47247c58f4d24e20e9c16d8f1506ae0d8c0e387c11dcd472602e819b27321a9c29e84870a7214fc21f91c8a60710fc35286250c5218ac8e2c59723894a9e0cd806d2732022c02e939b1f0a1134953930307fe1ecc40a870b017a071c9c593871e214e2e9388f8c87ff1134353853d090e01741ff83cb07a24ce496383fca6731a9c3529309812e10a2981c2df1e790ffe22686a70a7a121c02e83ff0b4a3cf2953c06d03364e6c7c2844d0d4e4e6429c853f0116017498191c3254e16949848f3705b649c405e81c71e114a9e02e819b27321a9c29e84870a7214fc9cd8f852386113432a865d0b6a022c9538eb0a6131a9c35292c70b4a025c2148f2f00624c22758c44d1d6247161fe91c508bd470e22691c2a607066c9cd8f85089a1a9c9cc85390a7e14f4243805d23930f448e452cf8f861162953c19f017a0b7c79a419b9ee63dec036939908aa11440cd92a70c9a13e47c552b19e2e34bc2fe8d2c83431c2c40a87b30e0e208c3e1805d0d4e0f449bb83f90b4a121c79885370c624ce20cdd39908a23ddc0d0939908aa3e140cd86a90d561a942e28d2f2562349c2fe86371a594ac632e86550b550686953939908a2033c036819d034213e47c583a7074649c41ab836307523c549818ee6a54f4e640cd8451254e3ddc9cc84550caa19742da8f850d4a171469385a51e694a9e036939908aa3e140cd82db08a210ec067808b00ba067c05e870b102a1ecc3a68f35041e16949bb8257270a3e2a0cdd39908aa01b40cd92a7263619347a452a7a732115435486ab033618f47c284510876033c06481970cba195435285b51d4e0a3c14a8743033e3c5c7cbc5a527263cc278bceb11a511d0e75b808b00ba1d0c7af863124ad3ade16a82df1e613a9e02e806b1e8a3cbc2d292b083373e4c036939908aa3e14228843b019e) (ReplayFast.packedGroup 6 0x4c6c03686a71e561af468e852706ea152c78543998a860fdc172931b00d201b4045805d0d561a94312862b07320ffc78880f301a233c6048852b812e10d21ffc51907fe4d421ccc3f705ca150c35286290b2e1894315931b00d201b4045805d0d4e14ac07980d1012e250c4f3819b073202f2295c51900da022c02e806b0d4e1aa4352855f1c1e14ac78580bd06ea066c214c94319e210a41f384069c1f1a9c2a5932f13b24d4a2a1c5431ee51ffe045805d1e8e0b6c05e870b102a1c7c76f931102ca3c3a2a1c54307ee0b941d3836306ae0e8c1d4838b24e23b4c98d806d011601743538e0f1f0a1ffc7c0845113b60b6c05e87070e121c2c4118825102a1ce43de87b30e3e052424385370a7e357c78a8ee702ca07ca6afc3d126b505261fc801107a2052477347ff80da022c02e86550cbe14643ff84b705b602f438588150f663be435386a51abd383e22a8f810cbe150c1fb82e5074e0d8c32a8455096e49c4354855f07163b4c98d806d0116017435386a50ffe383c05e8eb50502394471e851f1c293ad63538d1d1a2a147c6864e0f88a6150c1fb82e5074e0d8c1c592711da6017438588150e3e383c78a8ee702ca040424c81429c1f1c2441287bd00da022c76747ff8cbe195425b86a90abe1a9c7858ed70a96126470745438a863e241fb931b0ffe150c03686a70d521aac3528fa91e960dd468c8d1d0bf618dc68d45438a8607447b6454387ee4c6c3ff92f900da022c02e80bd0a861c2441287bd1d6a3e3c2288f8b1d9f0f442094eb587ee4c6c3ff92f90116017405e8709104a1cb438388230dde150c0368eb506ea3aee0d4800300e13ad698d8f5108a23ac638588150f664c6c99a8f5d1e99150e3ff85431ed9357e70a83fd0c06386a2a1c08b00ba02f438488250e5a1c1c41186ef00da1a9c2a183751a3a4d640d486bd1f3603dc00180fb00de3b3c0ae8be380b204c22a1c70d10061f7c03693350d7a150c29347ff87ee4c6c036808b00ba115422989dd0ffe3e247a58f9d05b202f438488250e5a1d5c3de841093bb07440e98f8e8fff022c02e87ff017a276c16c8f6c93b73e4c1fb43ff8d52076c2a5855f07fd1ffe229845507ee0b9498d86a50e0e066c41185970f861884315845f1f02114c7a38f6d00da1a9c99d83750a3e3472295cf1105b23c2a1ffc6a70d4a34547218e3d05020e647a4419b8e1620543d98709104a1cb49bb937303363e2a1fbc3f707fe10ec295843b087e3ac496043ff9ef60ffc1fb82e7074649c403686a70d521a94758855f0ffe3c247a0854b1c8638f44ec924f0c4a38fc2fd8f848fff49c44ed82e707461a943ff8f85064218921ffc3ff1ee51ffe4ee82e7074e0d5c93886a90abe1ffc7c049dda4e23c3a3ffc08b00ba0b7c03686a70d4a152c7218e3d0c061ffa1ffc3f724e20ffc0e38f0e87ff0ffc7c28f3507ee0b9c1d383570116017416f85a50ffd0ffe1ff8f7a8fff1ffc05e43ff87fe3dca4edc1d3038e3c621ffc3ff1e691d7616b925a87ff114c2d08f7707a24ddc036808b1d750fde1fb83ff1f190c367c28f370d4e197432a86a50b4a16d44ed89dd1c8e345c72680d10bf60b8c7248f49061a09f45f143ff87ee0ffc21d852ba7363e842268fb487ff14ac1fb875d03a2022c02e939b268a02f438588150f663ed41ff8fa08ebb01b4353865d0caa1a9406480cf08aa11447968fa11e7a3eac2da85a51c8e345c72685c5071e17ec9d08d5f1c920c6c147452b87ee3cf4295939b07ee01b4353865d0caa1a942da923f1f6a16944ed8e471a2e39341ba86bd0bf63d4475a8e488a570fdc29593450eba01b4353865d0caa16d476a8f411e861af42cd8e4c9dab0744045805d017a1c2c40a874d019e032403686a70d4a3ed42d28d171c9a0dd41cb86bd1ea24a6412b44118822104a295c1d107ee022c02e84531f563cf47d083d105ba02f438588150f6616841fd43f79daa14ac79b83f700da1a9c954853d0a724e6c243853f1f0a3e24353865d0caa1a9455085a50b6a1ebc7268e4710464b762fd87c308bd4aa6036808b08aa11447c48f851f1616941e88ebb26ed3ce641287bc8a5714ac76ac43b087e110c9cd8fa88a570fdc295939b268a1a9c04581d100ba02f438388230f863cfc29c4aa180ba3b52295c1d107ee022c02e845508a24d1405e87070e16208c40a87c30f6614ac79c8f3b07a22a82295c08b03a2017405e8709104a1ef438388230dde195422a865d0b6a1144066806d0a563e7497184128a57022c0e8805d017a1c2c40a87b30e122094396870710461bbc03686a70a560dd40d48d1701ee004400181010b4a0fe403793711ddd14ae04581d100ba02f4954933487ef0fdc2958f88a58311047d2452b8a560fdc036939b247d4a9e07980d0a47f1a9c32e86550d4a3e947d485b50d7a393468e8e5113ca17e41ba8e551e963ad61718eb49dd3017405e870710461bbc038800524c13ad63528095051e0c74068452b87ee3e241fb806d00ba14ac3aec0cf019201b4353865d0caa1a947d28fa90b6a1af468e8e511c9a0dd42fc8f4b268e3952295c1d10876033c064808b0d4a114c7ce8f3905ba02f438387091046209437d872d0eae1ef4209800708223d2c3cb828f1d6a0a5404f43f780da022c02e86a70cba1954352843f0eba4e6c9a285b507ee3e3c79b8f8503a6)))) (q (q (ReplayFast.packedGroup 6 0x6a4243853f2389066e0a4807526364be403681990d521aac31e83f7034101d60cc86a90d56052431e80ad00da022c02e865d0caa4d142da8075017a07447c281a91eb101d632a865d0b6a4d1435486ab0c7a1a9c383870b1046205437787b30e9a2a84243853d033606a49b4806700e906a6318841680eb121c02e8f4326d201c403a800502ba093c1ab81588337195432e85b50d4e3d647988f691ece1af42d28e4c829302b40cc86a90d561a943888199015a470c353814903a2277429e8539090e14fc3a84149815a0664045805d0d4a052499980bd0e0e1c243858823104a2054377872d0f661d3418283751e6e3ba492d807100ea165c1ab800702ba18a41fc80cb090e04fc0ac8ee0829306640a4819b27460b4479b419b829202b4045805d0d4a02f40d4936d05de4cdc0cd41a98116017405e870b102a1d3438488250e5a1c1c411876b0dde01b43528f2f1e923ba403885970006001430f81a9049e18ac1c68306829306647ac8f4526da0bbc37e40ad833201b435386a90d561a94056931b0292193431e81a10a4e07444ee8f851e9211443188f8b0b8a393a293c06d033202b498d81490c9a1aa4355863d03424be41fbc08b00ba02f438388230f864e3c7c2430580da022c02e8eba83431a9c352931d1ed2346468e85fb1a35052605680cf08aa05244ee91c9253905262298455015a4c6c067819900da017435386550d4a197c0d083a3074e0ea41ab8363096e0fdc0a482cf0a4e38541408d0c82930664045805d017a1c2c40a87b30e3e05242938f81060a4d72293cf6709323b6a1fbcf511e9a3b5c1e8928f09321c9499283f88343114c067819901160174352852708a602b498d819900da022c02e8f491e8a3d3416983d1073102b60cc806d0cba195435486ab07ee18f42da8543015a07447c284170c6206847ac44178d4e1a9472a8e4f0c0639220d0c05d1e621ffc2d286e2815b06641fb80ad03320fdc2a184170116017405e86550cba16d435486ab0c7a1d0c3798f411e6e3d0c228837503424b1c78b47438332150c03686f31e6e10a47a146f381163ba42d28f848a873adc7c244178d561ab40cc86a5019e03240cb83f70a860a3c149821305960a54045805d017a1c1c3858823102a1bbc3e187b3082e1bcc22b87431d723eba379c42b08b618c49aa45438caa19742da86a90d5618f47538f52882f3cc478f8f6904163ca21fbc0cf03320174352845507ee02e40e989dd1e823d9c1d183a707520d5c20b87491ea1105e06780c90d4a0a4c1478209052a4a021fbc455019e0664045805d07ee0e9c1ab84171e823d9c16880bd2586276a20bc1990a8609ec20b92e105ae3cc220bc543019e0fdc1d3835707460ea422981990116017405e870b102a1d347ab830526f63cea182c08b00ba02f438588150f661c2441287bd0e0e208c3e1806d0d4a0f449bb841707f2165c2438621060a18ac13e845f0a7e3ad22a1c0cf07ee0e8c1d4845301920664045805d0d4a150c149828f005a0824109829513b62fb41688f3b1e3a00e403886ef0de6208c40a87af0ede4ddc184859725e12fb606780cd0332022c02e8f5f1e3e0f4401c80710dde208c3d786d507f200542438499091e03ec76d8f651d8205ec0aa49db8d4a033c06483a30752150c147829500ba02f438588150e9a49643ffc0cf074e0d5c0648bed1e61150e02e86a51e8a3cbc16880bd1dd24dbc38343f788a6033c064819901160174352854307ee0a4c10986fd1e6e3d6479282d126c51bf60cc808b00ba1aa435586a5274602f40cd85970c8218822a1c453019e0664045805d0d4a149e99980bd0e0e066c41185970f861884315845a87ef03140678199011601743528f451e923cbc16980bd1dd21c1c2cb88230c421bbc3b5862b00e20c0c01a8037052a3ab49288ebc83330fdc0cc85271f42149c21d844527063eaa293c43b087e10f49c18f9c88531a9c1ba86bd1a3906660cc8f7a87ff11547d94399817a3aac384419987ee0b94034806d01161a9c2a1839903a23b4c93880f313ba0344048809712863e247598f8b03321bf21cccf7307320fdc17283a706c6150c036808b00ba1a9c32a86a50cbe276c1ff84291f0a3e0416d853d0a7202f4259853f0e0e13444118d9b25ba367a214c5271f010ffe1cc89db07ee0b941d3836306ae0e8c9388543263601b435386550d521a9432f85190ffe157c25b8f851d6a1894927831b13be09f446343998a860fdc045805d07324cc405e870710461f0c1ff84291f124c6c03686a70d4a3ea49c18f4b06ea34642e28f9c88534b7c7d243ff811601741fb8399266202f438388230f8610a41ff8f888853150c1fb82e5263601a403686a7262e3e247a5854b06ea3c4c4a192a68733150c1fb931b00da022c02e839908524be405e8709104a1ef47078f491f0a357c9c18f8a9c1f1c2c40a87b30e12209439683f7263601b4045805d0d4e383c29e848727060fe4758801124a5383e9be8f5088530fdc172931b0a4e10a47c7452780ba1a9c29e8539090e14fc7cb442980da01ac35386a51ea24dd41ba84291f590e662a183f7263601b4045805d0d4e1a941cc92f9017a1c2441287bd07fe3d247c28d5f1f16025c7c343ff8a860fdc172931b00d201b40cb86a707fe03cc068894313ce1af499343ff8e1a200c3ef851907ee) (ReplayFast.packedGroup 6 0xa94398c77b0e5b20243b3472b8d9a190238fc4d108151c66075809106ea02a410081ff0bea1b441c286bb0cde193c76485df148a3042388c5f505851a6e26b86890d351c3614c90468e170b4c07183ab060110a62d090f6834702340e883750852068a384c5a1233d1c1e2fa84308daf17d4123c247070a07fa2a1c50d03dd149e2a9820088530ffc14344118a7214ec236850887ff4c0439843c785ba01840e8934324b61d3440a879287830f1c35983c087ef4504186c359218105060f3814101e24a54944807484a3208c3954149a4b609f48fc4075a4d63bec7b6807526361ab435486ab04a20c341ba81e704d20b0c7bb83f70c8205241ff86a90d56190432a865d0b563e147bd93931e2d0ffe35286d71ed23d8c3168d2c87ef0dd43538f571f0213ec5df82971e450c367c9807484a301d413581e780da3a4a0a4c455238501d677d8f6d1eee01d427c8148835f39bc2dc8e7883430184128419b80ca066a05ec70d0179067e319845a82931ab433086550d520dac0a4419b89aa1344042419989be158203ac0750f2e05063558434815b4aac04f40758cba19543528075015a4b440e88f8b1e6e3d247c285c50b6a3e240cd85a5033e349a056c0ad1dfa4e740d040ada73a277203acf6d0caa01d432e85b5015a4b44330819906e60dd40a08f3b1dce3ebc963835919010506056807525a2198432a819906e605020d3cb0707262c820a0c3750d4e1a9427c8d1918f617147a183591dca3bbc2a185a5265902b603a92d10cc219540cc83731e923d347978ed706b21a9c32e86551e9616d429384f9198901d6330865503320dcc03a8efd1e023bd476883590d4e195432f939d1dfe12dc782849909e632ea03ac199034e198432a837307ee4a5c9ce80ad1eda197c32a939d096e4e6c1ba814100ea4d5c0d78f3b1f3a3eb41ac849918f101d6353807518f634340f381fb14ee04fc76f41af8cbe195425b86ab26ae13ec7a08fa506b231e424a8fb9086a10c402491d68283197c32a84b708764a84354855f03ce4d5c0a081011e763e747d68711035d079e3538c7b1d6a3d041ac8eec828310ec27d93571e823c641ff810106b2039463e80bd0e121c2c41288150e5a1c7c0d181e1028102b6330865506e601b43538e8b1d0a3a545f280ac834f198432a83731e923d347978ed706b23b5c35386550cbe4e747a584b71ea2126427d8cba83333d1c0f392d1034e10440cc91e702fa03c403386610caa0dac0a9802705070c3c06841998caa19742da841101e21a940cc8f8b1e6e3e247c2830d0b4a171414141998caa19742da80f100ce0dd40cc8f3b1f3a3ebc2d28f17129a105e18880d083331a9c35481990a7214f4253856083330dd435281990b8a34bc35e938c8333195432e85b51f523ef427d8198834f079c7a381a708221c1c0be80c508ae14c410383211eee195432e85b50d4a105c79b8f8d1f0a16742e2862d1ce5105e35283751f0a171495841a79e8e079c21d83f7252e4a840d38f3b1f3a1c449cb8fae834f19540f3865d252e3d1c2da83f70d4a069c79b8f891f0a16942e2819b05074e0469341a7a54210ec06286a70d4a0dd420b84f91a32171478d80e5017a1c24412872d0eae0a0c0d344179e4e3e820ccc6a706ea10a40cc8d16882301b432e86550d4a3a2c74a8e991d420dd42e285b527123a5a0f3d39b03ce0ba4036865d0caa1a942088e870e32479a208c4551eee3e0421d81e701e60ba47a383f7252e197432a86a509f6104441287b10e961f6c20b817d0e0e121c292853f040e1c6619085b10c411c1e0be80670f71105e27d92a108aa10ec033806d0d4e1aa47458e951d2e0dd41e88d1d082e34542928559090e05fc9628158882f147c1fc441189f610ec3de84111d9e3e22208c43b0821079e174806707ee01b40f38e871e063bcc07880e50e0e105c06841e7a7363d1c1fb92970876115438387190e22079c78c80e507fd1c467d580e51e29079e1ba871125421aa42af86a70caa197c27d84111a3a345475a88250a3e12b43d8818114ee079c9cf8f128e333e340728f1088231ef43ab872d09f61042388c06d1d12039474d43f787ee0b6416b8f3687ef0fdc7a44707a542115421d9297017a1c1c38887191df610ec95080bd0e1620543a684550e863cdc7d88f888e870d5c9bc80748e3310ec95080bd0e1620543a680c905d21c6497a8ef48e3310ec95080bd0e1620543a684550cc219541b5925b1e6e3cec7a084fb00e91c4617486a506424c5431047078e1a200c3ef8709104a1cb421d8f491e9a3bdc7a78f511e1613ec2a58525090e4b9237ec8030e311bce1d581ec8a87150c77746d79ebe3d142e28f688c9b154c25945438b8a3b5a293cf530b4a3cba036c06d25a1105e3558cf087ef0b747974305817a4d3c38341af86b21b5a0d4d2770ddd06860ea81d91dda06bc782419b9e6e3e14353865d0caa1a942da8f890b4a391a0ccc5a11e8505261e1807480db01b40708f7a80db01b47bd407599c63232036c1990d521aac036843b087e4a6c3208074815b0dd41ac8c7a80eb10fc2218fa90d4a10ec98a861e80db3dcc0cc806d0d4e197432a86a90d561a940a4863d00ea19347c285b50352105c79885a5256a391a03ac1990d521aac0a4863d015a01b402e86a700ea4c6c0d0819b13ba3e1429e85390c62)) (q (ReplayFast.packedGroup 6 0x450438687031dfa43a42a181c705ce39cc1279031006a01bc377927f270a1d72127c24f1ce7150c93880ed0122074c0e380bb05ae3c2488b80671d66446488985a50dc64ae22a1c5431e2a39ca785c4410f7539ce73986f1259a411c88480351e153c562a1824f85ce0b5c1db824f0dde39ca2a1d27105ae4cf4377820f25920a1414a91091e26150c8474f1381da494277ecefd21d13c4601a8e9a8347068c8234f0f8c921bac1ae4f0b8366027277ed1410e063bf48be4f058bce177a781c77f0759150e07d80370362150a77ec2d7041e0dd41438d190eb13bce0db809c977f083c1e38357208e1d3c0d1c1a3211d1c0e8a0870d1de643a438180f120011c0e8008f030e060b5c5df8efc9df715bc2c64bbf83664422381c3b723ce0edc16b8f050e062efc77d4f05836e07fc0c1908e9e073c14823806505ce0244068843b05ae3c0c0e381d3222e3acc88c91152226169495c87530f3218b43064f0385ce0b5c10780611e053c260e381cf21693c167829047076e05f4103853f00ca0b9c16b824f0f860b9c04880d1087611648c74f05a1822efe1db82e7073e0d5c5df4f0380ca023404892db01a20a5421d92729de73bcc8744efd8e0609b48944efb84da42e277cc3f70eb93bce8a08eefa2fa0b5c1078375050e3a1c3ac4eed862a4b6a774c06701a13b9e2b2858697cb0ea45f283570e9e0fda772c5ed0d753b86024826d25b60ae476fc131027204241a64edb8c4e189476bc5750bbd3b562a884589da70f341fc4ed18c260342386c70d22d93b3e3cc87529d9304140ad4ec183de027439dd2cd0e751c36386915c9d7b33141fa4ebb8342004c1fd4eb988aa391a75bc36706c219a275ac2d10b3a18bc3064eb385ea478a758c56f0bbd3ab695283fc9d5715d42d84ea78bc6177a750d34d08b13a767cc81ee9d0b083c0468e848e070a6c3814e9b904e01ba74cc32d06f13a5e19f87770f3a0eb274ac55103dd3a4e0a191ed00293a3e284853c857f030c1d142bd857e0af435d471b8e3616143d683e49d1b47ec0d04e8b8f7649ba744c481024d3a1e9228e3d9c7a4ae2742ce851c7a2072742d18f087e461a741c4a702b11bf609386fd002939ce0378035208d093e107927f049e0d5c1cf470d8e1a01ac13b4e6f8dbe01c2646c0df1919394637087748e1b4504728870c9c8f0bd4313470d8e1a391a728d141200234b4723c8031c7b16848c34e15805a0552707c20f011a463c86081cf230e168421f881c9b370f341fd42c58bce1caa160c2c50d720b023b6c2cf0eda0a126afc05301d60af40544d2f8bce1aea696c29525b5349e016810f069e09225dfc75d0e422efa405c2f501a11f563ea880a9a331b7c99e4d0d8dbe01ba2a1c06f0dde1bd4128873f0a860692381c03f041a026c381828499c71e8c1d74cc587b20f5c3344cbb83a61eea646c6310886116a608c2f507492fb63bc877490571b1c8e741a3836e068a411c2d101b200fc14e8822904f1bc4966809c904b1d64922875c8f230a1c95d879086e30554348836a834703ec0d1436986d2196c1b8414980c2052236dc1d30db51d4602e87508eab0b3c3aa482381124a2a056c089015920760309260902b073c98346e380c61b8a0d1c2d90345204e070845890231104997480983924d7a403c43f26e52016044937e90070b5c95e47ef8cd64742038c05d00e101ce02e807280df0174037424f80c2093a04fc089013d0a160468284834b022c0d243fb80c60fea04dc08901351056047841487f3018c1fc43fd80c60ff2129c06104a5095e030825684ab018412a414380be050a0a2c05f0289051e02f81468827023c209409d81120272050c08901410a1e04682868d3719ac34d4729903a1ca23c1c81d0f051d8e41387628dbb205436e47e5902a1fba3ebc8150fad1d1e40a87468e2f205438b47bb90464d2a36ac8230da91e9641187ba8f471e943d1478f8f4a1e3a3bec7a50ef91da63d287688e6f1e9439b47d58fca1f523fdc8090ff51fa640487e88dc320ac37047f590561fd23ccc799100d1fce3cc87f28fc71e643f147cd8f321f323d6c7990f591f863f088048fe31f843f847df90061f7a39fc8030e7d1b6641286d88f5320943d44745904a1d12324c8130c91202e40886488dc3202c32440158dc2005236ec6dd00291b6636c80148dab1b5400a4be586ea074416c839a8ebb01843ae4bbf8202017c9434aa1812a482253bc095240d1a8e33586a2948b19ac8ed49dd80ae4802156c0950559276e33591dc8b1f19b42c743518cde0d421a9c66f06a5176e35285da84cb01a41324293812a0a4a145c09505150a3604a828c851f025414747ff812a46f2148c0950521141635385048bbf1a942ef45078d4e141a284c6a70a11140e353850282b3019c0ac415b80ce056a042c065010902a604880a882af019c0ab415580ce05522c6c66d0b19165633685948b2319b42c845938cda164a2eec6a50bb9178635285e08bb31a942ec434f8cde0d3a1aac66f06a90d36337834c8d3b19ac34e46a18cd61a820d5c0930355142e353850a8283103c0a047bd809e475a3dcc06923611ece0368ea08f5f01b474e479780da3a623c9c06d1d1d1dae0368e8c8ecf01b474147558eaa0a123abc5f10d751d3e03381770e9d1d462a893908e9b15ec0194749820a054e03381528e87) (q (ReplayFast.packedGroup 6 0x24963a78915124a225248dc74f004e056c8718eab123624544ec88950da224968c3896e92371d3c8c980c9018e025c04a891b124a226436886cd10fe3b6c45b88ab071a17748c285fb1149249606480c7012e02540499187033a249436786d113ee3b6c4fe85dd072e43ec4f849258192031c04b8095012625dc36689851db626041cb85dd21ea17ec4be491b8192031c04b8095012621dc48d819d0da21b344838edb125e24a42ee838f124a43ee2fd90f49d57009c3a7815b23263aac28a88769d5714fc871809101263aac4d191db112a43c488781b320a1438e04b809308da1422755c53f23ba3aac1cb88b7033a438c8e891c4a1c703240638097012a024c36789c51db6131c2ee90ff21f6438c2e28a20a3bb461c8ee4eab9d5606748eec889098e4712755c53f012e01d4064809321e243542a484111d55476e1cb89e69f6300d47d8806ea3af19e4198834117da0d724d1c9a3098e27628e8c969098e25da8e2c095012643ac8af8375230146f633c8331071a48728c9d19310f5467e3449210a327009c0a9815b232613548cf5193a32646f406480c7012e025404986b10d521b3c368895512ba104476d89470a0e17744a189510a3a17ec8cc51c38e5220ba8dec0c7074e009c0a99193003246f41e28383026e06540418934a37b009c0ad815323261a7c4ac8091012607ec3a7894722ba131c49d469f8d12136c34f51b1a0ce06f48115015836206cc80a5033836e40ca8b6c93322da240a8cfc515128d464e4998903018e0e7c8c389331206031c1cf809101261d3c4ae8393231f439c82281b72111461e048918f230e464682281b3220d463e04990e7230f0e348b6c39312b9457684990eb036e412a897c21b043a19a2894c5530a75446608087c0a22f082c1155115825a0d520a3c169028d444e33d86c0a2130b8c15490f784260a2a874c2e7076e0e7a86cc04d010943062de8db4a173143c7264dad8b7616e46d650b5a16a3832729c50f1ca520a64148816a16b143c72b508f80ce12d22c3c5670b0d3c7678e91b29f5b1a247d647958f2a0fe2827c43f1a5a0ff23ccc4fb08251d7e3cc875ea08f4a34380809c9f5b134c7d650318be21632744c0451d11409604a82ed01a13ef62f385da9f73044c9214fb58db21bc27d9c0c3073d3ec637892cd10091f0602f87c09f5f0a64107930c9f5b1b249084fab81de06240424fa98aee1a3c3344fa5818a030c3124fa1889a166c1fd4f9d821a056a7cdc3250f3d3e6613e85fb22cd3e5e1cb923c9f2711548e04f8f89c21a8a7c6c23706993e2e36586ba827311b428241338272006c0994f898bf61b02772c66b0d8e3b92156c2ef05593e1e2f186ba9f0311543134f7b8d8e1aea7bbc5eb0c813dce90886570b1d3da63be833e935b108c38c489f935a227a7b3c38f06f93d2e339856f0846140c7a585d89ecb053c7b1c691096d3d7e348836c9ebb1b3c19086389eb30e0c11f83549eaf1b442ac4f5381e647942ac4f518d9a1aea7a7c08303293d3636685609e9717dc28c86be9e930cac1c9835c9e8f0fb42014f4587061aea7a1c33306a13d061c1834e9e7b108c2844f3b8f160c948fb4f378d22053c1b645cb8bf6172a798c0a508693cbe21185029e5b15cc0194f2b8d721acc31b4f298d9e0c841e44f2785da0e8a792c7a90f893c8e40c86988eaf19b43ab4f1f8ae615c401949ad8a2e26b278ed2fb075d3c6e17f82a29e330cb41bf4f1784260a3277cc08f011a3be278ac81b0ff13c2618a83c29dfb206c34c4ef98ace17321c0c331072e0e02777c2ed074d3b8604784490f753ac604880eb01a13ab696b93089d570a1c8794e87a59a1ec2742c3d11c1f0fec696c1a900e12f962ba85d8977f00ec1fd8795835201ba3c8c53308da140a3b6c10d03551d762ba86248eb7137c2ad4759822606aa3a6c9db0d46081238cc46d0a5a140a386c10703550fde2f28eb0850f06ac0d681150a05068e14b820d0ed902c68ae81a31a5a02c20d1d0e922821c349388eee816343a40d183f722820a1c05847098c4e3aac31244298afa1d32143c28705ae0184046815d0e1210a40828155232644248c78487039a11042a580bd0fbe13d42924709850e05742148105265244240b89190885344240b290c08737179c76d4287a11e05ac88441a3a1d21c34058914107ee068c14380f302ba07fa143c2d7041e0edc214917c834749c4107917d03460574036917d050e0c3607981fe850f083c16b8375050e1d6c3ca81d107520e6c1ab830d02a6006c38c43f787ee450487482d72212071c74243f78eba0fdc800442986ea1e445f243f7a28202c40ae870d04da0fdc86c8ee1204a0a6c214880287ef1c34058815d228209b40798ee107ee3a1c38443f785ae083c1ba83f7050e0ea43ac91e7248a3be2384d04f225e0a6c384880287ef2efc1fb83c68ebb4004874870d016245040ae80f31c1e1d74743c3b703fd383e16b8eed23ce383a71ec08d05b249d2058c0b122b9093e1fb917c8163093c05880e1231d0efe1df83bd0d7502c6874824f22821c3471e80b124e2411c06b9108816302c48004d2da21203948c740b18162083c74387591a5a0a1271ed141049e45f410780b106ea0a1c3ac9245016238f2739c10502f204c23aed17d041e068a381c6570d39094e75682528a870ccc1a6424fa2ba) (ReplayFast.packedGroup 6 0x3340338905182314ec85b4905818224124d5c0cd00ce01944d5853b1f9d26ae95280c1108a0574103806900ca3f841ab813f12d627248fc92c51fb23f7c96385a106b226ac6088fdc9fc34a94060884502ba081c066806525c614ec7f052e3a54a0304422890582ba081c0108017120a4a2694481352569211695292c3019a032c94e83a5108a266c971896110920e4c26d853b2305211695280cb074a4b0c06684d709c6211429d8865107e0e4c8c152e3907e138c48452e18bd6163296fc38506360f2296ec9870246220295ac06700ca4ad296bc6ef24ee0fe2743ce8701394a96365869d0d0e4b1c8c592a50b4226aa968c68b12214a2634592889d2f0cac74b4bbf879a2efa728ce51067d4b269a08302a5830334033853b258214e2608cc110b654b1e06686890a754b16060806502ba07a41038fe08ebb16c43ae85b2a5874b0c03384b500d246548c590c5228e125435086870b42273a961c0cd00ce14ec29c8689258311b425952bda006059c7e552b5a5524ad47e0806700ca4aee0af8fcaa56b019c95480651fb54ac6010801702614aa6954816502d64162954d07302c242c2823d04703494a960349146935727bc28989aaa5432724289899ea53b032c034806706d21a2c48883a2a5370e4c9119299875a4a5e3d18832a52b005c01185f1251f17d41244905922e07a4482528b932221240f48960a3f327240f4896a90df21bc8fc4965909a26940f48964a51301a4033833306dd4a1e4c3851313214a06289884ca4eb144c48652738dea1ed41fc800700dd49be168881c8dc71b8c0d0521d839e074490e52618cc6199c10f525b84160b7c0d04e6f88b239bc3e35253809203a4042501f812e02542fb85c5203e25444a685750bc1493e30d85750b55472617891c8a47f03140618628a47b03ac054520f87ba19a231fc0c1017e0f5402c803282ef05dc0aa425785ae095a31dc63b0d6218fa904c41b0f21481e2688558a4031fd43ba51fb881e171a52eca5d23f629040908b64a3f704740918a9c94bb297457d811f186d47e641a884d024620ea437d1f910de048444251f9823e047446f51f58d2219a28f1c6d123e947763459210a3b711b425b4f858d4a3e1417a8620855b15bc1fb82ad0bb147162118436a36315b42c651a78d2212b21f8c5f90ad2171a1f4c3e907e200ca8c9c393075d3b5e04b80951dad464689991410b8a45228c7c68712213da67b487eaa30f22940488095062a08dc160491b846e0d52452c8a5123544460418278a03f025c04a85fd0c06255480f8950a1df180c86347cf8f9e483424e50398192031c04b80950cae1a1c83149fd853a40e24ecc6870d3927164e289d90a3e279a4e2c51b0a4227f2488c6cb0d39229645288770a2e24424d8c1fb031d23160fd83c8914b231445280c71362145c1d389c5072e268c4e285c30192031c04a89b70c4a3e624d8d0ef21c226c2877c8c50a2e2292870c097012243ba452c0970122438445290ef8bce10d2870c9a31156032406380950b860e9c45b8625213b0e5c7cc506f8bd61aea831c5df0bc2178c31350558bee1b02828c6110c7140ae11f858e918b231428b886aa03f178c2ee501d8996048491a49a38bda33c244ac88913460dd444a501b8fd21dea808c23b05813aae1c28091012a0c6c8c349bf865604741a0493b8192025c04990e30a76141a48dc87b0a2e24ea307c60f0fc21c3a44ac091012622544d148e390321ddc9764889812a407c44481b3036e41ba444d01f0122025480881b1205520f644488e3107a048c42848e3823e04744714889907221cc090888891671a1440748999166145c4df4895a03a0d6482a90a9037a406a34fc895018e246c82883a7004e054c0ad869f116602440498eab21ce1d3c8c84895a0a2246c8c9802702a6056c063839f112a22cc28890e313c5225606480c7017e025c04a84db233e1ac436486c721c614e41028edb0bba42748318895113222dc45588a50a3a17ec8d35063833a418a84ec097012a024c87090ef21e243cc86a90f50a9217144f8506393ce25bc4ec89e113be17ec0f19110a03b024404990cd20c206f480e5051a326418c82885112139461e2f782c6a1a709f41bf85c9219f1fec3c6509da38a21da831c02721c6056a80fc091012a024c80f90cf037a418a833c397130941464f3839712293a162228e849d570244049918e934702440498929a02a46c248dd193004e054c48d89a302fe05ec86989289347009c48d815b0972438c8c9813b122a0cc48ed90229237009c0ad90e32326031c48d8eab112a47741d389a2a04719e48c349a3804e056c871891502a6476c0489023202a07ec4d1902fa13a06dc8285015a02a41d40db902ea047024404990f120ce408c4d181bd03f643528eed193112a245433c83310276031c048839f12de0e348de835d202a0dec3c48780a3a3483c41751b1a362435287fd0ff06b9434e0ce90218122024c8699021037a41928c3c35d0d3243fe37588209e8b09b41e449258cde3d1248dc0c7074e009c08c815b21c6464c09d891b21fe2454492838311da476c8eb50ffa1fe246c8c9813b0a2204648c3887f070621cc8eb91c5872e22da8c3c09701260e3487384f922f9246e8c386b11235461e3a783c5004e056c8718eab124943fe28888769d571444494c50f1111))))) (q (q (q (ReplayFast.packedGroup 6 0x375c28a8b60a8630e4c74b53b9a77212b2a17d3eb24c6509aa16c517168150ae28b8b9ca853145c287851316f9509e301867b0d7d3c8e195880d1e45509628785131c85299608f8a64a847192c32785aaa7a74c7c9e947f18fe21edaa10c3210c75507e2898b12a83b0c8c320541b8a2a37b2796c5950b1e0fcc796541986420f0a80dd01b0685505e28a8c34a82b11b49d954138a2a37ba98fd31f0c81504694c93b4a6574cac320540f898e2d42a06c5131729502e347836ea813136c8cf51a788da469aa03c56d280b1a3c9f054038a262e4aa00c227246748cc8d947e78a262cfa241c69910321f9c3bb858709060d0a9ffc51315f14ff636393fa882f0c8c20b53fb8d161a729fcc4dd24554fde17b863aa7eb089c9f9c32b067d483e1ed920ea7e31b1c31b53ef844247e29f6c4bd098e38729f5c5690c06171a9f4d2630b8d4f9e22980d0a7cb196428253e3863619029f0c2630b614f7e18c93d0a7530e4c9d443dd87ba15fa9eec4530c794f6e18c8640a7b3396c25d8e28a7af1a342d553d58806013c20553d388a618a2671cce310654f4611d82c2a79f32ac1c98de2a79b12f45b95233865648ca9e5d1f706820cac63f5349870a4d222d9c5b30d314f262de8c2a9c23147c70853c783be289a9e2c78b1dfb19cc77e53c3870a3e2a9e0c38d1e394efe0f18a2787263c724f9ca2713e6147c4e853bd805e007c09a53bb8cd61b2435d53b98cc616aa9dbc46f00654c6698c8698a7471b342ac4c5da74631729dac67f07261b029d9c68d09594ec69ad8e98a433486474c4f158cea3c541f853af88e200ca9d6c6630cae12b29d5d21b0d8146c61f691b0a7531b9c90b53a788a618929d1c50d18a94dce18a9372a7431a1c2d5539f864a0d0a9cecc1707262ff26dac5fb0c0636d29cdc5fb0c06397a9ccc5fb0c0637f29cbc1230242292a9cac4c11af916ce2d98818a72711c43344e1f8a42387a1d8cf9b07614e462909182a71b039c1824f7b8cd63dea9c5c6cd0abd4d0e22993429c1f383c0c94f8b8cd63e2a9c4c51311dd3c6678c921925d920a641486988b9f15a430185cea6930c541654dbba69236ea944d28923654e1e3fd88310d814e160f18f1c848b0fcc1228592a7070fb42035381a112425c35e9094a6ff17f4889537d86364d0a9bdc38f25a54de611d8594a6ef2d6c2de8b58a6eb131c6d7537384760b2a175c21905d60a4a9b8c107026d4dbe26384bb1b292a5e2608a96862f0c5c165536d872e4b9c9add3050d814cee1778624a667131c6164e6f81c239ba7cbc67f1f2d3d2e2f38f4a9c7b074471e475181c21d42693c1051a4d1d560468754a63701149ad4ec181ae3b02939c0e124e5413e070904e893f19dc24f52d5807e4b5236cc0610db10ab635c82aca22f00e488b50c18b724302983c0db01394b7e17392a6a59717b4320481181ca2042783c43d26753c0607693329dff00f49834ef78d9e4b7a77ac3932445201606a88048fdf1b243f745b58116023c7808eff011a3bdc98d8ef526da3c1c32e86550b69009635280cb00ce009435380cd261201a496580749543175455047ff85d61ffa9b5c05304914da69b189488dc7169437153638116023478c536188aa0bbc06845b58b4a16d444f535f844e0a929aec4d909694d6e24081289e2b3c5434c53598d1e0dbc9abc6650b614d562b785e50b1d4d4e333836e9c1f056476481948dc7383c3714257841e095a819c057026d127e25e8465093d40be81790f0a04f409c81990d6a6a31a0433b867d1cf54d3e54c851114714d2e9a48db90bf236fa9a4c5fd0bf636ca9a3ca930b762a3a6d6c5b70b7a36da6d5cdaf1b5a36aa739c04b1ce54d162bc8032a6871b3c31e533b879e104a023c0470b0a0f8a99bc5e70af610842ec46218422099230fc61f019e188299ad0831f8209b483d532185a6039c3199320a6670aac792c0550151130e02080db087e0f342618ed30f624ab43d487c707c2132422c44c38082036c25f84c307c23c9422c5331897e130c2628deca65f4cbc4d284c1133d4cbe26384bd13914cb637f874704594c9e328864b096d4c7628293088ddb1bb435f4ec1807a3b023a5c74b03414c5e0df81eea62b140492153118392038c3e05027837a06c4813530d83ae12640a147d385fe0ec224dc6770fa6126a74ec1c901ba3a72686cd0d0e794c1e0de93068db3023410786d8a60f035c04e53038bda163a1b9c69106e54c0601081aa9d8306f476052f98d6210e297ac0690d1a16c274ec1651d3a01ba3f1c5250fc61c92978c7d109094b961c78f98a5c709f48d052c580ce198c32b84b6a587199c32d84b6a57319dc34c481d841e2072952c2d725714a2e0108017026d4a2640c8777242d00263da92ad23da4adc0048142a3f315b42c751198cc6433632b84b2a16f145445745b38eee0d0a2d7c5b30cae16ba7f0c1c921993f7e33986be9fbb108c2ec4fd9871e48e2608c3d1082526ae0e7911892cb04dc0c549058182057410392b4908b1b9c8fb47cfa5861f3c26b92868f9f1f3c42292a1027e4a94060815d040e008400b89050a264a24486490582ba008400b9289122d1f3e4d592a5018221140ae8207258612e4032890518224a2c0b5840712ca0f7c8fc868508ca1f3c2424c11819a019c6084e0f802600147074905a54a0304422815d040e) (ReplayFast.packedGroup 6 0x542ca88554782960dbaaa2c36f06da550e12f83a2aa630c4430c863aa9db17ac1f99472a91b0c4430a863aa88b199432b836c8b5316a43344e418a321572533c38f14cd386602c81349af7511470c8e4099b7336c6bd53ab8d2252329a8d35129d94e4e91f863ca5770e3c9d592ec854309f41504d399a6e12f469c52018a5a04e23c9d2a91fb64aec7e04767a4021722059c79301661d9a8afc6110bb5455e14b8e98a2ab1a349c9511f8ffe16ba4fed15513fa447a892d15f22e20a648255121a47e18ea821c0972a6140f63598638a06b40d48ab90430536449281ad035052e0a7481e5035a06a0a648905541871e0deaa9fc6590b6154f6171828ea3eb11b48fa553b85c60ba42ed553985c60a2aa9bd16b208a0a74893476b80b61632059d26701660a643b5530780824c1aa9ac213052154ce0868152aa630f54019552f99e6131c677552d85ea0e9aa95c0f9028554a61768292a6734ce403a552782aa0dba373c6e7067d5496232880c8e670b64399536fa6de1422399c3750e65548e17a8628aa27544c5fc4f498cfe3d2266dcd35071a336aa90c38f075d0dc61b88368aa3f0404988551da7e62fb47a44ca1993632842638ca6a1ff19cc87f9228aa3709f4a7955078d1e542c33454fda9fa541aa8cc38f18e9520e01b806ea8c71fd42e44cd5871a09f466a5461a8c65182a12d4832849545e1b79515822219a2a89ce7f04fa34d2a88c6912725543e2c7866506992f265e484c71789543619a83370065542e19c950a977b43aca80915f177a4602a85c33b00652a365468a89099a3602546c4cb098e2a328ddc67323751bb633986ecaa130bcc132550799d60e5c64b5505a2fe154488355039e4e0daa70cc51f1c3151b6a368d8aa6b727ec4f2851b13ad3d963488471067619a26a2c4ef1eca13921bec38f26b60df263cc38f072631e269ecd451a6e131c69e4c85a76a32143605501a30245c41d5910aa9330e3453e4ab59ffa42240b591069557526455a8521155553fe66f8397191153f61c98c85871e3212a7dc38f06f24c1436254f98f0620baa7bc109021619a265fc673197d53d619d836aa9e74bb41c79218927b251428f893ca9e30e3c9bf54ef87460da2a76c6751c6153a611d82c8955353a425e84cb155153ae2628aa2a9d32a642628dc69527362c54984bf1b2938ce7048ad3097e38ca756cead0869293e5e284cb149d2f1e5e284bd178d539e34685aca9cb054c2594a7f9a72321c09f8a7ea9c719cc33b8e34a9c319cc33c8cd8a9bf16e42de8c68a9bb0c9c13754db8ace171aa6cc27721b209c2a6bc13f218553562688408a497076c9254e4f8a1e393aa69d4b1069953461c983aca99f137c7a654cd89a215829fcc68b27f1532e04194c989be103265fc67d0cfe32fa756c4511d59531e94b86c0a98b1a1ca61c6c909ba4842a60c6c909ba1582a5fc0c50a7952f636484e1242152ee2668a9ca97313046e5473381f61ccaa3dc51d10514d1634686690aef15dc9a245798af251ea23ec22708f952de0418274905319cc41454b58bda1e12a0cc6cf28313bf69778efd105d52ce26084c717a53da67b48586a96308c411e8032a95f1a3c13194ad8aee16c2a55c32b0cfe1ca291dc691247552a62f68438a94f1d8c3ce54a588de3ea2a3fce5b0a2637da80dd2ff08b13c8e0418408890719e4791447d890611f423f901aa823132c25e8aaa8fbf0e4c2fd9410817b02f43ef85249ca30cac7285425a84a37ba9cdd39b28fe398aa51c32b02420d02a50c5131bf148ae34484d72455527e26b86a0a93b147428f8e16a9373bd490d93f2a933147428f8aa8a2f317ec17f9178a70f4e1c2b385c8a73f089c9cf82a4a92f143460d5495a442524e7cd83408e4f1ddc3935491818a14ea8ddd1bb0d31523e22a85348b2308fc2c8548d88de19a2a45c69d239e1a24273548989c6276aa43c3e90b1952162fd93b4a90714342898de2a9031964284547f8bf23982a3ec5fb0cfe1afa7efd1b71fbd51ee12e85b0a8b7084ca2d54798ada1642a3bc32b06b951d634785b0a51b17ac8fc4015a51a00521b9c14f06e551ce1208594a8db51b45494cc38a1e144c661547187da1632a37c67f0d8151b62648da6a72b092c9c4c32b0cf20d6a999cc272666308a9b7c4510a75237e9c488de9b1f363c9b793951b1551ae6c7936f28c62a949988dd29b1f36046d384bd1b1d51a652d850f14b1519e0aa8368a8cb15a42fc85c8989716c42d582610c49310e6218c570a36312a621c51f0a3a310aa31c4cd09822a2aa30ca8d098a363aa2fc0c50a69517617f83aca8b70b8c14654598ce648d294cd2990d8146c62f891b0a8ab09a42d7539fa73e1d9226dc4db14892e3ea2a8b8ea8af4b6c20354558a2614545b44b8f9bd2145c5c7545385fe51461138e96a89f054c25b544d904246ca708c51d1c21512e08e81df275151262b48e68a88f09ac2d754458a4214747115443a8862be42888c4ca887143428a8af6a8830cac91a543f967a143459f543da5b610e270ec5211c3950ee2b982330b1d50e63468668a037406c2c3543788a618ea2a0c393286e15342a083af252e488aa1bc3932366289c40b8545236e488aa1ac5111865498e30193eb24c6444a9f8c5eb27e11e163678784a86732ac2868caca6fb17bc9be4dd79bae14342888b629baf)) (q (ReplayFast.packedGroup 6 0x12c09a556b81de081a92dce591be2131c7344d698b3a496c3a987f30b7d2a0e28f8a8303d2078c51d4a839506078459d4ac1958235a454381e116912b06ab58b9503be2b02ab5c1e903c6292a477c5eb1eb91d2e2f288ee80c3017c030835e8db31b643a55569a4a609baa8ec6b90c81527e0828156a92b14bc2ac5489829e064a964c0df259201c2a38c2f30c41120e23284830b0648ca9f2c43d08b54d96040840aa6b7016c12453598c2e16b299dc689293d1c0e11f933b069a1ae435987030b1d4cee32d86650d3a1ac42c74efd89823bf2997d50d006604ac1a753018106558296ec23f0ada4b1e1a686b90b1d4b162f5823f287646fc2c7835107b201640958032a387470c36144b18cce196c25847db8a4a069493e87daa5431a942f38f8aa5030e0c2a152758706483611f8542a3a3098c138518b8f7209c28c4c6a7124942fe02d9042a16f19fca8e50a58a26353a82ec67f23a2488a515c3bf03fd27ee073938e93d701749b2430381ce0c0c22d89d78f9a1dca4b5c1d7092254aa49ec43f092a3b4a49bc44507a20fe2490c0fb038e069210ec28f051608742ec43bb821a4c521dac3bb076a1aea489c3cd09020f8247dc5d7267523be2b785da91bf237c3ce48e5a28a0d648c046358cee48da066d2a10c6a033485248658f560f8a066c4b9093e4ae440b91b7019a14ec47288651455239625c849f019a14ec51592b9102e46dc03480670a3e4bbc376918b228e0e2c2fb85a106d216bc490486580d2147c4f592ee8c6b21944e987cf093e429431a90bf10a518d643288e513f621944e987cf132e23944eb80cd0a76169424f88ef1222244c195896b0c6a5252477c7cf00d2019c1b4836f126e0e2c333893d0a0a065c79d837a90cb127c43288f911f6147c3e74865893e4174432815d11dd417682e87ce90cb219424f90b7214a127c3e790bf89c62642432c49f10c221943e750a59456033429d849f2542147c3e79569232927ae4f5914693830cb4a2c4937865a24f2486d21b23ed224677a888ba52e548224ec0f908d6127231ac96b0726244a2d2c5a5093e145428688908b4b18d42d2932f1115237e3c489f8911742fc0cb888b11be127c31a867113822434852838b0d8620b43c489f90a2624da865c5a110b92436289890d10520e5c49b50bf819a169429d93e4a14b01a40338368a11f144c442c51511093ed6091921693f30cb41bd488b91be18d42d28fb513ae24f41968671265e48d44fc888aa0bb147c4e04fb5893e147c515c49f1383144c4e049fb8242267a4fcc123133d27be2fb86ec93d7019c1ac90c4938f037468681ec8c6b271c31a48ef893e23bc066853b13a655a44dd8021002e218409a84e9024242924e4c19725cd271e2d287cf258e265c32c93010a09265e24f935b0a3e14744e3486590ca147c42949919316147c4cd491780d2019448b48ef9456147c4e945a58b4a127c477806700ca008400b928112af04dc0c848ef893e23bc2d2806700ca008400b815d099a04d489548ef8d1218d685b849e8b4b1a3434886890c6a285447c89bb0042005c4cb84d910c204d4090892b1456032c0348957074e47dc1cb877520fe42648db85a5222518d646f849f0d2249d433884b90d3220643bb921710de136496e449f8c6a27e424f88ef13dd245e1908276893f127c4e4863513f2019c97a92c52232146425c956a893f26444f7849f1f6a245a24fc49f090e033429d89fb06b227aa4fdc069132227bc2d785f7093e121c31a89f9019a27ec29d91bb092212548c549eb893e01a489f8499228d26962b785e528e1264631a88ef13f125160348067120b199432b836e91df264403285b9270627aa24fc8ef120a12e431a89f90cee1a6440b920d134a127c2d089ef1f6a245c03485af0bee27ec8dd839712893ed6034806726b125ce01c8e6e920b18d44fc848700ce4cbc86148ef80d2019c85d48579f6a01c231ac85700d2019c31a90ba90af264494e89170f9e146442b46358c6a4a7448b46358c6a1f3c28c899110af23bc4e48499092204fc42b84e3231123be26b908e8c6b1f3c28c80cb00ce18d442b929d122e27ec477899109c64d74a4489c912e60e942478393219523be03390be8c6b01a4032890511de09d411b806900ca09dc06580c100ce42fc2d089ef0d0e55b48c7869d0c6a0c9a482c33d11de05740108017134a04d4090806720ba16844f7918f120955be198838d06b555b603485aeaad701a42d785f70dda27eaab4c487265e26ec25d89f8aacf44bc1495373870a4dca939c43f24e555960af9564a2bf178c8af54bd87063ca2a14c5eb28e5375ea148dd6848b17d412252d581b24b528e2c5e7238905de0828176a43b1a2ca5e4281838e48720a4c28102911b6e04586da8013017c0045565839254aa404c03b00dd0016037800503411e560b2927323da202400880030f2926ae04589aaaac7013491343b1876247daab0c4d90815557e18c823704f1557602580849f1b0e1c7c6555b8b1a50ec1f45559870e1aeaaabc15b2aab0cdc1a75553865a554608e9234aa9f0ba49535493a9265482995d32b0c6d40ae2b6902aaa9b020c0a784d9032144ae849900302c2430a825c51d2445208e8b8912b2096208c8a244378122025c21b54258126025c2844aab95565092aa5c151223155260a8836eaa23) (q (ReplayFast.packedGroup 6 0x18a43db88cf0b8a16844918a1b072e25322e2cfe30b8a3fb2467cff10b8a40223dbc0c70052099404b90071f9a3fa475283591245095e06388cf04ae1a3c1d3425784ae27143aec0c9018e1d7212bcfc90f6e095c09d88cf1ffe031c7e98663096e0e9c9fe80970126278c4ea8499201613e47eb4fd38b62271646780c713893f2646780c7012e024c28486590cc616c44e2c263074d095e46780970126095c3db85090cb2198c2d589a321c2464a3dbc0c90a7214f44e287b709a226627e3c1b303dd1ede205899884af233c04b80950126095c7e98ff51f923fdc27d87b684af3f1c12b809720011ede06383a70192031c04b80930d1e0d8c2d794750e12198c285922d13c5095e7ff83d1088a233c2cb80c701263f3c1fd87b724ca0e9c1ab836304ae3f4427d8fea9f9f0f44222900c9f8f165c7ff809701263f1c7e78fcd09f6112c1e8900d88261efc95683fa919f233cae54ffba64a41b24e2c0c90a723eb429e48cfab9e1a1c064802b2672031c04b8091012a024c34e89110d621acc36486c71dae3b6c20893a10b5e141c34f8663096e574413382c7138a3fc48048ffb0c5e233a4e2d5d3138a25744c28cd599aa234a4e2c097012657544e2900b1fae40341ba901eabab31e44b655d3812a3fbaae8c0c7017e024404a827905920c9aae7c6870db1572e51695cb2b9b1a3c36c55cb925a572cae48982ab970e4c7fe55c9812202544528385062a3c2435882c69e130e1478446d984c616c4332836a841f0b5c107803f0db1233e4678a1d04fa2552ae3c9a31db53cb62f88f2ca7b71acc35c93daa58f195c32d92c6ab8b571459585131649571628a8d018a2e3402ae1c02f08e657060d58508ab7f353428a8b38a807500c5b655bd8a2a144c5b255bbab7614442878b24ab772ca428b8cfe9a2b56ec68a8515165156ee288850d1655356ea1f85150a22356aadcc41b0a5e140aadbc095012e0fdaadac387046e0b0aa63c38f298e548246fc38f11be5482ad9c0ef21b156c675588a4ab4f1abc35a864098c7537c63085bb18c5568e28085349ec3038406f8f60ab434e942d6414581f205120d4c1a9126d567618c92caab2b49dc3d35375887e4cce8e389369d0f036c7438936a63f0994137520783aa54aa404c0e110113a8e0fd8f289cb72e1c2878b6c9b9f0bc41d14bd38cde19ac999866d179e089c6fb93751cb514ae6d093751b0512b625c8bd3095a373c29586af0d6a190419183211862024c0488883040a3a8a618c6af0d6a30c432586512b2914ae5e984ad1b9e12e461886af0d6a156498f8561240e14c4758852aab2716e4a5dcd8516ab145c5aa520798621abc35a8559263e15843208531254d373e6e7847f0cd6362a6e7c47f0cda14ce6c185bd1b1112b625c8bd3186219b4335866f1b9e568c2998ac3095a481cad39592a40f19b433595ac895b56842564c5d8a62481a561c4b90cda52ec265959d1ea6317456185bb1589567626584c72b2e16e455c54bb897219b4ace8f532b5616e4a5d8de4ab57379c2668a9eab4f56ac63285b718dd56965318227158d565e26384cb1575496e5b6812116053176ace85bd0b725692256c4ad0a6719bc41e44ad8ca2192c25c84ad2b4630c4ad3808101a214c4299959718ba567492d95af898e132c55e4c5d8cda19ac3378c5d2b5656b66fb8e090b6e37faad5c66d0cd6564c0908ad32b5316dc56355a78972102aad2c4cb1595568e618864f0c9619442d585b1096612b413182f308aa1a7c9b280d0ab431abc35a931eab3f04ec0c8525b8cda19ac2dd85bd24b55676336959d0b7616f46f8559d8cda37566fa85b91bf9373e25c92149863192c3288067096514ae35a852a97a719ac5e9847f1ba50c46188825f04ed2f4e23f866d0d5e1ad43378dcb186216f42dc8dd11b9a375431b86410c220c641908dcf17a63524113951b19f93d4e35786b51ea5566eaa786369ea71cac7a98f4cab33132c55655978c961abc35a8651018a56568f284acab2719ac3378acd024231aa984c1f90ac1244e022891286ff09f41bf43db87b613fc98455918e1a1422ac7c5f3048647e2ac6c23b0be6163aac5c0ef04015446a888032aa9f1154aa755898bd618daac3c03513d507c62a581f0ab0716f45cb53678d4e1aea912d33907aa01d28d4c39706620de28c9c4552b05457e2ba915e93f7110c4fd51538be216528a8c10702161412717c61117c935ce8bd85a12275339e7178acd097e37fa649cd7319ce0e5c64946e3889a1b8a83bc0d500e141b60e580e526cd41a61778292a0c346841c692249de34a5c8c94ea59d4a45442cd91529d4b16842ce91a89d473a9477881bd1d453a960db81b11d49405e8349016a01f41848075019a03241ac0d99078a0d341dc0d99068a0c341840d9906c8e770e5c49441f581ae06f477f873b03e94cb601f829d265a4b52ac2c3830791560e17a8624a57b4af40b881652185343601a8d0cab0304040a1557f82020692abed12f05153a7601a8e9caaf713c49215579a25e29da9a0d341060142b60e590acaaef0f4422283faaaeb00d403752598222056a1bdc33106f5466e04682cf052e4962183c2cf060d44b689f835922f51eb63d68704a23b44742d0912d0b0a466aab9c68b0d41452e5c68a4303d22d0a88ed11d0b0a452a74ac0e51d2955c60868154aadb) (ReplayFast.packedGroup 6 0x189c19382b70bba0e544aa8a2926f623da3aec8f31096286a36cc27f0f6e01b403580c9018e025c04a80930d164fec9fe82570db21ac435986c91db6574420885dd0a0e1d744288395129a286c508838f21f5214604989e112aa28a44fb851d071e43ca1cac5b7072a23fc4ae8a21141e0cb42b485f90476434c4694395812e02440438095012617f487290f521f240a487e82d9072a111406a95868ebb024c4c2898112f625dc4b785fd0a3a440213fc7b700d61d7413f88512ae6138c4b14851930a24cc06383a301921a7c4838847072e1a242cf853d12da4e444b7427f818e1d743db83a300d6032413f885111b20e3c42b869f108e1a242cf853d11d24e444764857aae6138c46e485184fe1d740358599018e1edc1d180c9012e0254014869f108e1a1c34490390b3e0994314853d04ee09d417b8221109602c47528fc91d2e453427d891490972534491838f1d2d211e05f802700321a84270820512c909fe13f875c90831acc34e427f8f6e031c1d1827f2ae6138c4ce427f92ba017404b8091010e025434f892f071a45f48bd90bd22b6411422283d1039e040406a803510ae09fc4f5483d865a524a3aec7b7017e07fc3ae47b7818e4b441d395c88ebb20f400c8027025e031c3db884110c6211c45b887f2ae6054c43b83a507261d72423c091012640640b890729083031c04880931072219cab989db10820e94423839312511ede00c8027025e1edc435884b09ba2144289885890d7218c435896309ba25a4289897690d7077c83947b78032009c097883910c61edc43d4863804e4b440a992a88f6f025412b908106ea42223aec091202a41d482d816510711d4e0ef9071205a06dc868473b8d0e48b43ae44f98be233c2015c4f90b3200aa311c94304fa277a27ec8c90a1a231a058c7530b3a166c89a402b805613f4058873b2b6e03240638a1f142e2344311895904fa18a44ac8983018e025451683a30c060e3c8b34623805613f405888d12b6e287c04a895904fa3fbc01584fd01622344adb8a1f12b209f439d8a170192031c04880950f6e09a43c28623144a17e48ac903f053a448a3c2c5eb0f091ede01584fd01622344adb8a1f12b209f439d80c9018e1edc31488ee8f6f1cec50b802b2b6e287c06480c7012a188c51285f90ea71d4c8b444fd8e7613e401595b70192031c04a84fd25a20c8418a8a1f142e25643118a2511a209f42fc8ff922d209ac3a9c5a1226d13f63db802b09f21d4c39d88630632234450b95b7143e0254133826d09fa09f44ac47b7805613e43a988630bd61eda431c753018e02fc19385f304761ede2ca83ed13311d4e06380bf012202549fd93fd0d621acca7483268e7713e4a03802a89f300ac27c856d2b1a229227ecff30b423f8a27cc02b0122025445285f326e6563411d865705921acc34e80c7073e00a4132892d1306256450b838d1ae50dde36389d8849f17c48fc420f871e025417f8f9922ea27c428e89de8163024404a90108057031c01480b106ee00ac504892d041e285c13285b7144a13e4ad88983049e35ca27cca25018e56c41cf424f871a2562107c4fd004e054c0158863125a025c04885970e7613e417b826d04d6093cae4898312b20e34830917b217a411489d912707a204f410744f9805613f439d8597004e054c49680970122025404988a505822564134824f2b92260c1c6917b21ce13e47e744fd805613f239dc0c7074d171632d935689fb020c4cc402b89fa1b1c06480c7012200ac00c802901261714041869d239e3eac34390390302061c1d382650c520fd4ad887530f6e09b443588731142286c4a6873b124521ce88e890b126a0e344b1486b923e227444a894a8f6f00640148271251e18e23a9c6c7239e061c34e865b069e0d4435c826d0c71171627e86c70192031c2e2869d0cb61a1c81c86291e5618ec136834c8b8b13f400c80bf010a48ac363862b0192031c014869d0fde1a1c81c82650c524caca10863b0bde55ac136883d0032009c09781530b8a21dc44e887310d620e44478227027e415a2e2c0910126222480790170b424a942e087f30ea5167e04b8093290113f627e859f012e02448e786b10869167e06380290d0e099432d83a72b92031c05f8027003200a467886b90bea0c9c1388249069e061c09844fd89fa1a721bbc3770b334fec27ec6b119e10dde50489a3144a16dc50b868f04c61d7212bc0c7074502c605882570192031c04b809506ee285c50d894d25a20e8c4bd838f200e4ff431388cf14224fec35885dc86ef02c412b8fff0b3e166c2cc85c50b6e1edc51294b5145a256406480c7012e025404983a313060e3c7f890071faa402488983770c5220b44e2880d0cc613f479e89e28f6f4b449fe80c7074603243138a29130225541c790088b8b03240638a09141e252c96883a312f20e3c80493fd0c4d02c612b8fff0b8a168405889d51422031c1d387b693ab025c04a89d48163286c491867f018e00a413280c9012e02440438095012617dc31386290b8602c422283a72b6225ec4a68393298e3efc7ea8ff1038e035c16b881c8b8b031c0148265019202540498fe31fa2171431383a71fce56c47e4c37522d91716063802904ca025c7f480950b8a3fb42cd8a1113ab179c2ee49c58192031c04b809520c51ede34f80c70052099406480950b86)))) (q (q (ReplayFast.packedGroup 6 0x19cc4f386751c9a19e466486771c3627943388263295a367c26885790b624f54aa580329b3317d45da4d6f870e08dc2a14d5987060ccc94092f3078534ae28b8b3c969f145c5a74d139a26047c0908b009a272dac08e8c3c99cb336c5b0811d1865336e08f812115ed132699884c9099613346e44cd5812e01a417993e699a7565cad54ccf812e11440684cc18d621ae41e144c9a662388c99884c91ba5324e28d8e349923384c28f8e3a990338fca4e8e54952f2a5c55f8aa509762aca54dd12b153641640b78fca953705a40b18fc0952f2a5ca088a9a952f131c54b4c7da3e614ea625c6590cce0db218dc31b0785207616b881c91a74af44694375832e0dd4284840f24c52ef619595508e631a9c5da429f853e1cc419f4bb58cde556256cc5f30b252a362fb874a94df038c92b43ff86ba12449114285a3524b9c14283ff0349299e9b7850494cb0e5c198813f098a43fa526c27d235128fe9148393104246ec3d185f727ee0eb2517c4231e0928a6a018517283528863588430943b199432b836a908f17e42b48846943717cc11d91f8942f11040ec87ba9423057409987929337041c92148dd81c6266a43fc87f11ba0e4c1cb8a6e941f03947854a09870648c24fbcdab218236b46e049f180aa410a4f1c61f0c4e114c2ef49e18aa6262a4efc6f9033f1f340cf45298a9614a24eac7c708b126de01d8070935305fc0aa499d805603424cdc2d5256d2666168843f0b4224d43e392ad248a3aea4cbc45305d21d724c8c43f1b3526362b7859293171144ad149898bae41a24c2c4f1297d13fe29e84ff0a023cf22d4c5e717c9169e2d385a893031be43e6881292fb110c17092b692f710fc76a497981ba05c4037400980120fe24bbc49907f925be07089ea92db10f41e7841492d309ac1e049658c664f924b1c69509dd1fc63f885c092c318c49c6495d821e54524aac5d71d1d25460b393108343004400981430e4206823aec0650eb925360e582d30f75252e04682d9256d251e0c08943894e55c249fc01b1f5501c60708070926b039c319845e8ebf0b6c142875f0c190f6e22883da903b023440e46e381ce0b7c3714933852e200a497cecf0341193632684b6925b2a34a364923947228fc2638a48922b0d34918890b80ae04c2484cd630a222d22483c4cb099a3792481c5ef063256d247fca3911ef143c51e48ed91da23cc47b85b919b523de6498d2b071a334a479cccf1ade0e3469248eda9fa1ede3db85b911d323a4648839719c923a61c9838f18fd1ede64983930f6d237643f9499150d2366310827890ff21fc53648d3a2163f6c0b490b0919f53f466d48cd90f62a9a464d50b1ebd231e46388c915be048456c48c9823a047c5da48c794a228bc0918a4c917f40d45de48b7879a3e82455c43f0aa2117a450c0d51f6122760288136912b016409b488fa5fe116a3e0c7c10012222600883f89107290c5b3812115f921fe5338a6890f74e5c5328b0490ef4bdc1d74873871e5712435c38f072631f2433c38d28a1218e1c9951890af32e4685838d1aad21466898cc1071a3562425cbc50a2e2b72424cd850a1e36623dbc38f19011d7607880d08c4700ac2f186c70c82188c19191e48e7701648fe46238bc6188c35293bb1336178c363864105ee1cec311806700ca473c270884925624a743c98909077a4a6c4b0473b8d8e1a7428c86231f5a1964797899b131614844c646238c461f3c28c849f00ce266c4c8851d096e11b44c646238f9e146432c86891e5e265a2cfc6791ca11666190827889fb098c13b44fb812e025475344118be240aa1cfd1b324264682107d027203100ae4d1802b073e16ec20884fb0a2e083c4c444fb910646c4450441180560e7c2de89a90a2e22721cfc9b70a2e22aa1cacef11de909fe40d91b4841f025c04883ed086502c604880950d621acc164406d863218e2015c02b0b322262015c06d04fe031c0148265230e0e7c0158933129a25744258d72805709fc8c3806d005601ac1078983016225ea107c0c704fe0ea4036802904ca00ac03580bf04ea09dc11b89a3064d02c6063839f0052099406480bf012e0254049827504ee215c11b8395064e1b1c34e86892072167c29e86291d4a02c48a684fb0c46231a036c27f005601b403580c9018e025c04985970eba1edc343873b0d3a098c1d286b10d661b24363869f1dae1044ae886251896141c11b82670cc612dc27e8951144225f4466820f143913f627e8933127e25744a38955117e147c8bc44fd818e0e9442b885104fa13f242bc85720ce241a42bc84b071a24ba428c091012a40ec01a80d5012e02548b28e8522c51d76015806b04fe21440488095114a0e1c11b875c90a3256419982631f1a16bca3a827704ea23442fb85630aea0bdc1108a1f108f0a8413e94630ec11d762fa82c884ff00ac13f88988db3441c0b290bc856f0584844427f8db209fc3db80c701260e9415b8933130a241c1cb90e6856f1b643db869f04fe01ac05f802700320adc343869d108e1b24103812f20421e4c41c42b78f6e031c36c83a504fe01ac0648019012a00a4049826504ee09d417b82210eba0adc18c82492b6e18a40588395109633544ae484b871e0e4c4814395a1da168486e42b78db21edc03580c70052099413b82f704ea08843ae83a504fe032405f8097012a) (ReplayFast.packedGroup 6 0x48040cb89c90972135449f876d076214b46808b35246e19e409c8b1e9a0351648b2832b160e1a448ed4aa7949628c48b28a32876348040cb83b11726145c553916514e52e4e28b8a5887630ec45958b3f8a2e3102595c1df205a145c60543b183be1acc296846d0d72145c1d8902d27523d8c63b43b18e32103c6859237076247dc4d6864305ee1dec70387fb0b8e17dc31786391c1524fe8da854d139213541c384d124021db4296838508da49a47b1893e964b2c9492d811f023a30fa49fc133074253f4844893f164b2a94524812314c524fe844876d217a0b740b081ab127e3ff24e4c4af0a9b46d41c28387139245e459585151452144c592854d16712cae28a8b0323ea131c57949c9870e489c4e48d01165527266a68691070a46d434691791bda145c5c98b3f171a2c4c2dd89c9172244d423f91f69bdb35348da868d0cae37b46f3958d0b7237926a6cd4d22f1486e08e88cc9a9b486c1c287e7070e35349138d4d070e464c28a8af29a9b353428a85130a9a2c926a6c46d1a9a141428c95c51fb20e3c196928f224620b441987770f460d041d7847f03622d8a6a6c19724ca146490d8d4d22f149ee68385bb1a0935361c2838724f6145428b929d252e353294ec38718694a5e94795c4a4f749ec57c8b2b167e4a3e7ec930513f149ee3f3851315e61534ae252699762145c706526588da1db425b5227a32630d290dd1b5145147d658191f51609484e1c6837aa3eb1454576854515dd30b69e48c2ca3d30e3c1c68b1ea36b1a2442051938a2e4ffa8bed41715e521ce43987e6a2f345d4a068b6ea2eb145ca0946c5a7d21b128b9cc590a2a2bf23f3d5bf0a2e1f9a8b6c6650676521a8b4c423086904e623681390eda3d8a8b2d3c513f1458e22787e2a05b40b491449c98cfe0e5c41486990a32206409c8789139145660918a80a29b4534592812114654536091811d14e512be29684aea26f14b49d15135872619fc35986b90eea1ddc8db879d0d820eb42fb82f70c710b76844910702be42f216cc2dd05b244ca895c6732aa507a651b8b3703d22d42257c46d02721db4257490d921a3f62893c1b12a41448e1c78828a23b129c3b6813891e737e428b8b9e91d323a447949f9871e27e2880c65b0ca6198433395668e430dec1bc90710e424a9287ec10f02b543ee6bd8e569f8f071c7e34feb83d23faa76ac68d1da93ebe1688fae92ef112c4bb48ab81ca22aa20fc41f2b8543e6331953e9823111460850398bea40e27e6c0651f9943ce21f8ed28e6317d43984997812e265a059d27b016543b62f68430a1cb0354aba5077806a41da86fc68d295923ee22988fa92d7058c4b5492183622482549c69515253bee2f28efa9c5f178c71750dd80ca558a869c33b2a2d1d460b887509a4f006c69350d18d4e47d2549c67326a12a2e5458a92a18317cc9ef50b18bda4d0a3f1c7e32a55236646c8276a0eb015c9134fc781ae3f1a838c1cf2b0141be1098a7687730ecc1dc86baa0cf14048f4506385de175c78b46bd8cb24d4a307c1d90d7a183a82dc5f107da10c27f5d52125f63faa82cc78306b5415e336906ea0ab084c8345047866222ca361c67d071e4c2c94b86c2a07f1154312503b8d1a4ee281cc3ed26f130ee26294d6900755bc40191a095ff2bfc28b8c3aa06b077c8da902da5f65482814c5f3070a0c549e8431b870a1b3c18d50279cae06745d84e77a2c2413414c91729ceb39d473b86031cf939d62fd85fd1ce939fe73d8e810bf239fa36cc6d91ff940861b88152850f0a1c283501f87da4b8280cc4232b2211d4098805900a2471280bc5df0bb240561778626924b1b444924a8b951613142658d7c95172a2425e8a8aa023566c320500f80b20fd2806d5052301402e259810529c905ce09f8172a00f092c9015001a20642ec0b28fe49ff30bc41324ff7869a196c908477f8efe0d6a7fac51515bd07de0fb8fe2931b17944c64ff3866220327f8c43f08b51eb602083e10f5a02727f7c5630c8641542ed4fed945e198c79e4545871e48a441488210a8a3fb27f5c4cd245115361c786731fd61b0c41488330a9a3fb63d195209fd714642a28139032e237a471c8e324511b9603186e49fd328742d64fe7871e4bba7f1c31f07911e5621f87949fbb199419d833907d24b827edc11d02422ce2036c6c700d919262b286810c913f5e2119590945703cc5154fd58d960e0c1e24fd387da454a4fec099053227f27e8c01d005a04c27e7c0c303fd297e02c8ebc9107220c7e7811f0246297a7e7ca9f023a30e27e6c0ef20493f2e1c683971a8d3f260b68e9524d23a223ccc4470f313efe038843f25ad3ec669689369f57096c91d4f8782164eda4b4c96906d13d4629884b48e4f1724867837882e704740b98727242d39463668e509e472b04101910a9e1719bca8693390cd13bc633384b29dab13642594c8b98f2322a768c5df08560b22732cd7b1cc93b3e2f38fdc9d7700c4145829105de4cda372c8b7089a1b92753c04101ae06cc8234ea589b23c8a747c5ed1ea139463528f869c87556ca1d8f1f07d251ca71fd3f324364ed271ac6cf0bde4f8a30ac6151da1388e1c183549c370e0c94080572461384e199812d06a10ec60ef811d076136b61998f369b57437c0dc90809b37098c2d749e78b1e1ae42a149e5866648ea338c6731c86)) (q (ReplayFast.packedGroup 6 0x121c1c3853f015a12e41b98fad121a22441c68341107a222c47f89090f120dec14084f508fe2d8227ac38d097224243c4837b01f61ddc9f98043066211fc2ae84f50729157625c86b303b605b42ae81270a321c4c82e871d2ac923fe41e88ff08fe2dba47fc48711160e3452c899d0f021e740ce9389075a4b4c12582f711bf0884138488b91162cfc582488b871a12e429f89090f120dec140847f15e50a061988679050206740d88ce5298e0e548b191bc907b1acc25c8487172620f47068123176120f6592815d107a237c1ca89c109ea2e1a41ec38d066214fc0ed855d0a323bd494d905d105a038c0e495650f1249241bd873d138207ba1a0c90d06e622441c68331015a222c7d68139090e0e1c47f8b9306821dd43bb91b70ef24b643ce91a106f64d8c813867f107a321477a8f492616113c16d81672a3d23fe4868373112204e435980ad09723eb42438387052a1c8c5538b2103b623fc8de8519027612d2590c4b90ac12426359879d105a0ebc4848fd894ab2bc42888c2494970c647bb47238cf20e3419891d706821dd43bb877925b21e749c4837b075e0eb416882810202059c07181430e421c8c2dd92a2921b0dcc1c3888b027202b47d68a5516562c8428c8a4b17ca243458e8511198d2f965258bfb02462f9465b81b1251d2c8635984b90aba076c5908a4b17ca2fee23f8b0c97cb048c655819d11bd2c8641e8a4a94b30cc43bb878906820dec0ce899c949730042888aea947b363428b8b5c94631acca8e49c1833a37840918c5491170e1444580ad0972053c3488ef110d926766f1812318ad24fe51e89c091ff0e3c41e83af0f3646dc91c8b92911702b409c899d111628f45258b6f09962ec2466c87b119a2dbc08e8c4091170e1c09c80ad06e622444ce888b164a24fc28c838f247220cc3d1952102da06fc47f493f815a12e449f488b91220dcc1c38139015a267425c86b3111614642ac488b96422e4c4458a590a2e28c2445c4cb11162bca5c9cc550a222c0a590c90d16422d26552851714912c86486883d03be396a55bc50f170d222e1c781df0a2231544459238954f2a9c582499d8d6602b425c919e92af054408b48c9802e0084032895690db3cdc6e7923a8d7b18745f243b18a1e34aa1b9c38502720dcc59e85171a950dce1c285110761032e2888d4a815b0e1405684d510da1af40a7869100d2032c25983a30cce0dca35ec0ad0d6613542ac85610a6221b40a78691119212cc62582f10d7923260fc899c8a9b031ca85854c912304e4add486d815a04e41c383851f5a1acc1d084d50ac2076c2ac8519035a21b44488b2118e6301c6758ced065619e446488289123224452acc7b0a222c1a448c395182a34d459a832b1e3a19e455b923490db076c26a886d14aa0e3478e90f11122409a52ac86d09aa2954595ccc90a222c7a55bc12310ad2956891838f163a331c0ce90f090db21b464c8c9716122fec3398829065a232691a812329fd21b626a90eb230206ec1cb819d1ac5069e0dd81a6845f08bc11c8032837747a40dd8b488a9b1a4494188c883770e5c58440ad837615344368139070e1acc0998ab70a622cac0338a552142158403181ad20d6019c1c286b70d5a1ae414a8fcf048e479c75883a32146034c0798fc5205e404c21f9087006a074416980ac94ab06b41c38133070a2e4c7e78eb114aa0e8c8174b938d66158252dcce51532048c52d4b2b90da0e143598b2b057e2e260ff8560965704e40d68387026606ec2a6886d070a1adc35686b30d720a542b0824701a603bc07580f3205e2cac52ac11f071e295408e915894ab144460d411f823e453452a4b2ba0d6417c84390a31f8a404c0e8805f05a600d4056843f21412ade436893e823f047408f8c0a83772cac2a6886d02720e1c1c281ad171206ec5c98511156d2e4e0ef811d1ac60674099906a83772e2443681bb027206b4595854d070e435c0ce8ab7023a04cc83c4b8982722e242a641bb8a9a04e435c86ad0d6e0e1c4368b2b048e03ac0dd4b898a2234720ddc1ad0266486c80981bb20d52cae2a68139070e2a9e2888c568a9b04e41c389c902720e141c389c111fe15345538fad1cb527065c4850f16dd24260ed8e4090db04e41c384d310da24244e089c91cb623fc553d5bb0ce61a6440c877723ee459489184f519c92706484886d09a60e1c09c89c128d2077c5538b2b0a1e3032595c1df0a2240b462a4aa7987e40b460549c19382077c08e883d2b7527064e08b25024645348b2819d1531270628b8aa5138229ca484c139121228f628b85111bc528d62888de0921304e41c3890913932bdc2878af292130e1c269813916de14fc2878b87147a2ca43388cdb246d21b62698139070a24241c283871392153659e83b18a1e2ce209cc387070a46d42a6852d02720ec449f84b910da2d245a38b2115de28d41968fdb28b121b625c886d1393145c5408c1919be44ac6aa493f8d661562436c5171aad0ec62a684d5095d04e62a689c909aa12e490081970a7e13c42438387127e04e41d8886d172623348b2914c90db047c08e8b2b18810ec6553886d229a04848b28b6e827324fc2a689c909aa12e41c392010eda065c29f84f1090e0ec4553813910db2c14576887110da48a41c79123205a20848dd844f03ba07943d180bd05aa4c2a09cc3870a9a) (q (ReplayFast.packedGroup 6 0x35fe13a8d7f04e137b613a8271009e35fe07880849aef09c43ae827486a73f441a94d2b863e0a0a685cb5b097a2d32667c1fd0ac132662f68b93a7462a342b04017802e2e4a621c0171885197e00b865e992f005c64c4473802e11ca54bc017152d2d4600b8c96969f005c83a422f802e08ba3c3c0170f0d153600b854c9587005c8b64a8d802e404220bc017082d288e00b8fdc9433005c6674a13802e3e1a2bbc0170aed282e00b9344940f005c7854615802e18524f8c01713e1280e00b90be9017005c40549ff802e541a4f9c0171e3d0a0e00b828293a7005c7a949d1802e2b0a4e7c0172589272e00b932e9377005caa74995802e390a4c9c0172085261e00b950c92bb005ca854945802e52c2495c0171e590fa600b83e8922f005c95348f9802e4092464c01725bd22be00b8eb09103005c7594313802e0c4a437c01723c908d600b823481a3005c0684033802e00ca430c5151b0121364268d80908b077c08e884490bf145c2898b5090bb145c5a6485b8a2e28da429c27d0e4d213628a8b4a907f144c6d0483b8a2e2c8a324c77d0c9120d60fd8a8a904b145c5a947cf969614446bf469b8a2e2d622d2c5f52785141e2878b4e89af015491e406d8bde01b224fc5e7084628bc2ee85751d7110a600b842888eb005ca694173802e08c4a58857b1931033613d8a8c8183108c797850708ea06aa034c5f10871019e4128fae80cb1b3431b4025820a0552011c95d02a9008632d869c802f220401080171a16135c41a80170d961a6c8c789cf122e1c0c4e885b71395008600b88351102008426b89da804322040108017093e1f3c28f8487002e1f3c41a918f1432245c38189f30b6e282a010c01709ba342a00bc0cd0042005c011802500ce01944304067819a20d401280671c0e0c8442f8069047e16f442d4069819a20d401283830042005c098835480cf008c0668021002e0094032c131106a030403380651e822a6c95a85271aed009603480cd1076008c4378025119101a600b8021019a04bc011806700ca2a6c012d08f093e1344440402380d2005c01080cd0b4a04bc0128065004609d2012c025019a16940b98945106a01a47038321019a51d442e417390a619dc41f884d10760cac4379234804b005c01080cd0b4a04bc45789d311f203344308e07106a01a4033806515364ad425c81db076e0da40b9892a8047381c41a8315004a005c0118249252a4ad433683be8b4b381c41a832100d2261c7ac8f410b8a169470388350706261c1aa80691e8217144c945a5944616945034987a56203364dd80cd130e37b2066c9950199090e12185f32a1d264e11f88350642264c501899313fd26566958dec932716e42de8a12819b0334703806900ca09d411f89931329378e36881fb0789265641a83211329280e41a8321047e280a066c0cd2516378a066d28709be0332703c06900ca09da492c5e7124937b6847849e9bc720d4033806503f6062a6e7c121246d2176430885f0b7621726bbc0672585261e41a806700ca07ec0c9484d930e21344294d4d820235326abc43f07f1353627881a49a9714b48ed4d3583be3c72426c4bd109933ee11f9354942b1b347bb49938b7a264a4ffc5bb13fd16962db8a14819b169403380cd09b24b049ae4885815e01ba41accfb106a213441a8d35110a127a41accfb1a96145c41a4d4b8a26127c69ac8811a57137c685c88100ca102a464c06722320cf446480690042005c09a908d20fa4bd486548e591ca430a67dccfb256a05749584cfb82ba03040ff499f8d9a33ea4c3c4cb098a267a440c9870a2e22024ddc9bb0a2e22ba26bc4d709ba0332680d12d219133ee2f78bb499db3b3c3318f2e99d717642ef82ef2af90bb6176910099cb0fb48184ce384423f4a66fc13f216d2f7e196877725da2034110856326052e56a598bdf097a2f5a5becb7d16e614845ca4cdb8d6a1abc31b47078e0e4b6a626c2eb0585310e04980d0967f310c59f8c4c8f831f0482480e720811f0606c80db22dd1da63b482a0801b01041e689912b2a0f8a004c7c1001a002266bd3ed1b95113622683fc8cbf1a4425991190cbe199c54b4cc78bde1caa54bd3ab2a2113262648a969977018c22692ae99331a9c334847388ea11ca64bced508de4eba239c473006532162888dde98f7335c6bb838d1a6131ce01e8ef298bf110c318845e98ab042c8194c458ade1af480b4593a06622542c9483d8ade20f2612c1f901e9303628b8e089817302c0e381cf215d302e7f090aa980f301c0e781c903aa4352603cc07038e07448594c07a15a42a25fdc7b90bb50ade15b8ffc92370e1c48d4bef8ffe497c1b54beb897a53aa4b2c0e712c92f968ef94e6972702549b041bb811632ea0d3c1a703762cd259fcc5f0a423112595ce1d1cb92c868d991b927691d5614c875494c3344c523812314c12b6623a8130954f39ec74085b71ce129665f78bf50b6e2faa4e0d1ef20e1267604682cf256d243673a8e7e92131b34320843501da222a47fcce326fd224632d86650b59222e21a8f25086120f611d8ad88f0f1acc35c84df299e40442ac477f884616a2389c57d043d15763bf83ae86f70c641bd44f58a22314a23fc1e3033a0dca1bdc6b31eed0dce1c6878724250d064318cfa85032e542638b6e8273147489140ad815a04e46eb40ad8272) (ReplayFast.packedGroup 6 0x36a476a8ef11e16141a374c2630d1e384c0158e71185a2d5c2bb947482eb14cc2de8b5329c60cf40ba86e91b263b5469246e99f2e14cc2de94e30dd2047440a481f8a22346a40ac4c50b7a316c91b8d068dd31ba429985bd1f2e145c55146e982ea2d4c7cb82630d1e14cc2de8e131b523b547788f0b1cb505d65a985330b7a05d46c98e7115623ebc2de8f9b156105d629985bd16a63e5c40a8beb0a662d4c7cb85bd102a538c542851725722a8c40f8821023a077c37487a30b664c641d781750452089c16992c8902b39c440a4f9784c61a3c29985bd00560bd45bc8f97160252bc54a4f979f8a14cc2de8f97098a291a7cbcfc50a6616f47cb8a469f8b0bd45a985330d2a3b549bb4faf899637427cdd4e31ba2048434c85b3246a20642c2864725e13e5e62d8b6a9ea71ddc19692ed0b062032542ca851aa6316e23281210cee4ae440c87d118b616ca72fcf531cbd3e1e22a8f6385d203427a9c5131bf93cde28b8c3c96a72d4c29985bd0a2a145c6f54d259ba231245588dc51a212ab65568c3c98b716142424b538a6616f45c8851316d52ab62898c5a8a6736442dd85331a4a2d4a299caad0a662d4a796c9151fa2054432f4b538b762e5c5a98aad955a29fc792c4d10d2200ac13194af280a366c2bc85752a964eb4019903f00f60ba4204805b04e53c7e29691a69e1743e4ae04ef18b5e114c3844aad955a36465cd85171be92ab62dd8aad1b222e5a6d4c39d061e07a26c8c5bb1a4b145c6f84c4783fa0c7c1e04aad8d1e29fc01582f51a4a36447158263295e3b543398d0f152a2ab46d48c469a4b0bd4778802b0d1e098ca578a950cee34947858517186d3c2e77986770a2e2a74aa98d029de7131425e8a9c9a4b2d9457d8a4118cf37145964ac998ce37e45648dc51a493bc617a8a7f1daa14cc5a94ed58d1e098c70981fb005652bca0284df0106198c32e864f04ea2d3c0ca4eb996ea145c6e54eb38a2e143c5bf42f585ea5732758c51715f539c6a5782630d1e00ac26f808309fa09d47098945045e40cc0ca91cb05ce0ba47f44e138676551a6e7d2ed1f364c2a679c38f19e536a66e28dca9b03144c6f84d3d8a262a7269ac5131a0533ce91488210f4646ec64fc62f07590bd61d182f51b352a561998a09152a3276082836e9717434ca934b5b84b608c413a4b57847a384a591c95d152d2b7628f84c10dd92a564a2928094ff56f4538cb8b0a2e3792532cda50a263622505ca13287111be2378a0a90c307f47f1484d820e04c241ac85f109914ce28b8532904b2d6440ac5171b1107ae1cb904b0a3a20b41ca929b29361e240f581a323411f7609e87219ce22d6a36dd24d0401149619092ca827b209409e87210a4a218425c8507226e20d47a6452589722d2c29284cb0db628da390ca3d0fb604f44128721102a1f72430c85f10c1205691488190f1246a413d92e7032e0cc440b87790cf20e5c1ad824b1f2e14648db8a710a0e141423186590cc63fcc2d885650ace36cc2f18fee8fbb209409e87db147a1c8428b8cee8e4348a440c8b23072e46ec2fb937d0f122b7497391a904fa065c13d8b571fda141a36dc1fb1e990dce1c1941883d307ec1e0413d90c6209409e81e9147a0dcca97892d1b1e34f4295815d090e1b6c29281e30a2e3602292d40f16950dce4318e7b14ca2a5453f853f09721c841988679075e0e54a6391bd06e615743ce85b9089e124440a819d0f1214948d487dd248a4a9254aca6514e3145c6c14a6589722d2c5a98b37099612f436d872183b63d3236dc3310cf20ebc8de855d0f3a16e43c4872083d304f45858c9b097a327464f413d90c61f6c33c813d0d3220643c481e902ba299453892e70db61f9a538ccdd16464efc6794a6596ba351c9c28da883d31f6c33c813d0d3220643c48863074213bc532820314e2443c0f492e6827b1f6c431813d02ba28f491488190f1239ec9738a950db7289c0da86da952b2cdc53fc5171a6d04f633c886314ca48a440c88170f121de4538833125ce0d7453f8a27027a06d451b4a7f832e2cdc53f819d240234ea09eca2703be04f45a54a7199ba2c8c9e38a7094cb2d746a38d3515291f6e5858517193504f619891b31f2e2c8481690230db6206422781cd1fd6299409e87890a1e1f6caa046db866246cc7cb8b21205a408c40c8821089e1e243d191a92a824c2c16786da817b143c05e4dc183b637026e2c4cb1b9d370628c938a9b4f09f49c344678a42119c6d34daf827e148482e4da7a386160ca4d46db81c61b6a6cac3152ad24d22462c6d11189362e1cb83310ce61a6491a90ff1032205c09087890ef2120c3909388904b141c4128dc51b5e37046538cf91b1619fc1cb8da70f1e36526d3c8330d824dfc7c485f71b6e1dfc6de4d95872e19fc97391a9032e09ec2898da724023fb46ca8dbd08ca3e242b38ff31059209629988251943145c9bb4c9d897232842578c9c9d0b15d45174e81904a360a73fc517161539ee41d8cee9ceb0e5c1988673164246cc9e08819102e20847cb81cd0f121de43d1844f23520d6c98580e310391f3e2fb877e8a0f141c3e74e718a2e362a685cd0b1695187630d861d01a1218e1a08c8706823f2c66e434186820e344318ca89cb714446ce4c9f8a22327a0f4c1b503d1390e06182049c8303847424e1d818a07fa703c95d06dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13365118fd301790f5ead78deb099a2a8a1dcc6910cda00ac352856f0bca4d5477d886d2b1a50ec45f8a0307ae33aa120c14f017a19b401583b9048208cc53284d90cbd299605e83b9046609040a7866d0056288c26a865e9447063c05e89ef14ca16ec76a8da287734c0405e85f1029e02f42c794450716063c4f7911909aa12e41dc8a231b4a370ca3d8d9c877302f42c786652476097c0a794450cba19b4015920901a201f413c83b9261d288e2dd934b237636e24f7c691058122fe1208233006515b61f58b22877f0efc2af418f817a063c3668a4b017a063ca0386cd0cda4b2c2a2832126aa394411f8388858315b49f0418f831e02f434a82c090db19b4352856f1ec9078e0f18d668b1b00ac1f489f30b1914ae9e68b6285830fb42018fd329da407c2b8802b0a5652d451184e905820c4235fc5eb087114ae041938286c702a495f9120858313a480f85710cae1974331866d02a243749c141e3a296077c0f18aba841f1afc700418f8c1227bc05e85eb287653b455c818f10da1e14101946100563154ab88105058208ec6878c3724a64364136820f0c7617dc91f8f2322161bb42958a8316f90b0605e85eb287653b455c81052ae216549aa8ded06c6343c1758c3724a609ac16088be98ab02f40c787850406315411f81331a1e1e4c86c8269018653ba687ca370a2e2a2255cc02b1571315605e85eb0b1e51142ca818f1bda097c3c283a2986f400c849816b221527be43680bd0bd600aca1d94ed13de054455cc03313e60fac97049efa9da17aca1d866d0056197a4b1c51913dd21b60c7896286231a441b6854d0745063e34a80bd0bd600ac43684e515720fac1f9943b0066052c3c283110322063c03e8204862302f42f58d0f15720fcc1f5802b287600cc0a5895d139e31549b8831100fa09b413483690c7622042828dd686231a5405e8ab907e617ac01583eb10da13943c28d0f047650ec019814b0c120c440c98e9f186e18ec21a84530c5214ac6eb4d0f817a2ae41f983eb005617aca1d803302961a5443684e50b1e1e1432b94451c26343c03e826b1a6a08140c74d35805618ec4408d1fa2a2375a687c279032630de191820495731a5443680bd0bd6139401591530b1a195c9bc942913e6384c0a582690326064474f843890db02f40a785eb0cda00ac436911925c20fcca1d865e90db02f43c2802b15720fac1f9895d10d92ae60a786910c1202f42f5869522a6163477d86630cca48ec1b682671a8a18ec22a95228c13501c05e42f59d6230da0f2d20b29ed05d691488210f4620643c4838f11c6455c98540bd83ca05d405e8d251c720bd455c8608953b3bccacc8dca8c132a4c3668dab19324b2c2f68545121217dc25c82f708462a7430488f2953b353c2878d5c9483290428b8a9c9a0b50b46a74aaf955e37342628a9e8c134c646e086ec83cb16e40ba80bd0c12349417a81e51572335c6878e0116ce373454f90351a092abe26584bd155d343e54985b90d9a36ac64c92cb0bda151448485f709720bdc21190b914e246ec98c86ed071e077c54a4cd789be485255cc175017a18242688c9894e3145c52146bf8a2e2e9a0f2c5b91c720bd40f246098c1236c405e8e391a7e05d435f883f8972326235fd229102e46dc33986cd1b564b2c2fb82f70d7e492c98c460985ea564a2a2c6cd1b5617b49e989088937482c7b241e59aa2145c5a140bd9e1629c47858d81017a0794a5085451a06343c263851f08ca126c56e4545871e151477e8cd68a5711cc79784232922222a0f2cf0b1b0502f67858e3902ea1a5405e89070a563bc40eecab9098e2a7205ec4871b023c2c71c8175107e347c72e89e913da35946d08de5071e3bc455c902d224646ec0ee81e50c16182405e483f9e1620fca508d831a7a3fac69a4d839c72429241fcf0b1c7205d4778883f1b053bc604183111de1360678582f51b013e5e28a8b669ea7398428a8ba69e1716e417a8f0b1e4b2e3428b8de69e1716e417a85150a262d9a778c691029e13641d18c4b09653b562898d848937166c24d4e599bb214445b24e39a96a05d26c0cd811cb12cae5958e389ce31b3c6608638843b08742ee4b2996520dba463ca5d044e231a72dd4b91bc9328635c903c96530ccc0aa8105069d2c9e2f68908952b2c9c2908b2885eb1a3c0ba802b04c6328486f82f506422a5471a827109fa01342bc8248993300ac64c4a578996295a64cc6cd193136ae36685ed0c6d36a636692ca9b2714f42af4d258632331a68dc08101a132860ba82f504c61a3c01583211c6a474427e804d1a36349465095b3297a0922692c32109fa474402682630d1e00ac70995cd00fa15dc1ce935901a1346e02682630d1e52bc0418a950492328601683392a4d2d4e131868f0a6753d4a3341758a6605d42dc85bd1bfa16e42de8a8482eb05d42998b530b7a3c946c486951941316e2de8c5b199f37ac28a8b6a98b716f45c8c5130a2e2e42616c517148d05d629985b90b7a05d45d185171bf92a1628b8ba2902b119425e92b91ea62062374cccf01a105d60ba85330b7a1ba47cb802b0d1e098ca578a951e6d1ba637481751f2e098c34785330b7a3cdc33783331ade0dac1b7957125d20554011802d020a15d453b88150a2e341a40acdab0a2e2f6413e8e028dd305d4131868f16a614cc34a8e130dd2) (ReplayFast.packedGroup 6 0x12be28a84af0b0612e40c78c99044e2f5a2c1c679288206fc5138df928022f72257cbc3044e353a23ed4b5177632bc6448cb31972089ca8d8c76844704f4a5a80bd0a2e144c257822315d62c145778a6515f1088e09e80bd08fa088c91944af8d2a12e426584ae84470cac33c85170b2e510434c847b118e206440b8821101a020cab091b70ef21e8c2c1822288fb145c58a8b19163e2b6c339847c895f12bc64c9301124512be25c84bd098e32645b9440d897210320c7cc9914fd04f609e84af031d20ee1988852827b12bc09e883b0a8a20d241dc0bd0d37240c11b8319231504f6257818f027a349441a45259f2e379a09ec835027a12bc41f818f8d362a4a09ec0bd106a12bc09e8aff031e2ecc5fe8c0913e61b342928c16827b12bc09e8a93095e1a6e5aa85bb0d3504f641a86cd14e204f45e28cef1b0e27cc2928d36827b29c433c80bd0d2a04f441d94410d32206423d8bde953f308c2898c26952736142dd8d8894e302f43ed49e79c8a146c715422384462e7a471cb9f165a0e5c8dd485f8ce61b02257c9e71436279c20884af178a308c05e8c9b152608849f98d8714e23632257c4af13ce08fc54944af93ce1a5405e88e30972217c28b8507095e342a471c8e30a2e2c2c9198221049d2a4e12789e695231dd43bc9202951f31049198cb8950b32b428a8b0c9507145ca064a718eea4b645268cee94df145ca0f460787262c84303882894cb2c842fb8daa8c3302f430c422386562dd4572889b1682088c5908a271dea5344901844f01c6148c93749f384fa0e7a303c60713e5288e366863893e746cc41087a31642113c51394d1039a29ba4f7c32b203918661b983a1074e1864a1049e7817a1f42471c51715e11f4634a813c8c130cac11393f51c7e526c85b87750bee146409d8779200e2f92266c185078912162b8848486f70dec860448587d640c213fd4f7026109068c9917c831f30ac2dd8c28817b063c05e84cd04824d5411f827f187a16ec3048c3884ff02f41208efb090a1334265827f0c120fb43e8427f817a090477d9355047e063c26683ed1855090624284cd0482063c05e827f0b76238c4f3833324ea4b746a8927b16ce380481a8dcc93cf501c61c48e384fe121405e84cd0996238c199823f25ba3f4c3e848e384fe16ec26686090a2e2bf213fc48502ba02f413f833324ea08fc7a1920d13ce4b1c35c91bf00b204c40829285288909fe05e818f048213342429407189230ac1f68c7118d22bfc3018a6504fe1fe2242c60911c616ec05e84851df613341f68a2291c702f42428efb031e13341f689f2890b13340c780bd0c1212144f785bb1872238c54f49ef987a238c55144858c1212142dd8a71017a238c05e84cd0c1212142dd8a230a2627bc62c4a23951e30a4471cb57005608fc47149f3805630ac548823f16ae238e7a189e7025627ca266c8e302ba13342dd8241031e02f43048a93155e288c93d85bb2aa62d9a532d03120b6158c8fd4a2382ba2abc54981211b8a16cc1108fd319e9238e47184cd0b7602f45118efb280e0fb46c24a2391c613342dd86091b0a38046fd85fb048202f41f685bb153e36140418dcd15ba53246f349ef87da532a471c4cd0c1202f447189ef07da16eca658a7093df133430485bb132b144c28b8b8c91c716ec5aa44f3899616ca266c0bd099a3bec0c784f307da3622279c241031e13cc25e86ed8a2e2de2279c4cd017a3bec0c784f307da370a279c0bd1df60fb405e93550442063c4718cf6899b13340c786090c3e121419e82411c16380c9cc8dd1098a46ec376838b0a3205740998d13270113362428241031e538c05e81210996133467185b2890b063c30480bd090a37f470584f31b1112160c784850a2e2eba323c6b913291216242818f017a1334279cfd320b60fb42079031080e020c1348acf143a0e2c93144cd831e1a6a242c18f15090ee623985028483090405e89ef099a13cc2dd864684831a5405e89ef07720904266848509e629942658a230fa316ec05e8db9185249d46a08cf319e913ce05e818f090a0ee44f7869109e6187c61e8e0b1c064e641998d6f17b22fbc683827d22c113ce05e818f099a145c5118b58890b02f44f784f30b762a0c24284b909963d1c6c24485950613cc2dd84cd017a27bc242864794463612242c0bd13de12145118db8890b0484339922928b216cc40c864704421f442424a83817a27bc1dc84f3099a090434a8a65a68e288e2688f468ceb17cc8f144f3817a0ee4120818f09e612e432f84cb1e8e362232fcc2d154513ce0c780bd13de0ee412084cd14ca19d427982210c3e197c34c85b3103204843bb92ed24f5197e19e865e89e7133405e83b90482063c4f78a65150613cc2658fd31b1113ce33a86991032205c3fb91b7155a382c70193eb284e103c2798a22955b1a6440c87d1024248d43238485890a0f7c8a94a839fa62a42532cdfd1cf22b2c0908673099648dc6944a238e32377a32fcaa315aa2b3c548860309a204cc53090a6899b02f40c789ef099a08fc32f8aad0b7645ca32fc0bd099a08cc1108a23077209044f786910056197c2dd8cd31ea619cc2f88ac3132a05441b6838b14ca16cc8dd81210bf637ea532ca9f0a262aea32fc18f017a0ee412083d7099a08fc11089ef1cbe19d432f8d130b65197e55e85131545)) (q (ReplayFast.packedGroup 6 0xccc347826306de19bc0a894a51289185e5af85111b8d183e30785170a1e2c42307ccab0a222c322c8ccc3286515e620f8dd688eb4cf421e8ea0872b261c23a418f84ba09c413a821f05c60204193413da07e513a034c069027a220c05e83950b7a15e40c789228af31afc2c8860f0dce229c1ca85bd027a2a7434684b900562904265840327aa2d941f385790a2200cc6ec84710c2d191e268883e8c1f229c1ca85bd0c1e229c1ca85bd0c8e37e42fd91bb072e340a323c517173e17ec4714591914e0e542dd85bd1be2229c0c7851708190dfe198837e88eb272c0168474872b1b9c1ca43e9847e0fa41a8834d0256191a1f4c665066a0cdc1f48590920f041c09a4395872a229e034813d110708fc7e947319ada16e46b846079c4e16e47164395872a063c30c86d10c0e186425c88c713de15645b5852d1909181e0c78619072a1b4403486070596380c5b585112366377c40c87310f122f646838a4d1c15181e05e818f0c320e5436880690a2e143c58d8ba9170a46cc398881915ce1e245988a4d175d0e5605e818f29c225441ca869910321e24441818f052a181c28b82cb1c0626d44d989068c0f063c05e8b1b175222a44538607175d0e5605e84b9118e26544f78b6b154637d470581df0a2216e41ca8ddf1bfa1464a0a49ef899630b24caccb5099629aa4a8c18f168a145c6a94883831e02f444185170596380c6a98bd925c6341a441cb1b17522b9c5a292e3166113ce0fd8e0e891b08f40968e2280d301a4279848d0b762bf4429c517187113ce09e91b100d212342de82f4891b01a40c784899e6e2c02206c8530b76560a034c6bf027a02f4244848d0b7616f42798df119620fb47e9903900d2088496d840d246513ce28b8b17172e19e41f68fd32996088444184f31485123635f818f027a02f4a70895116d637f42dc8d9107da40e4a658069091a4b6c2064951831e02f435f94e1027a145c42983ed1fa6532c1108a6109e6291a244c489236204f234bc6d125f912260c780bd091216f43738a5d0d2e4a24491cb150a2e0b2a34bc4890b7a02f43738a5d0d7e04f401584b90d2e2a74201871f0d1a0f9c02780810af200cc23893b30a3214c406882610b5e17dc9e58ac91fbe1dd2373c6bf19ae04f2244c6bf031e04f405e94e109121b9c28b8511091a377c25c88c7107f11b430bc52d2765123628b8cb5177a2a8a244d4e12602240c4918617107e145c65a8e031ba2354c19585671c160e4c246849109123c3a246d1c3091a4172491d4e10d3220644918b6b16362ea45cd8b790656159ca9249238a2e32d44d98e03136a37d46a99401120f181c70549038da207ec0cc48c797d637442658ab090a72e8c2dc8b9a8d7f063c09e88530c3246c435f487b817a33342dc8cd090a718642dd8525932a149241fcb6b097a2de2410c1fb03291b9e05e86e68f6f0e1418a88c48d371a3434d46e796d62c6c4f78a468d7f16f453f469b80563a942bc83e707de00cc0a68b508c332e4466746179bea12f4713460f9be6145c5cc4605832a04140c943538656320a18ed0bd02d23ff2165c0bd196a16f465742c79c222caa161d2ed27e631fa139c87f2301063e08185ef031e0c74518863b014a0b2c82a82c6831f02f413981030bde04f418c8d25207250dc31d84350c2e1a6c0c784b9242a0d8a0c7c13d02060c6431d86170bee4f6c81c8d25017a17bc71a8353058608840c743538f722fc2139c103027a40e40818d25005609cc1a9860f06c50d4e081831904e618ecace86b30c0a240c11b835320d1181608194b504e656743598133017a040c18c863b0bee349410185ef0c32088430288732375186662682708c0b2a3c560887b20e509ce081813d0106557ca5a8d25063217bc05e959d0d6618ec2fb82730442186420584b9031f18140c791ba8c3300ac307d53101a109ce626827284870e1c121460595062a3a2cfc38920ad160e9f68e5a8a3b324428e8e1e86c7334c2dc81dc831f02f43db4103820615140c7420fa8ae10e20c7c20f020604f41b1818f0b0616e46fc84c71cb9160e70084c71cc1063e09e810306c6083c25c94b5017a12bc3f385410b3e063a107c103027a160c1b1820f0b7256f472e459f8b723c922c1d4b5017a160a1b1cfd307da0d8c35f4583895e28fc3f3436380a60d8a0eec90703b914ae190827904ee188417982f11ce10a06333833729c9040e01585ed020636ac3958617082d040e09e8103017a1f9c257852b0cf2160c560859f22ea0a022cfd3c12b89160e25787e72a62165c315815d01060e84ae2828f071a0cc48ad8ffd22fe038499e86ef0df249fc3e692a508c2153c2ae452b817a12bc08187e71bae04f4a988695005628fc25c852b0992102c9048d1a8a57040c3f380bd095e15041c9813d147e54c49808b950a560e84ae2828f0a2e456c13e8de8895f29bc54244978186080223ec44f0c1d040e30c810286a70cd41a94103827a46c408142238a320e52081c0bd296a088c0818bff18822bcc60c8515186a36ac64c85f709722c82081c0bd296a088c23e8887161a2dbc5b28b6915be2ce419583930ace089ca00949b0dce3a5c2cf8e3f216e0be424486050206254223ec0bd296a088c28a847d0cf20cac25793f324661dd425c8779031e32643f38de917ae37bca4d85670c123d2437084971b91) (q (ReplayFast.packedGroup 6 0x249424d4b398706231459c4b638042217434887970da22d8c1db8d5896c721743cb802116c61354a444b638d220ccc94083831216099c1b7485d90ba1e5c11f80211f5a1f7242ec797004221748ff865b0cce0e0c1aa86d10e9e0f2242ec85d061e2d8a42ec38306aa47fc3cb865b0cce1b4401083c50e9f1d3c326479783ce10421b9c6ab244a10e20a0c3830cc20d3c1a680570d5208dc42e832101660dca03ac0750f2e0504059441180421044541c689122114e676b846e882314e420880210d220ccc70d8a0925020e0c337920d04623af4541849b122a27940a7826716fa02445854b7d8d223af454b8a1307ba288425991d507912a0e010869106660e0c906866f1c363af450485e70d76179c5108cf115e62e5229cc411250200841c186bf04c6009c4f289148823104436785ed231200841c194bd06420dcc5be834f0cce196c19b8a830a722e425bec5ed16fa4a4431e4539961a14e2208d18708222e7c92389f6973f008419b865b0cce2a0c24683830af315e41ca43a784ee0bc617883a6882310443ee4b99a3fe09d419a8264972f2c348f98fd4972b0ccc33784ef1e592e465be834f0cce196c90f4b7d8e9e475425a4b758e9e55540a9446f8d4a15d48aa846f00652dbe2f1864096d314b42af4b63a5020e9a594c26316512d765f08bf896ab4afc9754ad5892e0f02551caa315a92d4613585c49633179c6754af3812e10841ca4169a28a05a485d4ae38bce4cdc2bd81f70bbd1ebe3d7859d0b4246323d7d13f0b364522010c021124a20d2295c9e30bb507de177828a8207176c2ee8097085100861c18021020607dca5e91f106a907de08185990041061602c827e8207040c0108383030a56cc7944185830a040c4ed8a8b0f5e00841c1866f06e60c8411f823d04ee1f74504891509fa0d94905827e830b040c01084eb231e4b44295410380420e0c0818b510d9e0e0c1368ae3078648c4a96863a820700842cc802115e61b3c1c183491f1a3a8ca5e81f7030a1d340818a2895e71b3c1c1834f0cb648b458c81fb09ca2bca58cc38316320f125a8c35503063ca2579d23116a12b3e06b926c899b446c81b829b22650d668c190c506b2451a010c021159e13345aa83830d962444a45865b10c243641a64acf80422d5457986d1004213341c186a31222463c96887030cb2196c1a6834f047a08c40988a89020e2b3c93c8fd4959f154c2828ace899b008457984cd16b301a456d4acb95963812579c021171d2b3e5ac8acf15e52d667278e0296ab01a46de4b51aaae0642017c33702b5007e017801f02612d0676f8354804301a4010400581be0b44180876f0dbe491400240218752008259cc33312150aa6154945a96530e0c591c3330d1e2ca258cc34f13e6062a55bc037006a404a551d34b156d2a2613b8ff90785229e05983c28db70f2436d83c290c31b44430485d9d3e3f8c054452196461482376d279074e125c1e4402180421bb4390451f8a3e374c09f8cb68a3f217409f851e90bb145c58e485b994a16dc65146eda31e1bb496888a70c3e4d2c8638a8910b639fc09f885c95132a2464d813f1af91bb69688aa30dda4b4455188a7185a2c6458d813f231e2ebc30f90ef17452c669688517154737447058aa3114e32d409f918f0c3e4e648634ab79b6a370a010c021099a1c8251aca350a2e2ada51aca3516d9147e28b8b7a89e730345d644cd87062314368921d09c23fdc13684f2804328a44ed86cb27f6463c30f84cd0c3e2c640108b59167246645a6851f16b92ce62fc92929633463c58c45219c42398c2908c80964752746498c809633187c28a84cda7361b2c0ae83831222196c8ff834f030a061c0bd83c9221a401486392bf01ba07248268d0d03e5008636583830a761334010834e8a7714ec586c0cf074d142e2858dd69617025c219490b869a0d3c02b91d285031a3414084b3069a0d3c238890a95e737ec2db8df294e324345384ae7a50209b4a444ae383063d1256ec02f02612b6e5d585171c09238e471835495ab36ec6df4acf8a2e2e642db8ba09597145c2878b8295930c347a64ac39bbe14445b549c99392145ca1a40cb81962ce255eceb31cb12aee20f895c8aef3ea42bb89fe957327e489391f6956308841524199869a0d4435c86b3025a10e491e8198955f0e5c9bf4aad8a2e2b8a549c0e508b12a3e28a8dc889eb13d458043e983b64f02121c23f01060fa413c8243017e031c19349cf9346273a525c6cd1495273e4e7823f0cca4c0a37bc6f70ee20c2251dca39097a28ea4cfc6a7133d2a160df9216950713bca724a75879a3efa0f2c1e5026129865308d13154529c630f919694df196c1404a6585ca0992523c5eb237d290e0df87d2944f1a9c6974a0f81b631ca4fec0e718bd14a6220852892f703944bd41f181ca07c23cac0dd0f2924ae242892a924b1a9449249f386c243f21ffc67d07fd120e25e8482922b0ccc48a495588aa25524f7c2f713f92536071894c93a307345074529839a14a24e5caaf19cd26ce9339578932b00ac4e841f1839a07c24a8c25d04e9078658481e1191d248e028843891c7016476f48a7a93e055c19b8f40898b131425e84cb14e9131653984c519f90c5e2fa80a5062d0c2e130830b04e121ae42b94ff072621ac7f58c76907f0f9c1f78a068dcf365c25e8d8c8d7f) (ReplayFast.packedGroup 6 0x1e4413b41dd99a607742db83d6914b16dc569486b86b2142a0f0c8e52a020784887485d86920b723d9c90b1a4e29bc0ab46d380ea1b4c33787b31451215611a88e310aa2d0242cc51710ad215603d8406908f069c467851710d520a64148a8715823c7453642c7858e39142868e5c90730b9419347b38fd601a211ac23510ba01d403b8b41047e03147d980c301e220d433787dd0d9227643d98b6f22411ece31388630fd61d3e55191848d47349c0a9423580ea0e8411a8019004e02fc0ff81310b0d08d611a823f11c6454a11ac235106a1a8c3ee423586e608d225bc6c91b310dce48d823711c63e343308d991dbe014497c423580ea20d425b8553046a0d3c3338337035614145ba83a106e60adc29d4373834e145c42b94ff0a224f3a11ac4b7046a01d47e788350aae276470e83a11d3e0dcc3378e8f2396236211ac4b7106a13ac3ee823f046a0d3432d874e896f20d43d98355069e08c411e8337006612dc7d681570f26107c29d44b78f660d3c19b883509d6054c1a7865b0cce1e4c29d852d096d1ece41a87b31f5a527c03a83a110c61b6468747eb8d4a34ba3d9c07507421f7411f8edf11c650a4a3c898d0ed3187c03486ed919e186e48691848b8b1b247fb45ab90b2143442a45878d3e0244049879310fe24a441c43a7874e375a2bcca490a2a2afa178c2f1230513be27384ef0d1248b21acc9871d760d62290d15f0c22447a28ed50111ca29a228dc87f091b14dc55591a288330c9c98f44118a2e2e0a1c1d42b1bed0d66332836d130d01d603a8359120600821acc35925a20e0c51443a7883e24ec0194383817a0d621b2c90d23310d6603a848d0706461c2bc41af835e16ec2de8e6a85e3146c2904283851614aa03ad4b5070601d443086d100420d647ac891b14120d541a79187047a196c09e8987122202a41d3836507ce107c219840f08320a0c1c58069121a2b2c17887fb106242d465f86c086cb199432d85ab0b8a54b413383c285072184368828307850d661ac92d10dda0d2411f823704620e0c03a86d116aa0e9c148890b0b0e0e741b285611eae0edc81f8d9b017a14721b2c38306b22454013807510c21b4437683491216161c1ce80d1021656e401092d1047e08c41d3823705222d5411e82210cde1344594920b017a104452c827f06ca186c21988a715b60bdc46286cb108e56ea30dc90d0c3e1b44228855f076e39da2c3c3c304ce0da21acc0750dda08c48c3823f00420d643f783830da209b41e18269046e2d544308a77161a202c49285af00d214721d3c92500e90d6603a83830da20d641d383c28a3b147452c43598042102c376823d00ea08fc1ac802109a21fbc34981310cde161c492920b0c3e24343d994f68b0f249403443598dda08f403a813107060d244859279004213448c3823f0fde099c18782f7046e08841c188610da20f142a980d122a2101c2d783df0c3601a45658abd0c1e56ec2c383590fd61da45ae46ed804219bc8ff86650cb6198413f807b030a101c010453ba69e145c47b42f1a9b651242e3413d89a229ba03ad4b500ea2824178802107060d3c32d8911027a08dc452823d130e13a429d42f1870604f41188237047a01d4504834f114a261c19b8a6f0cb62444332866713ce29dc58682f10b8a391c376850a93cf24444f3850a8ddb040c35886ec93cf2b544f38adc95ab0c3c56a4add851614ac3588cc1078a0c7c8f985271dd212da4f3c5b10ffe0db203ad4b500e91e5e27485370f2d14ee1f384028843271454b44118d4a24347c240b38af6040c8f5862680eb04f403a8383122a041c08580b325a22ca411f8a670a750db62108f04816719bc09e823f00ea1a441a4838312160dbc131891504ce0db4134823713ce3a7c059841093cf0e0c48a866f07921aa4208c411093514ee05e853b118901d6a5a8074914f100413b47978b3246523c8c0810c3a515236dc4250f2114ee29d86cb974a145c6ff453b8b6e51fa03ac07507061b6c3658dd72032142a28ec90d1ced05062db85bd174a14447254075827a09b4010840b070601d427486cb028231f429d83c48a371e5c28d85b71c22279a28dc51d1c9a146c71847978f2e16dc59547978a3a39820a0c13d230e1e5c03a84e91222195c8c78945020e042c8848b9723823ef40a0407580ea129409e91870f2e347c4a24075827a0c3c1338237070608fc8c38797128a349c08588a7047a0c7c33784b70a4e01d2462ce531c1101d67c992bf063e0c3c1369109118a01d413f920b0bba1ac493c83c4918b114406848a78d1a16bc25b84550e111e5e09e823d15b916666bd8e6521f6146c71b413d87060d5409e802100f63b7a09ec59904f247fc32d891100420e0c09e84e911c61022285c069145104f6940830f173247fc19b86650cb6199c1c1835527ae04f4208d0191bad050698e850a80431e5c208814100420e0c430885d118a13540fd826d04d60c3c57383551ce6461c7a88d7690bb4364042804b06a91e5e33086a902820e0c8ff834f04da47c4ac24655993636346c3909d19dd0ade15b90bc82830e0c42e8661069a08dc1c1885d0cc20d3411f83830f2e1b4442e8661069a0d3c5aa88a700ea217401087971f5a0504352865d0caa0c3c9d385ab13ed217642e927510ba008434883330f2e2d8c59c836f070623143378263122a)))) (q (q (ReplayFast.packedGroup 6 0x8c411e83450a72102404185c48813040c1ac84088b8b1324330418f9dae0d440c7840886b302c435c81030cde0d64118823d068a14e42748083080d0d6605886b91dae04f4081838706a2101c0c7c07b06b104f628580b106960d1c08186b9237e0e1c35680750cde3b5c2ba818f0b8a102404180811ce6080c313807b1416132409e4627aa760c9a2e2c0b1070e0d2c03a8103068e15d40c786b91dae1ab4337840700f6020c50584e882af483c019410380ea02c41d088350f22218c08181570e8a1c0c1c386ad0d6619bc3e085c52422196c31345c58f823eb438183870d5a01d433784e10b8a189e1a8823d0dc517161c386ad0d661ae433786670cb6199419a885682af040c03a80b110c61e441c387dd047e20a40348dbd154636dc5e78ca719f215a441d410380ea02c44318791106a0e841c386b30d722164081834b046208f40ab92110cae189c30f9535154617148ce909f09024692313c283018602a48e2850682af3eb443183a109c21d140ab90d90d3a030c32b828282af343c43183a1056e54cc0ab8e8302221414283410380ea218c3c883a10e8a02c442c86b30206473a16ec219202e20e43134103906a21647d680750162218c3c883a1070e1ae4270885d25b6056408183510cca0cd41418fcf0eb224a416e8a3682074b6c425804b0205217641a885909c21e4405883870d7201d442e886b86a2199419a8419850654ec20c485da032141a42cc7dd047e2634034872090af33ac141841d08461af242ac50f0a2e2dc23e0c703070e1f02428cfd10469106620c8bfb04dd21361b680328c4f176c3ff862704dd20e62e98259083120a69aa882884b323ec4f18259043d20a63c880b1070e1ecc1a887c18a3a403a3d9c0b1070e1ae403a8665066a0a0c061953b046e2fec1384791906a02c435c85d120561f723a7cfa50865175649485d48d7b3f3c6c945df8aea1af487b85de8e8b187c3a746ed8eda299a371cebd07ea195c1b6451b8742146a369c219202e1a8e2118dd68cc3147c8c0465fa3f21f7232ac627287a09ba313cf130871186e4969180820702140789536816710a405980950205086606780c50a560c9c10c826e8bb3187c03a806907421bb211bc2372a1209c220cc349046e1064179826e8bab3ff488390bd1d3a4112139c8c70b7a2a7209ec3a12a0209cc1d09181119e23a409e85bd187632522e8c6c913b10e9606783a48b8b362432a8bc48b57421484d8fc320fe4264371909e8b0f08fc4c6451d8af60db675d836c89c713a434f4355807239021a6d017019e0a0a1a4c0c3018a189a059c61f085217542e880c7016508de1748326827b04f442841e18cfe1b0482c882e827b322c1cb8c7919c102c609e81e1046e0d24058834d09c2171218bc4e30d4102c609e83490a3a04f41a481e1046e0d547c686611b3202c41ca866f1d1e17d419a866512362bcc99b8317202e08d422a81870306156a18bc13d03c208dc7c686611b320d240588395266e0c5c30e4579807201cc37887450456445c106914f0f72459a2abc61100c9078609e835503c20d247c7851c8a3f069c28b84568a3b01a41d841e186922bcc87081e1072a08c457143b1946a107c44c839481970ec406544b19baa382222bc85729fe0e3c1c98c7686e7020c888883904e90d5609e8349069b375c20f893b07290d2611e9114863b020c271840a846b09e4532827483c31a941aa834d025a199c32d866503c107de2f38f0503ee17620f0c66f15e62c6209ec23503c21fbc1b981e1027a01d41d0866f063a01a44678f6d1d1d0c760f0813d0cde394209ec855047e04f4182cb49050329042de865e82832b4cad48acc827b215411e823f046201d41d0813d02820c1414080690a3e42f2140c23f060a078429f828104da09a48b5913b22fe26648bd42818cde0a043f543059a4e055a140c3490aae0c720a0c1a7119e01a4288851710b24384a7f8359279e0d3c2398fd6827b215411f823d046201d41d081e1046a19bc26887b3050223b418e92db04da09a422b89ad0fd6179c3078abd027a34041a79119096a018c42682830aaa439c1668c0722fe022c0a0843f0f820c1222bc0690c3e186a0d7c1af154d0c7618e918088672b4453d8ad314a63e6456b43a79f9e472c13c43378bce10e20f0c855047a08c40f0834f066e0e9a0f0c85503c208d499d823d02622134085836287af29fc30c85b70a490bc629b82f086c7299c6eb41e1846a1b4c42a823f047a08dc03a820307420f5c0f0887f0a1610cc1b1851908ae020413682690962147425a84c8896313a431d861521c616aa22bc07510aa08dc11f86d307420f5c0f0887f06c6146411e84330a16161c34f823d08ae12c41a7436386c615e234fc4c92301161e03a8855046e08f40f0850b10fe0f5c1d086d3040612e42bc851908ae0d3c2c3886a88af115c0984579905215e222bc457291a236222bc0270646105c30a841d08ad10ce485869f10d507861eb8855046e01d41d0823f0406211c1a4826d04d21a8c21981e106c70d8c514443380ea0e8411a86d30406215411b823f07ae211c118823d069209b4351802b01024b6c27484010c7621741a78131003e284c083861524161e4450384a5263a10ca3c8c45308650d2636c890b06922ad21ebc2350da6215411b850b0bc6457c76b87ff2212) (ReplayFast.packedGroup 6 0xd64101900d1ae6078c883410b81623f441a58073005e1acc35c941d2aba08d2059c0b11fa20d2c0178073070e02cc11a4073805e01d405883a1070e1acc35c89d900e604943958521159201a426888cf02b2042c0a68237056e2d220a6c10b005e01cc09280b10d721cac0a692bf295105361a88b51080d042e0178073024a01d405886b90e5601941c386b30d5a19bc1a3834b1e2652a411b805904ea04c408585a6824b02c435989d9005e049428583870c22457c0818ca122120cd41a8412581621acc4ec802f070e3f4428581038c22457ca9c8ca080e702c435989d9005e01d41c386b90a4201cc0818125027b08fc11e83f507aa2422092c9d90cbd040e058802f0d66276452387dc81674b6ca54407380d2233c1d084ef0c3500c6027941d010900be03a80b107420e1c19e8103006204f40ae8083005e090c3f784df016606540c8876d029a01a430f890d119e402484f90f5006e03ec03986f10e2a04940db84d720a505360588103027a090c26f8083016606443b68195005e00c41c386b30d7215f4118823d1abe0bc40a68111086a3cf42ac841d0a7902ce0588103027a090c0c587ef010600bc03a815d00620e841c386b9067a0d1c1a58059025602a405980690c3e243446790092262414c2bc829b053a459ca9e9176816702cc0c78219202e189c12c826f0f723ef2121c0b1020604f4041802f00620e1c35c831d0a1609741a58231047a0bc412181910eda05340888362848701d40588387020604f4121831d005e020c12e834506961ab428d866084bb01d40588387005e040c09e8083063a142c01886b90afa016409580b3031e1b4a017c103027a020c017819989be102a0c5c4df0d664c22017c0b10d66276428580b10d720e1c01786a30bbd00be0818075027a02c40418031070e0dcc88882750186472c076825d260206641a8802f0315066635c812b0c7e10d209ec10300ea0e8409e87ef03321da40cc807501621acc0818031027a08dc3f7866f19f609841a5851f08060b743598b890692147c1d086ad0d7253344d68fcf145618842d5853b230205bc7fe42f19406063c1a642618206066403a80b10d6600c409e8237070e15f47e883d7074e15820ccc07501621acc0818031027a08dc3f78387033209841a5823f0e3e0c12130c7ef00d2233c1d0827504f209843ff832723963e9438f843302b21b620ccc13d00ea02c43598103006208dc3f786b90cde3b5c67d8199069608c411e834508de0c1211bc08108022e220ccc57501621ae476b813d020600c403a83a1081215d435c8ed7070e1ab435980750cde0d1c02c8fd1026214e4085901903ee107435e828b0bb6169c6bb413d81621acc09e87030331077635991cf13b20d2c7e883d6827b142c11b8075074233ec1ac813d23020774514413d827a040c67d82370062100428d84e8827b01d4058823702060d6401883a106963f4480c82f107ae04f4264848c827b040c018823701620d2c7e883d700b204c40858105068e0e1c35c80750832020488c813c8833433420c43d7880208d2178c0b1020633ec0188059203204c4082834b068e01d41c3823706b2080c1d086b90db20204200813d22320bc211bc50b016208dc03a83a10d7219bc1eb8231047a0d1429c84e287af01d40588031046e0f5c2ba86b91dae040c1d0840986a2199c32d924f107d0f5e2ba86b91dae0e84356866f068e01647e88a0b09c508de03a851e8063040c05886b30d7246fc01887ef033327641eb413d80ea10241a88fd1046d00c609e85d901621ae41c3943d0162040c35c8199069600c42e284df1e9e357c21c45c580ea02c435c91bf03320d2c18280b1020600c40cc86b30d7210e46af94cc8807134416e4199827a15f405886b9070e50f40588347027a00c408183870332214209ec0b10d720e1ca1e80b102061ae48df8075027a100c018413d80ea02c409e838702061ae4018834b287a01a446783a129aa09d413c82610ffe47341938ec929961b643a7413d81621ae41c3943d01621ae40818031027a46fc03a8403a9aa5324182c51f05bb05641d082b7060904f62ba86b9070e1ab403a866f068e0d2c203807b0106020409886270812042c2d38270806301d41d0813d0ed200c420181028063040c058813d006201d41c386ad0b8a13a404182dd068a1986330818b1c86473446c46618d2619bc33086630dda375a330d2590cd1171605886b9237e04f40188387287a146a2bec7b306a1146e03a810309b20d641d08281056e44746eb42818502050216ec0b1070e1ae403a886a806301d408183a10b8a147c16e803101061a7a018c13d05ba1a4c2e280b106960d1c1c386ad0d7201d4337803104063f44a4f84c90832234c28d86630e1a299a16ec5c505ba39cc88c80b102060b740418fd1010201d41c386b9027a0d2c11b840885bb01d405883870d7204f42e2834b05ba007409684190cc6195c80542dd8b8a02c41a58347027a1ae41c380750cc204ac059857d05b919867e881310832041408590cc8b8b02c41a58347027a01d408186b9070e1ab433785c509d21a4c0418031825604b405980310afa0864334901708464782059c0b30831171626c8fd1287a08d2204c6270bb61ffc1384359908e21fa0c7c57d016504f6285813d020602c435c807507420e1c3378359031e)) (q (ReplayFast.packedGroup 6 0x75c3f14075a7b237da039c423055900be77d8068803f007c039868d00ea00bc199826306d6095c00f833300ea1a34131836b25d21afc1a44073803e01cc4ec8687148a1acc017833304c6502c918810502f6549a039c01f00ea19bc01783330d1e098c1b592e9084201cc5ab8e130692095c11884730aed01ce2108075003e00bc347833304c60daca0592e907160bc46b7866f1716549c5919571004a198c2b1857500361ae435985090a0a0afc987840f0a3202a40ff864124d204ac0398d7482571b142fd84f280e72fcc73e8ad117560bfc3a9401f825600bc1a68073005e0ccc0a6812b00ea08f400f407380e60534017833302561a241b7825f00ea3eb42a184031bad04ae03987030cde00bc199868b029a04b45ab831702564fec35086a9030e297c5ad8156825b00bc0968073081205ca0a6c073029a00ba0b9c4e72ae505363458841246104b6017841900e719bc0178d6f066605cc2f68073025a05340c28231047a062c1a6802f06660d3c11e86910bda01d433781e512160dbc3548f5f24820c720c5c5ed0d5a0a6a0c2c02f0d2219bc7a1854306921ab412f827f06210536017833300ea08fc98194ed029a15c4182818a825b00bc03981731ade0d341a8818480e705cc0178d6f05e201cc2a28a2880e705cc0178d6f05e219bc352818f00e608c411e834b1d1e0d8c096812b00560a22096d0190f2d01ce0c7817300ea00bc19982f10cde01cc095812d03ba28d2039c18f05e201ca0c7c173005e35bc1b94173805e0ccc178866f02e609840c78231047e0d1c51a418f831e00bc130869102e619bc2a183490d721ab412f827f05220c4618881e4852309840c7802f0d220d2412f82f1066601d451a90e307463d7c082892a84ff0d64017426185e205cc0c7827f047e08f41a58a3507621b2c1c1826124d109fe0c781730c3e00bc1998d6f05e201d42a186b904fe108420f8337025604b41a280330522095c4688a2d12b2260c51292e5143d0cde1c192690d960984188c05912450986130842484ff00bc0c782f102e635bc19980751106108420f827f025604b4188889900650c4612d8573067a087c137925f07e909fe54584eb14e109860988ad922a2564428c840f0d96145ca178baa831f00bc1788f43047e0fa200fc01f03170c4409841738bce01d40178d6f06660bc4337817304c201cc095812d031e2714141836d072a251419b827f031628a213fc5e70d4a1b8c32a426182e6179c352802f066635bc178866f047e161c2b795b707d609fc32c8fd7146905ce0178d6f1e8608c42108261084607dc3318657284a05ca14dc49b05361ae454b803305120f741ec843087d31b2c213851707d22eb2213cdf7084b16dc704442185e228d20abc6b1144210dc0ab44198d161b2434e4409805e0ccc03a868b27f60c5c359890b2a89100e35991dd074644747af43f59ce60da21b7c02f06660d241b7834b12150a0e12d825f05050fbe25f8df687d32e942db8b9c87cf13442ad4305829e15341ac427f80b219a413f94f70512096c91d8305043e11dc780916887af4d5403443a7807201c21b1c4b9099248546c7435980ea0e8c6d64351847a08c41a8835902610d461b1826706a10dce2f1923114623cac14d83230c290d8e11e82310d4a0ccc03a866f0d2210841b7836b0af6054412b894486b319bc19986a5084215ec03a831086a328c4918434d80ea36b4aa189e4863b099c31c41858666150c7a1866f1e563f4434886a5063a025c2e98a97030a0144a54431d8d66178c21a8f1325950a6e04b80bf11150a26214884c83bb0a6c214831d0cb2564421384250066096c10f828907460da473981dc85370a6c27d434986660dac03a8f43261e0c121a3c41f0afe43421a2c25b04e20cf6a9e930f143a087a188c01b02a20c4219bc25f2a7609c219ac4232b81062e041818b29b90c7664b825b2a06087a182c36f1ce609ba130c3330cde40642118351046207dc33186571e7a3cbc3b6826128890bc605e802e85bb145c6a842b79586145c2878b848433086428b851117a90a6e331942482e7108c11881f716ae0ccc337817308e6052ca228f2f04c326cc24f425d999a16ec6654259a42606448d042438e6216f42dd8d6a846f01a411ac5e300c9086656f850f15c1080e30881e38aea4f5a0c8c27b032e3fb209ec517196d049628c81158bee33b2085c05900a20cda081c63309e502ce8308d148163231c7194073a03228d2018cae90a2e2f6a017c0b100e600c401780b313461e1a059c0b1005e0e1c35986b925963cac191888b08a602cc351932a816702c4039802f0062020c18e850b070e040c118895080e700c401789cf006220d47c787dc806300bc03a80b1070e1acc35c80730166042c01892cb07de0f9c79583230152222c04b8453130e4cac1a88423128a09b408a87ef1bad045679586b30d72114c99585d30846025c2fb83e707de0e8428f8dd70a7e2b2425c84d102b21a4c15b8a07169204548dd85d514fa29b41f48a868063042c0598073005e02c41c386b30d720644a458031027a04920eec41704dd064601780b30fba053611f93030cca0d42092c351066a08d2085c073005e02c41c386b3259652a419192db257e02a400e8234816702c405986b3005e0d2c08581dd00e601d41d08fd107ae08d4965823704d6) (q (ReplayFast.packedGroup 6 0x14dc2cc8364800b09d4368800507921582002c2eb04c60ec413a92d1075207f41db800524a656cc8f88085003606ac2758a8b02e500161d8839d04ea07f406883b705d61a3c11882630b2e4b441d4826f00ae0a541e480df2816277454d8a8b200645c4002914481bf1b44ab88177292a2a2c875909301be047c0ce8a5a80af0ee4124801b00ae06ac2758a8b22ba037a175c27525a20bac36884eb0ac10bae96889f71c6a0ec41ce8275076e07f496882eb13ed0ec65a982750792311c96883bf010a006c0aa836904be09ac0688cc107610efe13a83c925a20efc19089f6877f1b447848c4719820efc1ecc36904de0554016801b04910efe12f80d1076306147ae89f684ab44fc225914681bf45141ce83a906ae0edc8b882d104aa49143b780df24a656cc41140dfa28a45c4168900304de037c180829521ee4dac8924275a5a213b4a3581332126091605e8b2480f308ec7e985f3062a09146ca836f04de09d403c4245a052096c12f82930cda1a942b7883d048a15b21b7c69106dd0d8e228855e8507317406842438676090a03cc079077d087e33685f10d221b442b7886d06c60a0c28e83b1117e0ce41ac821f1a5609bc1b88fcd03190f2696884ea841f17c41f6820e877f121401943b980a648f21d8c51d006622fc1f9898c874715bc76742c18d160b021cac04d0302381a1c5c3eb07e625721b9c5e30c2a18da13fc27f155a2f5a1a9c5e306421b44623835286df0cecaa440f58bc6034430a93dd0439028e35886b9079101de03b80a301e90db6124827086c7179c1afc0c5083a222a1acc6a50672096c10b912f0e250d163538263068a55c4533868b0cd60d46331866717150d16131940b06d24904448431d98de16dc63542f1a6b6101a175c5ed01a242c444542cb8aea0b2a098c1311e850b76131940a85971a3c15cc2630c3a16b213fc5131fe909d619c8faa848711c44ab422f84c6437c6bf895d048608ba12cd52905d60daa121c151281508de18a83850bea218436884d11e120f242ac839d0a6228644578434846300b419c825b2a4d080e9a6933c83c715d430e93d6834f442413a417ba62641da09cc80b11f23ef2059c01f016605ec09c86790b021f4411885bd00d2069c0f18575046e090c12c82030a223952101c5bd0a22080c70b82f11bbd09662de881e848715d47678a2f0bee09ec12191a103d61e2c1928fb51c15090e6998393289646ec53c869b04fd08de6748d790a220e5c6b08ecf145e17dc13d93b083c708c40d380b302f604e42dc85bd00d216041218d29063a09643c583251f6a37f2059c139046201a40f186110aea457c096863b1d9e09ec17b80b31ab5078e11885810fa201a40d3817b027216e40f1823705720b2c16e8e4d08fe398216ec5b90a22150471d42cb9a2e143469042b9993212e426f9289147e233211bc5b90a4a02941a741e38b720b7209cc5b90b7a04e41a841a782f604e419586790b021f442de823100d2069c0f1840d175e2cc45a2857503d62e14101846716f1080e2dc8e75097216f4243869b0c12298439141eb84b20d1476741e38b7216f42e181e3046e07ac308915f040618ec13d82f7287e418459a8a95253507ae5d38b81165e2d0c0f58b8c846f16e464c812d09722e9c5978d8b16cd078e2dc84231c5e2e9c5a18b67147e120c26384b916ee44dc5c641398b021f442dc85bd046204e40f1887b192a3364641838f108a29ac34d8cbd05e20b2a0f1c2310b7a16e409c8069046e108c2c8812d03c508de2dc80691c5e078e28b8cb0827301a45848b07163e2c6c58b86110aea04b41018ecf16262c3c58884c1027105ee11885bd0b720d4415c806902f613d4034817b0b7208dc1ac835f0c22457c0f1863b04f62cfc17b9061253630521afc51118a10d66a4b8c1c846f16e40348c99046e04b425c85f718da2c8460f417b8b7216f4211835929be30840bd8c710b520d163c785f706890d662118e2f10a50d460348c05180618442ba812d1d9e510a15cc06915de2c045768aeb15fa080c1c6812d160a2bd477e8af882f73084609825902f6484a092d3b5024a3bd2052c9a30d9a179c2118351086a029415c83538c2a18f2118c01f04610c762de85b9063908c62de80690462160471a87d118b60e1414a85e70d4a0ea429f86d112061aec0998a611d960c5475f80e70612275c230431d9c9214445d14231846216f4143d4b50c3109ce9f98bb2846316043e88903046224fc03485bd0b020d3c4d68c7104e60c72118c5810fa2240c2dc85bd046252d415b423180d20d3c4d6842314c209cc118828712c616a21a8c5f50846289c3278ecf1e6218521a7c423164d0d36755937d06363bdc30981fd10150d261968352868f46dc3bc83fe868b20cc9da433d8bc6414219bc32b242e0d7c08c959e84bb02f412e431d97ee500466c431794ae308a067c5e5019d0c4636883be860b1a9467542f18cee2052156c2e108f90a6e2f48ed0819f033c6224291838e3a9a13fcd11097a341a130c7891d31095e7fd83f8847f01fc612423d93260ee2118ce2d1a5218d463441e58d22352c88e8f1e826f04dc0ca41dd864228520c7d4f70b2506362af84a10ac1033606691a8831704640c6418588aa3d5a0bdc19d18a505ce8ae882282af108c767901708aa0a1a0a6c6cd26cd04b62f185568257) (ReplayFast.packedGroup 6 0x29e6eb86a70486029c7728230814f08c412c8a7f0c324b4411c91791bae24ec96887e72ae6007c120868b2b8a107c05382210b6e373c29282f705ba098c27e911d072a0d12053d17925a221ccae287e7003e09046eb822f13f23a640cb827b1fda2e3c2fd827d014e09fa117c78f0f1220cc3ce94f1075a149417b91d0814f45e46eb893b0d161a7435892d10fce090c1648711014e0bdc94c867b0cfa1494141933b09b608ba11cd1791bae24ec30c866706520cec55d83352b8a21ccae08b8f081e106c2fd856724c61c9c292827d04c6224413f862504720c2a12cc61909f20964332838b206109666eb86a7048617c48bc82c10a4a17f433d943b003e09047c587e70d16571443992bb2532088417b82ff26aa09fc12c87108513007c12042438d6602f412142838506144c28b8b7285072a3c5af4243a7f628a208bce1d1f9e310c7748116846f08ecac6865726aa1a74285421f8cda17cc35d821d8cba56320feca5d01662c920fbced70c3907a630f82f30f7214aa0f2d39d185d064e0c38e18831b55bc6044151863a31920a7c331181d03d607a826b0f5d03d62cd9004814718b422d409589e214da03ccd2b00ee1b6c6eb4077803e1a940a78095005600147d6807706420c7c9388d2b0a6203d403c83e713ed01e60a786a500ee0ecc0a44077803e1a9404a802b000a028c03b940700f2087a03bc0a3003e0254352802b000a3eb403b838510c203d411b89f681eb1a440a84077803e1a9404a802b000a1a4403b80f502a315d415c40f58da2053c1ce80950056007c3528005014601dc0688fad18ba27da03bc01f012a1a94015800502661a44368886103fa1adc2af818d0a5a0d640d6824300ed028e1a6801f012a1a9401580050266053c0f281ad04861a441ce86d101ea21840fe86b7031a0d6403bc077051102560a7839d0f6e07ec0a8809701460c8404a85e7043902560648097012a0e6a051c0c9012e025405195c7043905460fd87b7029e0e7436881510326028c10e85610abe135422a853d110201f41a78edb21ee09e20c9c14f1a5605440fd87b7073a1b442f38193043905460fd86d10ac2157c26a845109fd053e3688f09029e05446f181fb03d21ae4187802b1a56064c1b1821c832711542af4151803e1a940028029004e025c0aa944503ed053e3488193029e312c326414f8da24384141814f07861074695414f82a2053c0c986d1188e3c248708283077a0b5c12f837106720bac17893d505110bc612f814f188e5362175cc47029e43841418193077a0b5c12f84d129b10b5e20e8ee883271b448708283188e1a941e283c10d721adc18780d108a20c420a7c14f03f613544b4819285071a447d686d11e12311c1a982d70cce194c3328339060a1794660830f2a721784141861d13ed0b5e3688f0906a61a44623836b04be1ffc06883f705ae33041af42d784c63eb4135871f13ed0b2e90c91f684eb19fc1ad94f9244509be13e876723ed096e5a685171af9094e3d1877d0f1e2ae2124cab700dd09165998b7b17621b0c5a342178cd2085c0898a02841f018c0478445256d04c60988e1883b302f405941a78426007c124413d827a2c720abc5e702ad033e1fb80cf21ed05ce1138ee682931b443ab4141887a204a097c71d24ee126422588892619047e01d806f10120374882410380ba018c7ff4081a77a04bc4ae8c9c80cf07544f54005800a019c03dd039041d019e05e92d109d62a2c0998b2521250016099807b000a09bc081811f073a02040688067076e0c549688eed017a0bdc04080d1087601ac1ab8b251d8641f499a90912026037c10580db0282165c34782cb2afa511c84690811102094c40e95130a4642520a0d07d0282424c2ad89cb11021eba0a0c401211642342c285a11cd1019e21d853f25a202f41d48b2520fa420c84882d101ce019c14a83010ee61f3449a4067a1064244073907d073a0ea41ab92db202609c413a90f70412420403381490ea901ee08f810304de1b4400292d107523c2403d824506d255c40b981d880f701ec3688f0906d20554016836c823f09bc0818141034e34ac1d983b7062a0e7496880bd08762c94761907d1f82424483980df04b624145089475023d096e761957106ce055469390652afa41ec04581c7210200e416b896e834f040c13b4141a5a20ea41b495710282069c12281d986ae41f48449065078e42020a0c6d11e120f62081c26f000a04cc12f825b0a7e4b441d48103010209ac068843b03b209d459294b5028109d6841909101ce18cc49a87cb0ee20c24183829514ee42020ecc10304d609a436892d11e12330405e92db0e562c9480987ff210642444f7863317e9047e5928acd154a29ec5638a6315661194196864923ed040e08f826304b64b4405e8102828329742de8a60820747240818321076e1e4c0a04103964a42440818d2505e209e2081cb250206420a08fc1d9017a1b44784826304be4b445929093139609d419082671c6641ec2db811f07de38a213ad0930da24b4466090830dd21cac84881851c6618c484b41d9817a4b445928fc103b2099c83d80390a7e34ac848843b1cdd076602e90890da23c24623825f0a7e0f0484180d10aa6424421d87ff212a42040ec808d264109be9688231817a28a20b9ce152a71047ead28a5281bf19641a840578c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4027913907820b4c0a39145094e44fc85d80090327057c83e801f0212064a0a3c1311fca03c489c83ab05a6072c07590370112121c0019143017e15440a3815d02da059c83e90bb0e9244fc4ae80630796095a0a3c089159e25c44af823f108504c60e580eb206e0224243914301a6017401a8197228a15440b8813112f21bbc37a871d0f761cfc1c88fc7028e0baa075d14301d203b40758fe52272440c1d581cb032e1d448a2419785ae44fa098c55102e24a7c4bc4003850e000c8a29143026244f40cb84c3227d065e098913d017e0314061827f2206245c89c82891fca450c87288a10dde1be414a829d05321e943e6911b2266323478b91490b86175c4b69140826302fc06280c304fe440c48b913905123f948a1813121ca228437c8295053a0a643e6911b2266323478b91490bae065c185c43d228104c605f80c50262030c13f9103122e0a247f28003228a450c7998f3502ba05a40b7907d004a041425584a9198a2d3c178427f85123f9401a8003228a04c48a1855112f21bc437c92cd0f9a450c0698eff013a116483e843d04fd0906120907c851344fc8a1843f01de440c074903700064514098897b0f8e1f149568f39259a3bfc83e8283000e0fe42438179892a42ec0bc8024850703a481b80ef22063bfc83e80d3013a0a0c0d984f1033f266c86d40038262450c069913f051240dc18580f101de44e48818003227a01043198ff10f8e1f149568f39259a43cc14184871309000e18580f122720a2481b9143227e10fc069800322364b540cf870480070c2c1449037227e04c47998f35062203bc8819143087e034ca4894bf0a7e13c422c87c524fa3ce4966828318223bfc001914120fa14041208187004a436c60581a48623100402784a5094219a42c48ebc86170a2481b913f1fca450c21f80d3061641da187c48721e50c2e01a86f10df24b343e6809d0603145422c42f1a272446c164931325a9016681b8fe5228610fc06980590f8e11642a791428507034c77f809d18220a0a144c13101d203ac7f2910303d64cfc8a1913f087e034c37c87cd0512116a16bc487094e1e5485d428981da44e4319914283d7440c0f58fe4850f0b5c81b40a38886028a098d143018a030c8a384410262152c88180ef115e03cc7f290372272065e8a180d313be41da0bdc17b100904c68a3913f05ae40dc098910301de0a1a098c08900c6450c22080d30602065c8a1844102623f940789139059e44cc14487c70f8a4ab479c92cd05e245041e889370f32104c24c90db09e20c1692e90ba85e34b5488d8213131104c68a1844101a6275402cc03500d6076c8a180bf1e663cd495686df21ca25e40ae900102d604548a2907d020a00942438691094643cc6ab913d079601645a78130832f4524178913901e23f94079910300c6450c182830f10221f1c3e186df06161f64872860b0a520574800816b090e065a187c2f1227203cc88180f11fca450c22080d30bfe2754185d2ad0dbe11344bb90e5090e42ec0ae816b032d0c16881808922861104069830193a24b3a178c08900c6450c22080d305aa27f43e187bb0376075c175d0db05bb1db485d42d781da03a413b42c99fca0e9c88d42c18dbe41da15cc2af20dd0a268a180d308b10a1e7f28035228611047374283a0fa09fe120914084b3436c4a390ba8487060485d42418366436c083931483d70574800816b094e065e012907c8323129c85d4115a2063f94800816b0e9241f2067c4230bce0e5c08a85f719da177428c827b24464c148d440ad8846033a053c27d0bf60de4393878f0c8620cc7c44073865a0e3c33d86030ad2444c393882d0f1220344fc846306e90056053807314fe02cc51480150bee02b430c819100da09fa0c8c0a700e629fc0598a29015a18642f68dd70d4e3dec00a85f722f212bc0cb87e7072606440928b8f19420bdc1d6879d0f122934ae24197850e02b600a85f722f2375c2fe85fb0a4a1dfc5c740159bae1a9c053807314fe02cc51480150fce12bc8bc81eb171e169413f95c50cfe0e5c6d3401580e629fc0f58b8f0ace45e405384af276a20b441781910f1209fc1218387015a0904ae28283065652acaa081970029090e8bc80a7095e4ed40c8827f0cfe01cc53f81eb171e0e4c9c3827b003e090471f929904420bdc38841eb814e45e46eb84af022a57120c8c82d0eee01cc53f80a7095e4fd414441158cfe0e5c360882d0f1246a40c892e680e7029c25791790cfe375c35381eb00e628a42d2827f2b8a0e5c08a86c1105a1e248d492e7149a09ec0cb8fed171d04560f58dd722f217dc1d18b8f0bf623bc30c4073a2f2029c2578073072e5712039c1eb1bae1a9c08a86190d9e415c1eb807300d1045605384af22f219fc6eb824324463e243608519022a2e3a121c0a7095e20b43bb801f048208e69f9823784420f5a0f5d179014e12bc6eb87e7046e28a4034856f03d6571211bc7e704721acc00f8237071108e605384af003e09048bc8dd70d4e3b9430c82390a4a17f471f82211fa620d211cc5f122f2029c2578a1b23f209fc110823185fe50c200ac0a7095e1a146eb84630c8a11a42358f3d0a122e3c20785c70ff21ff419287830f461e3c05384af0656375c27883850fce57141c693f32426485c9b18061075e08a41128015124108be24288bf1255) (ReplayFast.packedGroup 6 0x49dc8a390f30932121c03fc9a9217501f645b913e8097008c881802b0096014481b826d223601f43d58047079a44fa03ec0db0dfe1f1c180930680a3110c22091491376451a025c01f206e010406d802322060574000913904e218cc02590db0262116c3e292cd013e0a5414c820103fe44cc36881a726e23ddc530907c809718cc06d802322060574000804b12ca118422d91410a7e11048a384971431012e3e292cd260e06dc01fc13320f9008e0ae800100463f9401f90bb02ce057c8a2907d00ce012c89f913d22860f3400f80e5120e436c0808051206e06cc3d6850f0521014601f90bb02ba057c83e80231fca012c8a1913f003e241c86d843f0392017c028803f217605740118fe50002059c8a28067227a450c89f83cd01ca10fc136911b008e1eac3e3854f08b10146045913904e218cc9c682d3059e44ec15c9132807f057402880231fca00fc03e9142807f0574028810d00463f948a2816d007e41f203ec0e52ae2121c0008067128644fc89e914704aa43cc2a591c680a3008c7f2815d0002436c028907d036203ec0b6914500ce44f403f80270036450c89f80e5079a020403e8058810344fc031843f00023a0c05e80811102005c89d8e3d2265020689f91490f5e3e8431687f080b3000403f913f00c6450c21f80e5022200b4033913d21b641f407d81b1038e022c7998f35228e152c02c9037010244ec0ac8eb7014244e41388633271a0b3c16a913322920abc55040a18002006c042801f00ce44f483e826d223616147e98a5c8103022c9908e3d227244cc17182ab051501fe0008067227a436c83e81b12652451c8a1825501ca152c02c90370092055403ec19b0029019e200804f1afe09b4a6c405180463f940ae8105007f007cab6403b803e04ca011c06b03b605c48a281eb04aa44fc0b5907d2002041406e815d02aa121c00f8e19227a00ec6968ed2800702241458989052a452404d82e12555000605f80030cb605ec8818001206e03a47f2802302ba05ac08a907d066601440404023800240dc0748fe500ba03b489c8023228e05ec88181cd2286152c03384410006034c99f86ef0dea1be439f87cd1f7207cc40890db05f606ea000c023228e05ec88191430a961104069808908b21f143e187c9259a1cfc03e81f1013a000401f803513a2446c7f2826d22720be4050407d80fa41f40bd910300ce06cc0cf407da286008c8a3817b2206152c22080d3007a06f480d809c80cf008c00186670a0a1d640014059a0364c1a011c0032286034c033817b2206086c02c913d00463f940cb811f00761bbc37886f504a24b3439f807f21b601f498389c703de40dc29f80ed28be44e427883ab034a44ec080821680fb01f4143407f80b244f40bd8023032e3f9408f86ef0f4a000c8a1811324864c540b7407d80b244f40bd8023032e3f9408f86ef0f4a440c0019143036603ac86d91410226490c2788f06804705ec881800301d240dc0a38059227a450c07490370006019c0bd910304364c1c37d8251004627cc3ac94bf2176353486d4023a28603a481b8059227a4c1c380873f01e244e4001806702f6440c10d86650cb6034c7998f3522760f0412083ab00fe2cec0f680230a6642ec09f8b0880b305ec88180591fca03a481b8215228a08fc20080f100ce000c12089f32176042403e8a36848344e4881913b07823aa211fc1470005085602c8fe501d240dc001817b220608540a3c1b3028d085610a800300ce05ec881821b22863a543a087cd12f644fa10dc1cb039244ec10bc9f3217508560bd910300ce000c332865b1e663cd40ae8167004642ea075c1bd048101660bd9103042a42ec0e4806b032e0174001914301a644fc21f805901da44e499f86df133a44cc10d80eb011e022c8a090db022627c2075c00300d605ec881913f00b203b489c805d042a42ec0e49143087e034c0cb933f0dbe267489980670cce03ac89d88dd22920bb43ac895481d701ac0bd9103227e01640769139228610fc0cb805d129a1bbc075421580d6065c02e817b2206019c001914301a627cc087815b22760ce410a907d006e01bc89f86ef087e016407689f122724504047894c842b000c033810f02b60ccc44a419782f6019c00186650cb63ccc79a815d004640020bdc0c3018a22bc81b80ef1fca02fc48b9139000605ec14a829d0532446c8998215051505be278816e832749dc879913e82df3c1c8a0406782de44fc033913d01d240dc0209143090e43cc3d88f39259a0a0a0b7c48700ce44f48a18fe5227e00ec53a4067a286019c098c43f227d03ae99f8fe480cf121c001914300ce03ac8a284a7227e42ec08481311fca49cc8f69071028f1d6486d4131821244fc001865b01a6031406180f101de44e488181c900120b5416791492266086c1458f271c6a1c22084c003021203bc0c99102821305740018fe502c241f40848be281d7019c25c80030cb6199c259800306c24932033c4870006199432d86672286031406180bf1e663cd489d80eb206e04c488180ef122e3f9489c82d300ce45140a381d121b644fc0b790e50dde49dc49b9141042e0bc20b7c16f0e1a41f20a3cfe5006a022406989ea80cf44ec05f80c5018604c4881891722720b4c075903701de3f9401a808901a6129c03390ba826344ec243800301a6076c0e581311fca)) (q (ReplayFast.packedGroup 6 0x3e01a911b007641f402080fb21b603e485d800f0022013c009914301b600f4001809b0dfe4ab43a387d7045608b408d80671bda06048a288250b7a05f401f84ce80cf020c89f9571090e355a020d143227e10fc0339145015e036c01d907d007a000c000809d00821bfc38292ad0e2e1f3409384590a8e12ec8a383fd143218cc3d782e9227102be033914301b600ec83e803d0006027437f8717024e00ec83e803d228645148a080db013a1c143e6843d08b212ec743913e80cf450c06d803b20fa00f400180671d363f92033c04f228600ec83e800300021ef40339103030242ec0e4854f1d81013e8a1913d007641f401e913f260e1bfc3d592ad009e0f344c885b707c5021601d907d01f203ec85d90db030255c4187913e809f10fc0204013a27e450c21f862b007641f401e80408013121c04b8003000202240048401227e3f94081914301c2439421f80a10dde1f1c93b83f907fa00443d7804f08a642ec2539147010a3ba2004d143002600247f24013815e004c88140af807641f40de80ae8027121c89f80db000600ec83e803d00de1be43e6843f0dde49dc1fc8011009e42ec0bf8012810b202c1668a172275004e89f843f0025013e001927323da10fc04b803b20fa0004903930d2276451c50c888105ce45249c79138801310ac81b80db07aa44fc21f8487007641f4000804f010a02fc8a2800902fa440c77f92ff12f50026243913f012e000c00090bb096a44642288a19059a00244d581d521b644ec09c9066817f00ec83e80030f7a060488190bb1dfe072405f86fa820f038c3794105890e12640809571217503ae000804f010a44fc12d80eb0202451c22a852f0f5e16bc4244101891e1264121914481d7450c015800101d600ac41284171b5103ae316863322923d8c89c40b99d4201ba040c809269a050201dd13f020a40dc01d80eb217500ee0008105206e49442fa80150202451405c913d00061254084825b228610c420280810076436c0c18107262a1d6a084c101228a125409d80b9227a005400184b50a5a266c86d8081228504168a18101228a02e489e80150a7e10fc06d810508b23f943e38e73255a24f485d40b9a28644fc0809145000610fc08487c70f861b7c05c9141085640dc8728fe51ce600ec0c190bb220612540e480be821344fc21f80150a7e04244098fe4821344fc08091450076060c4bd9102817304048a280150a7e000c95686df126e121c24a817921763f940bb90e5220602e481b4101802a04047f2853f227e450c21f80e108b202843e34105802a14fc0018981101104060c3803a81e310ac1858458806b3f9401a800321ca035441340eb820a007c44e40e9859a0342069c45501a102fe93b871d07f200440a140b981ca000c2158475228102be07280031e21028e0728003040502867f280031a31027e01580010f8e083c16680d108aa028c8a44081938243ca028c32b1522485a025c5eb27e2188c363845513b24caa01fc5512205008e1e687b1255a1ea43e38047223609b489c80e70c663fc2006c5b91149001600f800502b1000e8a1913f087e000c011910302ba00047998f35009614fc0ff8019001a3f94057803f02ba00040119103009607fc00680af01721b441d48f351e66000c00c8295048e0af415d913926820b22006c04b0a7e44fc21f80030046440c0ae80011e663cd400c8fe501c2003401fce9f247a41f400d805502c2116489e90bb0f8e0f340aa92ad090e0fe2006cf351e6600040ae80232206000c02580191fca038436883a9227e10fc03182bd048e446c15882bb0019006636b92da801b44e48cd91328007000c85d8019206e008c881803f001a45140b48fe500a243a489d4051a27e1254015805100be036c04481d50102451c4dd91490f5e25f4956844c810344fc06d80890a8e02044cb9333228102068a487af0c5a0ab2006c00102ba003489e80032176019c7f28161007641f2025c023220600040ae8200807f008c881927106d1000e001815d0046440c0aa80271e6a0564000801f000a07fa009c0010025000e81b80232206057401f874920fa00f4a9990db036e00640a9802700a2121c06d913f00c6000c74391408007008c881815d0e9241f401e953321b606dc0a980f7005a012c89d81d11c7a44cc17180028097054c01383b7074a232201fc019206e00fc025404d85d2114c774404ba0fa0dbc1ab8023220605740008f331e6a07fc1d483b7227640840d5833921b606dc399913305c60a4ca9c85e9145500fe006913d02ba007c39d4019801a44f4011910302ba007c13b87bd228a006485d8163007d0066006913d04ee00040ae94d9227e10fc89c863304e2013c00f9037003241f401e804b0b1608cc2c6810d21b606dc020404b8046440c006913d04ee00040ae913f087e44e43198271009e40dc06d820103fe14fc1d489350f961dc4183830922660a540d3404181b6223c04e4019809e47f2009c0351cde14fc100400da06e0f7c006801316163f940208023220601444db8e6f0de24b3428a9306802700347f29139206e0b0437f87bf0f8e201496a89fb052a0a6488d91492266084c83182ef051a45042e1896c801b40dc020804b0032006c026911b0b0a003489c92d5265a1bfc0098864801b44fc020802322060f34261800d07c645143d787a71376) (q (ReplayFast.packedGroup 6 0x348a2913f00c6450c0049141011e03942a8803320d900d60069145006a1e9c93b807c806b00248a083cf007641f4240804507c100ce3e680f0802700348a291430002451c0079037012222048a4913f001245041e8862d1f424ab43e388aa801b000c01d907d228e00fc7f2803701ba01bc37c87cd0dde44fc8a1800f206e003485d81c9008100368a38035001e40dc02a809122860034009825b227e00248a0844507a2000c01d907d007e3f9401b80dd00de1bbc93b83fb0d021be43e680630972023c0008f331e6a01040e3821b0396436c89d810d1f3a22041b39149198a168c01982090daa03f407f87d5093901060488009228211141e8927707f6018c04780010f760b340688455229217fc22d403f806a004c00680eb001e40dc8a180e5009a01ac0098009228244fc2228063011e00fc22a9149008244e407a9577255a027a020c2d512c100fe04880e5001245041e8844500c6023c000853501a213c41668398806b00248a0913f088a0f44009913d008200d43e286f1007e0fec03181db011e000c8a1811f01ca4f947f28047264601360e381c904b1011e3158597059a17fc7c09148808344f40049141227e111401d907d000614fc8a180e5010211647f287c5259a3bfc3839036807f004c0049141227e0f4422287b1255a1f1c01a853f1526450a01acf390012450404a8412802744fc0049141007600d483e400da27e00248a0803b20fa00fc0068013006b121c2538937006a42ea006c03b20fa00fc89e80450012450489f83d1088a000c29f84dd09be450c07284590f8e4ab43d5899107c643b4006403f8012450489f83d1088a018c01d907d0006000420091431fca039401b806f00560284377927707f61ebc440913b0396252c00b9132802744f400491412286039489f80131fe21f1c3e292ad1e72264478387af09e2523a009c02b000218cc31691391f0e4522007c03b00f241f2004d13f007641f400791030012436c0d881c7011600fc8a1809700060004074843f00c603942a78e8a8013013c8a18009227a10fc007910301ca00ec83e8003228e004c0e6854b03de11640d887c70146436c9568fe5020a43ca01fd143087e003c88180e5007641f400184510836451c00981cd0a9607bc22c81b10f86436c0978304806b47bcab24013a27e1ce40208003001244f439e86df10123f949569147001e440c009803b21e60414080812f0047016485d400fa28644fc0018009227a003c7f288090df21f3437792770dbe038402e803f0026264401190bb006a436c045804703a6451c2289128808f10fc04b8001256e0b340688453229217fc7f84023887e004c01f80230006002489e800f1fca2024377871d0dbe038402e8001261a451c2a9898b1432436c166808b039e4ada011c03b20fa03dc07c807e801f003c81b8009227a004c04b8001009244fc1e6843f004602141fd87af08a6202c023913b0e3a013489c863305a60c0c14a923c809b025c0018001009a26ec85d930d228d011e1e6803b20fa01143d387c3008e0f8c88d85b704da3fc40739138807f002489e800300821bbc404803f1fc901062438009032644f201fc487001244f489f802321e5003e004913d0026003c243803f031244fc8a180db21e610fc95687c71e7e562a01fc00f01323f9406a8fe5090e002489e8013007641f4001913f04921bbc93b871d1da602ec12a952b0321003e01d907d00ce002489e8013007641f40018035217603e44f09147227e095498684990e4a4c947694009802600ec83e8003085640dc004913f2286003c06d81bd036e440c86d87bd1fca09243778035217604bc4f09146806b04344d44013808240dc0099147228a00ec83e913f091e10ac8a1913d21e656544894013807641f40209037228a000c2159143227a004c7f288090de21ea4489913e8027010481b803b20fa4514215913d09020114216801321b603ec0018035223600fc38d8e88807f00ec83e81b12206446c8a2913d090200042ca874d0b0a37dc6818069033a48146ec4035808240dc01f803b20fa450c216801321b600047998f35257e0af489c8633006a06c48818a19048e15547218e350106209201ad139008240dc8a18633007e00ec83e9145085644f42408001006a2dac8818cc71c6a390c50c403f807641f40209037085644f48a1801321b603ec00080a9007641f48a28481008a000c02480531fca446c40486f10f521c541f2931b044e2944a5b8bc4806b00ec83e91450026436c07d81c71f92450a009c013009e451a009c013008240dc8a18035228a00ec83e8003085644f42408b4b010628e2009d143228a151c220803b20fa00fc22c87c72492004a01fd143228a00d401d907d0a8e110400180e5220600fc85d84910a2204aa01acfe501c200d203cc1bd001d019e86d81b7001d013e28081ac808300ec83e81c3001d00fe1dd91e71eae476201ad145007641f47f280370006450c2a384410171004e4b582dc802306a4037400f806a003c01d907d008203e485d80fb21b603dc0099143000609b489c8633104a020cab88153267602f4569400f807641f402080f9217603ec86d809301ee013c00991430132000488d8035001e0a54266829d22720b8c19383a90022020cab8815300f20a3a008c03b20fa000c6f6818102fa4514881855103e9) (ReplayFast.packedGroup 6 0x145c4344097a4d616d2049c9db09ba0084270809711c2213c443811d012624e204bc9db09ba008428b887113b6138428b88370a2e04840498878812b22c428b89bc81273cec9b14091a19e172a042c5171385020609981fd00ff3b0c76286ba80fb043c8aa40798b6e2092037c8550c2d01ae03785bd00d621ea037c06f04ba04fc712406f8b7216ec12e806b827e181a01ec281003e0034090803d096256b405985bb1be1019e2de86ca80c729cc28b8a3280bb0c9411c405b8bf60e4ca42832b0cfe20b441987770fee20343d192170b8e0f4c07f83af08f606fc37e4059872e51ba02bc67928ed01560e7957e80a708dca18404f8fb60136023804b817a1c82024d04704b5011e20c8014808b0e5c05340418082089c17f82a7008a070c1a140458eee1e740e087d28083089c3b2872d064a1e845218342807f089c2b3832d04fa4bb478c8f690ef61dd4022872d0ff64b649af82a10b92173474c80d9036e0b8422481d1256500f605e95ac807716ec412403789ba005201acfad002900ce26e89da804f005c00a401b8a2e378200cc76b0b1d005e00d938b002e53040254017804e4a3400c85eb0d9a00cc00b8a4b29da02a2019c02700361b349c580190bd64a3421a84512655009e00d938b0a32268c00c85eb0cda1b3401a86ad006610d4a548ead07aa0f6c83384510b12016c5b48da910de4cac17b802706260afc4ff838900d2233c1a58929048900ce2f586cd006500d600d938b003217ac33686cd029a3ab4019d2bf0c81009e159821e80371b342f5864100360064154801f06420dec13680268037007c00d40238cf64a6200dc01b004607ec36693a30312292c013c1e70b3d006e94680190bd61b34013801b1519009e3669588804728540ee830c8037031c0648628803319b436687eb142a007c18c83210711005e076939280271b3400a40118cda19d2007d4c500290036631815080132fb4976400587264a62001c0c305d25682000c005001e44fc00691030012450401d907d0006450c00091d91fca00dc07080108003450c002800d2206003c89f8009228200047998f350a7e004c0be8019206e036c9ba4013a28600248a0913f088a008c7f24005a28644fc0029145001e0034881801323b23f9401d907d006e000410082050916124c243800922820f442228063011e000c79a80e1004601bc26084bb0dde1bc493b92cd0e2a55dc00b815b1f3a006c07b90db0daa04a4507856b065e40dc370880d247a1dd43c085a5066e32da00bd13f000a4514007800d2206004c8ec8fe500124504001803b20fa00dc070806f0dde49dcabb85970de24b343d28445004613042479147090e005c89e8001040208141e88f331e6a052c9178027206e0154217923d182210541da831b09e2170c02b4027a27e00248a0803b20fa283c86d957b1821004e89f8005090e0034881800f001245042228f331e6a14fc8a180231fca05f40ac80df0025008e01d907d000600dc07080b8802700ec8a2800d2206002483e8003000207fc0ac9571245e282486d8509164a28ec554819d09890016243800d2206003c01d80011e6a26a40bf80270222043c0028116801f44fc0069103000242ec0078013093212548a391450312149a009d0bb0012450489f8937007641f407c800922820f44222800300021ec43da8f3923da10540a2930d20e2481c1ab914721b644ec04988811dde4642007d0bb227e00248a0803b20fa000c7f280370026003c49b40139fca42ec89f8487093212548a39145001a440c2a9803b20fa00dc0049141227e0f4422280032286038403786ef0df249dc3d287cd2aee304420a801308b5005e0049141088a000c40480e10dde1be45df87a50f9a25b478393e5002717e4278948f2291003e3da932523da1be4442952a801b003c81b8023001a450c2a5851903b6004c02f805d21763f9492981810ab6263a009c00d2286152c07280092282111c0e6808f007641f40018013037e3a2a009c013217600cc89f800922820f4436f92ad2286039401d907d0006355c00b94831fc900ce0079037006644f402a8091001a450c2a580e5039a14640049141007641f400180010e7a1f1c0f781f308ba06c417d80a921b644e415582b5021a497411e92610a05004e00691430a9603940e6803b20fa000c00992490e7a4c5a009c03b20fa03e40068003002500ce0079037001a450c2a580092282000c0408fe507be1c1a011d13f001e40dc00691430a960394004914107a200d489e8033228a123c6ab92ad004500d6004914107a200348a1854b01ca111c001808108b23f943e38017255a355a019c00f206e00348a1854b01ca100405080238f8e03c200bc487001a146401d848f020a126408080232289004e986913e801b00248a0800d088a44fa006c0332292004c89d81cb001a45148a380092282023c01d907d000200f47f2803701ba005c01a403d80664524009913b228e000401f8041007a005e00b82d88083018c89f403f81ca450a01ed1470066452422a80132276072c0049141011e00043878771001e40dc048804901520a5406882e90e1644e2019c0132276072c006914500124504047803b20fa000c2fb82e1006640dc01e80d7037a00d489f806307a232ec77080f50e72041c89c403580ba49544bc4033806a44f4009913b05c2)))) (q (q (ReplayFast.packedGroup 6 0x145c5bb400f808e003a051c00f0146011c6aa40a3817a003e0078d36805f174400a400f805e355400780152986195c672402f805e003e0078d550166353a007c0a3001e3542051c0a31aa616dc6a740a3802a349400b8d4f1786007c60c80a51aaa028c6a893fd19123eb47c7832b27ea1a0c6a48a810eea04fc3bc845706b902966a780a30b723542051c3771aaa00540968068814337742fd8dde813f19b40c7405b985e0e5c604400b8016016a04ec00b1d25026e005938c8133002c372409780164c4204ac00b0e1d024e00586dc8123002c92b408f9702145c6ed408d970a145c6ef408b9bb2145c5bf40899e064e2200dc01b170d021657b8517186500de0448e57006e276c6b18d9f010a3d1c72240378112395c01b8d9e8113367c0448e45005f0fb40174089802a01a42de85b91caa04b472640879f1e0052042c08503b2395a042c085002a36a417b801f27fa349468e8c571992219c5f34085810a395c2de8e54810b39546cf8015298a16dc726406380c6113c22091ac80c746ac22191ae807f19fc9b64021801600fa008c385043a0522005c063017a02144ad8087011a004404491a10f160c940319061004219e43c0956f0156002c05a808b0b7216f49fa8e8c811702340318011011246843c5805d1419022604480630116023400f88d51e320884059935512390216042808f0116023400880630ce60df42fb8021105a3f6440c879d011248a4985952105ee18bc2a489271232178c511408f8116023400880630ce60df401087810112170c00580b7016a55bc04f9060810b005401080630022240441693b50f3a02cc4a4801729a218bc4a94021803e008411080848043018c05e87890eee00440458020810b021404a4021811e484c9b18020811f235c9f98900811301a4031408587ae018a010c01f11a9004603180930166023c00f801111e2235446b88fd0912022404680210f1a1e3c3968833155e227c50d824f156222e2008c01f011e024c03180b30022018c045808d010a227c03485bb140a254c0579354810b018c0488673245201a42ba8097010a252448e878b0f1e0cc41cb878310661b041ff85f727ae273204bc063011602240468a1b049e088478c8901117a01743b282a48123022c0468a0d12b602bc127408fa96a0242008c8190022023c04ac01f0f1202140ec8062811f023c00f88190f124d8c0138488811f009c4a940118122024c40c806301661e24008891d141a2524010c08b011a0e02008c021012e004400a402180c602cc40c87890116023c010891d11960dfc4a440218fee0234a32889f0be246c401093ef0eee1d8c04a809911750256044808d0549023e40c8095003e1e24047409590321e2404a801f11724d8c45e4099a7e622e204ac099003e025204cc8190f124d8c04c894110321d8c0468089054a08843c4936300c602cc4a4862b0ade093c0ab40998a1e1444443409580c602cc40c8763011202344788ab10ade18ac12788e10a1e055c4754093817a018a047caff26c6253a042d36911e1018e042808f00c60264461408f802a023c04a80930a2e3e3c42740938126023c04a808b011202340ef811d01364e7c0e28735064a26fc04e93fd002e247204ec419124d024e00f808f0a2e2382047c08f10ea011c04a408f803e21c4049887d00c621a4044808d011e02743a193f2813b0bfc4548227004e226a047c06310d2007c438832b012a023c044808d053e0884113889b26aa228c15187610fea17342b185690b1e227c35889d880c7018c04e88930a1e221a04ec5110a2e2682042c0930121018e03188b500c60212043c01f11f9018e04980870142021c28a808710f2029c3c788331fce223423680950d121e243ce838f00c619ac04b9221106e027436388a929e2227c2ba8f3d0eb219a204ed4090129021e0498087012321f428b8966810f021c43c85171271021e031838f010e024400a808b011a3d9c3c7883329e2227c2ba80951f5a0274446867d06fa17dc9d0409d811602347b3878f10660e3c04a88450a2e0494427921d121d0246045808d1ece1e3c41994f1113e018c2f48095012e00543648fad176a239c33e87cf06f9021e2f48095012e028c0438091014a0052048cbb511e9021e04388a90a2e26d2043c087014a225a043c845002a17a404a8087013a343c270882a80c7018c04880a900c6024404980b90176030c28a80be8187022c04689531ece25fa05fc08b011a02fc7b38975133e236a05fc8d7133e005205dc0b900c64d8c4a98d25002902e60318091011e02343c687fb1df2173c44f80bf0176145c05c8938817f563c5028515133e27b205dc8f5004e23c205cc517134e022c04685f323f202be1108f188123022c047808d10f2228c45480a70bde1e343fd8ef90b9e226c44f91f92b1e088478c887080c7023c04680630a2a228c04880a680c7018c05740a78126022c04688791ece21f2031c08f011a172c3fe878f0116029c7b3806310f1029e04a8097012624c44ba9363096e236a031c08f011a172c3fd88310ffa1e3c39b8095012e022c0448f67290a005448084b7243a235c03181df014d02be45180a98a2e26ba053c11d0389028e36386c913e9028628a887c813f3ad42ce892e81370224046809a813b13743648b9281373c6ca5387d28127005404980948133) (q (ReplayFast.packedGroup 6 0x51c47fc8a890bb601a40128038800f000c7aa80070c663de2003c5971d22098c7bc80350fda1fcc93b86f91ee201c40038806806b165c2df80b30b8100be32786b5017a01a40f48bfa805b16dc03340298cda19aca1189f6804f000c13c40258c9e19ac35a87b90bb62432001c00b0056000a00ec58300e9000e335803f00060074013802d004a09ac000802f00521b2a017c01d007e000c013802d004a19b432786af0d6a02f403481592a763b743ae804f00d500b601f866d0d5e19ac5a4828100d20c8c1b94027800619ac01f801d009a00945a480bd0091009678686b70d5e1ad4748802702d6009403f40038c9e192c079802d00d2000c01785971ee216c4a11826704d6114c7908e911ef20d547ba402f81e600fc335802d00d2000c21d86cb00520004133826b1e423a440178321040e3de429f89728007193c3258d2b082e03449d28003006900b632786b52a7619ac337803f01e619b432586b70d5e0344027924f007a00b2027c0c506e500fe0418199002900e64678f90804f009c76e401d803a013c01f82671e423a4401c8597090e3dc48278f78807f00fc00e404f803a0136327864b04d616c2024c66d0d6e1abc33586b50cde020201fc64f0c9616c201dc61f121a3e0a01ac64f0c96194c33586b505ce54ec174836b119e24347c8401d803a19b433589f7260200be335866d007a1adc35786b50cde00b6099807e804f3a440b28f0c803b007433580270d960004014c5a11ee1009e1918cdb00561854034401d84d6009c00e84d900150076190826b05ca1adc35786b50cde3a440148265003a00b409a807f02a63b740b083a110fe3daa014c26b0cd63a441338f2100720c8c24380bd0d963dc42cd8f8319aa3de47ba80e11f61009e13382e5063200a41328f7d004e00ac4e94029864600a461840279e4202f42058bd2801f19f41cb880e8017003c00540198a2e028a005c00b2975003e0178018801728f40058049003e003a005c00b0092007c604400b8092002c01388250bfa2abc01f882f1066007c3c187a3007654840da8af080170e5c1988049001619ec00c8e8100f200d412d801f010e2ecc687806d027e17dc1ae94f9222500d601a80188093002c00c804f1cf601240138e81010e343c0538565072e0cac33d90471b5e04fc3c086eb20ba1ddc3c48ff31066148c9f989bf1d3211ac889822505b6180c1424049809e39ec1cb832b001619ec41285fd155e00fc416882f0eee1e243fb878327e647dc74c806106b60d7402181b901f6083412681cf0a0e13c402a82850e5e15a41f8809307a63fca005c00b009d003e0268bfc8017002c02d8e8100f2159400f8357052a19ec00c80871a1e52d460b93f506561dec3ba86e10fd205cc23c800e8017016c740801f00320e4c0438d0f00164ed4416882f0eee1e0c9fa80151f5a0124604400b803e006402d8e810b6e209436383930cf6002c2fb859d0c720bdc1d6879d0f3e1ddc3c193f50319016e33d8027104a17f402d82ff0009016e0138825003e01f43758833155e3024013882500fa1bac4198aaf00b6337203ec0190076016c03e8d0f013e029e01a825a813f0cac1ab8863116501f6043801880b70cac00c8027104a002c48886570b1e088419f8775236e2abc73d403b8032007c60b805b18122a0c12d9047153e3e3c687400b8032002c41286ab0d723b92005c01f0152002c03e800b17fa00ec0058c17185e1f7c17f85f5176501f62f38afe801701f42fa800b17a200ec6a380a91952027c412886328a5027e35c86ab1dca0062005c03b0d62002c053809f190d029e01d800b0bda20942f38d430bf6159c2fa8bc1065619fc9fa877b0eea1fec8db86e10b8e51f423184f7081e14642818d3a80171aac00c86b900163b94412400b8bea029c46085e7179a159c2fd80a917720cac00540a98d62027a053c6b1044e0bfc1188dcf18ea027e9fd80188097089c66f400f80322f1400a800f1936089c7d690b7027e096a005d485072638fc025882d106608a411287770f4621dc005404ba90a53e47a4403b8d7252d44128019231e00ec2f88e81254216dc6d9403b809600ec03ec5f11d0100ee01d858100fa029c42d407d8bea01f431580a700f2027a053d18f0031027e1988db9008a2f2a03ec019231e52d42f88e8100f233d2025d4b5104900ee96880198e4201a400c8e810e42012c05940198096009c00c882500760bfc390801f0fb60f5c110807d10660d0474b8c2f024a295203ec3a90f461df49f981e528b900ee390801f00321f6c41283d7044208ec5d98bd11c7e18bca1840198e42007c01d829500fa205c8db80150fb600642f2856f013e47e40ab8506813f0884056923314a9006625c856f0bca006428389ad1d9e28bc04f8d39030a4054119824e80fb15bc39085e50032007c3ed86790d3250ec00a807d00ba20bc283809fab6e26b42398f4b0dcd01f625c8c170d2e0c5a01dc721003e1f6c33c856f014e1a6401d958d17822f2c2b7958d09721794adb866d0d4a08bc5278bc9178e1a3403e809f1361029e00f87db10321ddc0538221047609ca053c817236e20643c487210bca007c3ed882523f2029c05485bb179502a64c688190eee02a459b8fb5014502a62b788190f120e1451e829b04f646a473d40a7985e30240668058814b181409b40479b9a) (ReplayFast.packedGroup 6 0x16ec10c8a1b011d0016009800d0022001400a853f0ce2002c00d8b7f16c2005c82d91b109962e142078b810b663c5411093551705006e0098023000a00dc28b944b017a32aa008c1d9000b001400480190022009400a841900350046013800503be002c00a801b298a00dc00f944b07260042013c00503be006c013800b002a137401b801f18a64fe460082232745009e01b8005002a006c364944b27f60096002851719550016012801b006e002c00a8009003e2bdc59e8ae1000a2e1400b93f924562dfc588804b16e1001601b800b002a53145c0867b00122cf42fe82ff000a2c4434594c2804b002c00a801b298a34940138025170a2dfc2db8b80804b007c004801500163494a6286c9006e009460d8c5118a6077c47f839327f63002013c4dd0d9217cc11d8f72804b002400a86c9006e4fec065944b0c1d008e00480ca8027007c042401191fe3142004c009002202f451a4011a5a20022006c11d02422d82004c00d001228d2006c00d001e004400a400d801e00dc006862b003e08644e4860f065601743c5882f2b7601148d4805904f617dc3a58411014100360048a35001a003e059808a801b1e1404640098012276c00a84d300dd00264ed801509c200dc003800916c232ac54c832b137e1dd43bc800f19fd00264ed801509c200dc003860f0a76528c19587750ef2003cadd4007803e2722001c357016634140018357016623ca001c3570166007c00680690b86000c2f1800705ee009401380090496004c2fb88df1c7d004e2f180130c71002619582f70c560e4c33c802303c215742fb80e30c72002436689e8804f0d5c03480b3001a007c001800705ee3184009833c804b0e4c16a82d103c20cac0a740078c560e4c2e18357016619e494d800529a217dc3cf8783000e0b7c9c4802518c1001e227860d10021f942df400386ae02cc00f800d072601a433c800725360014a68879d0f3e1e6c3bb881b0f0646dc8d980030c0200a402b81d7004d00a657d8511024a313a013c3930cf20caca1892172712015c03083470416058c02180f9004d000e1ab80b3003e000a013c1a10139001e1ab80b3003e0e4c33c80270052001c31782ff10be2b945db8833242e1e8c0df83ae80530d5c0598d90804f007c1ab80b300060d5c03482950166007c00683930b8619e4003862f10be20b441788330f121e0c3d18803075e2cb45428c0e804b14643cf881b236612e481d879b236e0d5c05985e300ca0494163400d802a165c1c980690cf21a5400f8025000a53442fb879f0f0616749c482350019009617b801f0b760d5c05982c51736122419583930cf200942ce8051037e1572012c00b072616ec33c911323764a64416882f106612e417b87770f061e8c1d781db03be007c1628489158a485c02b80830315008e19583930cf2157413a93890a921baca2640078eea1ddc8db879d193e1b02001c8e900d21224691834900062fa42f48022800733342448d6d11d219cc003929900060222003c8e91ada12246918ccd0692001c500867300d2170c17c82fd0012000c42f92bb105a0a5c1304003849601a44748d6d0912348c66680071cce15d40ba85f729ce000c3ba8d69058500260f0855d04ea113c30681cd0fc20252003c67300d2170c00382f705fa009c01481a300124e22011cccd140235b403480250056001e01183ad0b3a001a015c67305ee009c167802903c2157413a844f01c6073404840298496167413882212575009e74c94f30f1608843c1939504e1009633985c31cce15d401280271d320b2c1cf878b0f1e1e243c188330f3a4e2402b86c124720ffc1d782d102c603e42278096804f170c13d85db0bee4aec49981e0804b19cc94c8dcf20c24a6c227820d0ebd001e3cf87832711000e2448e27199a0d241a340018ca219ac32580070002009425c80290106508c0138029000e000400186b50d5e18e404180250cd602c47c1862f1ea9009e24384b3095a39cc7668ec7132a00d2012c00100061abc35a8639004a3df400080072846060433686b70d5e19ac35a803d1ce601fa012cf7d004e000400380030cda1abc33586b50c72508c0148401004a00542688553050200bc01c802b1e1900e6001866d0cd63b647ad806b006b166c365402b805e3b74335866d050201ac01586cb0b363e52017c0011f0500ae02f862f05aa038c0e480991f3e110c04d40298002000c35a86af0c7200a2013c0270002000c7ad8fa71dc63e8c7cf80630c5e0b5402f81d70135009e00093272846009c7dd8eeb1f6e12642cd8046804f001c9938027080200040018f831dba3dfc7bc8f6f1eaa0b540eb80e70131009e00386af0cd613ac27281890abd00060008014804b020c00340018016000c7aa8f7901ce009429f80070cda19ac319802708023dc47b7843f1332117c00087c704d24ab479089910b0a165c0178e6c804f000c7aa8f790c6600ac01280070c96194c35b86af0cd61ad42b08f7d0ab203bc44080d307863dac179836b18f601a404181f71329001e00380258006569a003c00304ee3de40138e91000e000c0128f55005e097c10880031ec218cc01c82950cde19b4335800d0442193c35a81af006a14ac13d82af1a623abca7986f720ed00e633686b50cde4d6c9b58438806b19ac01d40258422001c001864f0d6e1abc33586b50f72))) (q (ReplayFast.packedGroup 4 0xc401d8003002e006c01a80150022008c067803700ee010400c4005806200ec00180170036159c2fd80210a2e00140068022804300ec00185670062005c017800d0039005e00f80170a2e009a00cc0190041006e0128517003500260048517005100ee03d800a8007000c1c14031800600c201cc0030d9500de001813c806b000c51a402f800622b2015c0031ba500a60018bac804f000c61f402580063832011c0031a1100860018b46803b000c599401b80062ec200bc0031605004e0018b7a8023000c5b6400980063822002c9b9000701a400480bd03b2000c6578d0303b237e45b2851100260012001c0150022000c05e8517002e07649448b148007006c00b8119024602f40ec8b150016000c04184df1041004600d800b003a004404184b9003e029408580688023006c25e81d900223ae200ec00b0036008404184b903b21a5400e801103290086005801b1206000c00584bd03b2145c75c954d1629006e00b81d911e6145c520867318cd005e00f81d905ea00240344013819e01a2008c0bd002a07e40fd80b30006247c03481e304ba185411a400f8bea003a000c0010299003e00091e2801b00841374009934a002a003c2ff1b9d00160038a35002a3e3c002853a800f02f400480cb002a003c00b8007006e183c15b805305fe) (q (ReplayFast.packedGroup 3 0x400184dd0d924d945c44003802a0004019800a80030014004803b000600b401a800d16b2006c0008015000e1a9c0078019002e0cb43bf8e850bee09eca7d85190181003601d80070036001400485fb002a00d43538001001e005c0018019071e003400882530ffa20cca6d86c1081e19f438c802a801b005401a86a70002003c00c8017003601cc01c838f0006159c19680050012145c00586470026119433e8729105e3e22003c0230a2e0072002c0151a4a000600f8015006a001400485ed000252d41c44005802e00ec0018031044e006c01a8015000a2d640068517003a033c01b8077000e0062006c00516b2) (ReplayFast.packedGroup 0 0x540008f8f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35658 : (runProg 6 (evenMask 217) (s35658,get4 s35658 0) p35658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s35658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R (R Z6842 u28 28) u92 92),(R u1 Z3 1)⟩,⟨(R (R Z806 u78 78) u79 79),Z4681,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1859,Z5319,Z1859,Z1859⟩,⟨Z2834,(R (R Z5782 u106 106) u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4074 u36 36) u78 78),(R (R Z7108 u28 28) u92 92),(R u84 Z186 84)⟩,⟨Z1038,(R Z4828 u106 106),Z1038,Z1038⟩,⟨Z2151,(R Z5426 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R Z5872 u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u93 93),Z7396,(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z4949 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,(R (R Z5544 u93 93) u106 106),Z2336,Z2336⟩,⟨Z3376,Z6272,Z3376,Z3376⟩⟩,⟨⟨Z581,Z4460,(R (R Z7737 u28 28) u92 92),Z581⟩,⟨(R Z1473 u61 61),(R Z5031 u78 78),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,(R (R Z5665 u36 36) u106 106),Z2560,Z2560⟩,⟨Z3574,(R (R Z6560 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z6922 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z864,(R Z4720 u127 127),Z864,Z864⟩,⟨(R u102 Z1903 102),Z5349,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2873 u127 127),Z5799,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4104 u78 78),(R Z7154 u99 99),(R Z271 u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4864 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2216,(R Z5447 u36 36),Z2216,Z2216⟩,⟨(R (R Z3121 u92 92) u116 116),Z6028,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z456,Z4350,Z7508,Z456⟩,⟨(R u84 Z1226 84),(R (R Z4966 u78 78) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2413,(R Z5567 u93 93),Z2413,Z2413⟩,⟨Z3427,(R (R Z6362 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4559 u106 106),(R Z7779 u99 99),Z618⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5047 u78 78),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2623 52),(R Z5687 u36 36),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3617,(R (R Z6636 u99 99) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R (R Z6982 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z4745 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1986 7),(R (R Z5381 u106 106) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z5821,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4205 u36 36),(R (R Z7251 u28 28) u92 92),(R u71 Z319 71)⟩,⟨Z1123,(R Z4888 u127 127),Z1123,Z1123⟩,⟨Z2248,(R Z5480 u127 127),Z2248,Z2248⟩,⟨(R (R Z3233 u61 61) u64 64),Z6128,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4391 u93 93),(R (R Z7591 u28 28) u92 92),Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4985 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2455 46),(R Z5593 u36 36),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3475,Z6440,Z3475,Z3475⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4586 u106 106) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1653 u92 92),(R Z5235 u36 36),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u52 (R (R Z2691 u20 20) u36 36) 52),(R Z5705 u36 36),(R u52 (R (R Z2691 u20 20) u36 36) 52),(R u52 (R (R Z2691 u20 20) u36 36) 52)⟩,⟨Z3668,(R (R Z6738 u28 28) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,Z7055,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z4796,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5403,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u121 Z2960 121),(R Z5846 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4275 u106 106),Z7334,(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z4929 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2287,(R Z5512 u93 93),Z2287,Z2287⟩,⟨Z3323,Z6200,Z3323,Z3323⟩⟩,⟨⟨Z548,(R Z4422 u36 36),(R (R Z7651 u28 28) u92 92),Z548⟩,⟨Z1379,(R (R Z5013 u78 78) u106 106),Z1379,Z1379⟩,⟨(R (R Z2506 u104 104) u110 110),Z5629,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3527,(R Z6514 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z771,Z4640,Z771,Z771⟩,⟨(R (R Z1734 u36 36) u38 38),Z5283,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2771,(R Z5766 u106 106),Z2771,Z2771⟩,⟨Z3756,Z6790,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z6855,(R u1 Z12 1)⟩,⟨Z811,Z4688,Z811,Z811⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5328 u36 36) u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2842,(R Z5786 u106 106),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4084 u78 78) u106 106),(R (R Z7128 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R (R Z4839 u36 36) u106 106),Z1062,Z1062⟩,⟨Z2190,(R Z5433 u106 106),Z2190,Z2190⟩,⟨(R u121 Z3047 121),Z5972,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4322 u36 36),(R (R Z7447 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R Z1208 u20 20),(R Z4953 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2346 u110 110),(R (R Z5549 u93 93) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,Z6300,Z3384,Z3384⟩⟩,⟨⟨Z590,(R (R Z4476 u36 36) u106 106),(R (R (R Z7750 u28 28) u92 92) u99 99),Z590⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5035 u78 78) u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2596,(R (R Z5669 u36 36) u106 106),Z2596,Z2596⟩,⟨Z3591,(R Z6576 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z6931,(R u65 Z29 65)⟩,⟨Z884,(R Z4728 u127 127),Z884,Z884⟩,⟨Z1923,(R Z5358 u36 36),Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z5805,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4111 u78 78),Z7173,(R Z294 u78 78)⟩,⟨Z1103,Z4868,Z1103,Z1103⟩,⟨Z2228,(R (R Z5453 u36 36) u127 127),Z2228,Z2228⟩,⟨(R u126 Z3195 126),Z6048,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z464,Z4360,(R (R Z7525 u28 28) u92 92),Z464⟩,⟨Z1235,(R (R Z4971 u78 78) u93 93),Z1235,Z1235⟩,⟨Z2426,(R Z5578 u93 93),Z2426,Z2426⟩,⟨Z3437,Z6380,Z3437,Z3437⟩⟩,⟨⟨Z625,(R Z4568 u106 106),(R Z7822 u99 99),Z625⟩,⟨Z1606,(R Z5051 u78 78),Z1606,Z1606⟩,⟨Z2657,(R (R Z5692 u36 36) u127 127),Z2657,Z2657⟩,⟨Z3633,(R Z6652 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4002 u36 36),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u65 Z62 65)⟩,⟨Z915,(R Z4749 u78 78),Z915,Z915⟩,⟨(R u7 Z1993 7),Z5387,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5829,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R Z7258 u99 99),(R u71 Z326 71)⟩,⟨Z1127,(R Z4893 u127 127),Z1127,Z1127⟩,⟨Z2255,(R Z5487 u127 127),Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z6146,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z519,(R Z4399 u93 93),(R (R Z7596 u28 28) u92 92),Z519⟩,⟨Z1322,(R (R Z4990 u78 78) u127 127),Z1322,Z1322⟩,⟨Z2461,(R Z5608 u106 106),Z2461,Z2461⟩,⟨Z3498,Z6460,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u92 92),(R Z5251 u36 36),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5754 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3692,Z6752,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4055 u78 78),(R Z7061 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4800,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2097 57),Z5409,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2964 121),Z5855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4280,(R (R Z7356 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z4935 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2291 u106 106),(R Z5518 u93 93),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3337,(R Z6216 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z555,(R Z4432 u106 106),(R Z7672 u99 99),Z555⟩,⟨(R Z1388 u92 92),(R (R Z5017 u78 78) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2518 57),(R Z5637 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z6532,Z3534,Z3534⟩⟩,⟨⟨Z777,Z4649,Z777,Z777⟩,⟨Z1741,Z5300,Z1741,Z1741⟩,⟨(R u126 Z2807 126),(R Z5770 u106 106),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3780,Z6812,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z6889,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z5336 u93 93),Z1888,Z1888⟩,⟨Z2852,Z5790,Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4090 u78 78),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4846 u36 36),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2196,Z5437,Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R (R Z5990 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4332 u106 106),Z7460,(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z4958 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5556 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3390,Z6316,Z3390,Z3390⟩⟩,⟨⟨(R Z596 u92 92),(R Z4486 u36 36),(R (R Z7755 u28 28) u92 92),(R Z596 u92 92)⟩,⟨Z1558,(R Z5039 u78 78),Z1558,Z1558⟩,⟨(R Z2610 u116 116),(R Z5674 u36 36),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3608,Z6598,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,Z6940,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4735 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5373 u106 106),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2888,(R Z5810 u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),(R Z4115 u78 78),(R (R Z7192 u28 28) u92 92),(R u7 Z305 7)⟩,⟨Z1112,Z4873,Z1112,Z1112⟩,⟨Z2238,(R Z5468 u106 106),Z2238,Z2238⟩,⟨(R u126 Z3201 126),(R (R Z6064 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4371 u93 93),Z7538,(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z4976 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2432,(R Z5584 u93 93),Z2432,Z2432⟩,⟨Z3446,Z6408,Z3446,Z3446⟩⟩,⟨⟨Z653,(R Z4576 u106 106),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5056 u78 78) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5697 u36 36) u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3644,(R Z6676 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u106 106),Z7005,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4774 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2018 71),Z5392,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z5834 u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4248,Z7296,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1135 7),Z4899,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2273,Z5500,Z2273,Z2273⟩,⟨(R u126 Z3306 126),Z6172,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z535,(R Z4408 u93 93),(R Z7612 u99 99),Z535⟩,⟨(R Z1338 u92 92),(R (R Z4995 u36 36) u78 78),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2472,(R Z5612 u106 106),Z2472,Z2472⟩,⟨Z3505,Z6484,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R Z5257 u36 36) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2746,(R Z5758 u106 106),Z2746,Z2746⟩,⟨Z3708,Z6766,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4059 u78 78),Z7071,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z4814 u36 36) u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u121 Z2125 121),(R Z5416 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R Z5862 u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4291,Z7366,(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R (R Z4940 u36 36) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R (R Z5524 u36 36) u93 93),Z2295,Z2295⟩,⟨Z3352,Z6234,Z3352,Z3352⟩⟩,⟨⟨Z564,Z4441,(R (R Z7693 u28 28) u92 92),Z564⟩,⟨(R Z1392 u92 92),(R Z5021 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2541 121),Z5644,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z782,Z4660,Z782,Z782⟩,⟨Z1754,Z5307,Z1754,Z1754⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5774 u106 106),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3799,Z6820,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z6897,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4706 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1898 102),(R Z5342 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2858,Z5794,Z2858,Z2858⟩⟩,⟨⟨Z247,(R Z4096 u78 78),(R Z7138 u99 99),Z247⟩,⟨Z1079,(R Z4860 u106 106),Z1079,Z1079⟩,⟨Z2207,(R Z5442 u127 127),Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6008,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4343,Z7478,Z440⟩,⟨(R u84 Z1221 84),(R Z4962 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2401,(R Z5562 u93 93),Z2401,Z2401⟩,⟨Z3417,Z6340,Z3417,Z3417⟩⟩,⟨⟨Z602,(R Z4508 u36 36),(R (R Z7767 u28 28) u92 92),Z602⟩,⟨Z1568,(R Z5043 u78 78),Z1568,Z1568⟩,⟨(R u52 Z2616 52),(R Z5682 u36 36),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3613,(R Z6612 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u78 78),(R (R Z6972 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R (R Z4741 u78 78) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5377 u106 106),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2926 u116 116),Z5817,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4191,Z7209,(R u7 Z314 7)⟩,⟨Z1116,Z4883,Z1116,Z1116⟩,⟨Z2242,(R (R Z5472 u106 106) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3208 126),Z6100,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4383 u93 93) u106 106),(R (R Z7578 u28 28) u92 92),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),(R (R Z4981 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5589 u36 36),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3469,(R Z6424 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u46 Z659 46),(R Z4581 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1641,(R Z5210 u36 36),Z1641,Z1641⟩,⟨(R u52 Z2668 52),(R (R Z5701 u36 36) u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3651,Z6692,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R (R Z7043 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),(R Z4789 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5398,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u121 Z2956 121),Z5838,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4260 u93 93),Z7314,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z4921 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2277,(R Z5507 u127 127),Z2277,Z2277⟩,⟨Z3319,Z6190,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u79 79),(R Z4416 u93 93),Z7642,(R Z544 u79 79)⟩,⟨Z1358,(R (R Z4999 u36 36) u78 78),Z1358,Z1358⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5624 u127 127),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3521,Z6500,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z4624,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5274 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2766,(R Z5762 u106 106),Z2766,Z2766⟩,⟨Z3750,Z6780,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4067 u78 78) u93 93),Z7078,(R u84 Z181 84)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z4823 u93 93),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u46 Z2141 46),(R Z5422 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3022 57),(R Z5867 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4306,(R Z7382 u99 99),(R u1 Z389 1)⟩,⟨Z1184,(R Z4945 u78 78),Z1184,Z1184⟩,⟨(R u46 Z2304 46),(R (R Z5530 u36 36) u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,Z6252,Z3359,Z3359⟩⟩,⟨⟨Z574,Z4448,Z7731,Z574⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5026 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5651 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R (R (R Z6550 u28 28) u92 92) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z802,Z4666,Z802,Z802⟩,⟨(R Z1787 u36 36),(R Z5312 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2826,(R (R Z5778 u106 106) u127 127),Z2826,Z2826⟩,⟨Z3805,Z6828,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R (R Z6844 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R (R Z807 u78 78) u79 79),Z4682,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5322,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2836,(R Z5783 u106 106),Z2836,Z2836⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4076 u36 36) u78 78),(R (R Z7118 u28 28) u92 92),(R u84 Z187 84)⟩,⟨Z1044,Z4829,Z1044,Z1044⟩,⟨(R u46 Z2154 46),(R Z5428 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3033 57),Z5956,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),(R (R Z7413 u28 28) u92 92),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),(R Z4950 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2342 u110 110),(R (R Z5545 u93 93) u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R Z6276 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z583,Z4464,(R (R Z7738 u28 28) u92 92),Z583⟩,⟨(R u126 Z1539 126),(R Z5032 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2564 52),(R (R Z5666 u36 36) u106 106),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3575,(R (R Z6566 u28 28) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,Z6923,(R u65 Z26 65)⟩,⟨Z869,Z4722,Z869,Z869⟩,⟨(R u102 Z1905 102),(R (R Z5353 u36 36) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2874,Z5800,Z2874,Z2874⟩⟩,⟨⟨(R u102 Z286 102),(R Z4107 u78 78),(R Z7163 u104 104),(R u102 Z286 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4865 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2219,(R Z5448 u36 36),Z2219,Z2219⟩,⟨(R (R Z3123 u92 92) u116 116),Z6038,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z459,Z4352,Z7511,Z459⟩,⟨(R u84 Z1227 84),(R (R (R Z4967 u36 36) u78 78) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2420,(R Z5574 u93 93),Z2420,Z2420⟩,⟨Z3428,(R (R Z6364 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z4560 u106 106),Z7791,Z620⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5048 u78 78),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2625,(R Z5688 u36 36),Z2625,Z2625⟩,⟨Z3619,(R Z6642 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,Z6988,(R u1 Z43 1)⟩,⟨Z908,(R Z4746 u78 78),Z908,Z908⟩,⟨(R u7 Z1987 7),Z5382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z5822 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4215 u106 106),(R (R Z7253 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1124,Z4889,Z1124,Z1124⟩,⟨Z2249,Z5481,Z2249,Z2249⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6130 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R Z4392 u93 93),(R (R (R Z7592 u28 28) u92 92) u104 104),Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4986 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),(R Z5594 u36 36),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3488,Z6448,Z3488,Z3488⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4587 u106 106) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1654 u92 92),(R Z5237 u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2719,(R (R Z5706 u36 36) u127 127),Z2719,Z2719⟩,⟨Z3689,Z6739,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,Z7056,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z4797,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,Z5405,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z5851 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4276 u106 106),Z7339,(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z4930 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2288,(R Z5513 u93 93),Z2288,Z2288⟩,⟨Z3326,(R Z6206 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4424 u36 36),(R Z7653 u99 99),Z550⟩,⟨Z1384,(R (R Z5014 u78 78) u106 106),Z1384,Z1384⟩,⟨Z2507,(R Z5631 u127 127),Z2507,Z2507⟩,⟨Z3528,(R Z6516 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z774,Z4644,Z774,Z774⟩,⟨(R (R Z1735 u36 36) u38 38),Z5287,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u126 Z2800 126),(R (R Z5767 u106 106) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3757,Z6806,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z6871,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4690 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R Z5330 u93 93) u106 106),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2843,(R (R Z5787 u106 106) u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4086 u78 78),(R (R Z7129 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4840 u36 36),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2191,Z5434,Z2191,Z2191⟩,⟨(R u121 Z3048 121),Z5980,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4324 u36 36),(R (R Z7449 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R (R Z4954 u36 36) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2347,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2347,Z2347⟩,⟨Z3385,Z6304,Z3385,Z3385⟩⟩,⟨⟨(R Z593 u92 92),(R Z4478 u36 36),(R (R (R Z7751 u28 28) u92 92) u99 99),(R Z593 u92 92)⟩,⟨Z1553,(R Z5036 u78 78),Z1553,Z1553⟩,⟨Z2605,(R (R Z5670 u36 36) u106 106),Z2605,Z2605⟩,⟨Z3593,Z6580,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z6934,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R Z4730 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1957 102),(R Z5360 u36 36),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2878,(R Z5806 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R Z4112 u78 78),Z7175,(R u7 Z302 7)⟩,⟨Z1105,Z4869,Z1105,Z1105⟩,⟨Z2234,(R Z5465 u106 106),Z2234,Z2234⟩,⟨(R u126 Z3197 126),Z6052,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z469,Z4362,(R (R Z7527 u28 28) u92 92),Z469⟩,⟨(R u57 Z1239 57),(R (R Z4972 u78 78) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2427,(R (R Z5580 u93 93) u127 127),Z2427,Z2427⟩,⟨Z3441,Z6392,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4570 u106 106),(R (R Z7824 u99 99) u104 104),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1614,(R Z5052 u78 78),Z1614,Z1614⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5693 u36 36),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3635,(R Z6656 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u36 36),(R (R Z6997 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z917,(R (R Z4750 u78 78) u127 127),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z5389 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z5830,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,Z7261,(R u71 Z328 71)⟩,⟨Z1128,Z4895,Z1128,Z1128⟩,⟨Z2258,Z5494,Z2258,Z2258⟩,⟨(R u126 Z3303 126),(R Z6150 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z522,(R Z4400 u93 93),Z7597,Z522⟩,⟨Z1331,(R (R (R Z4992 u36 36) u78 78) u106 106),Z1331,Z1331⟩,⟨Z2463,(R Z5609 u106 106),Z2463,Z2463⟩,⟨Z3500,(R Z6468 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4598,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5253 u36 36),Z1659,Z1659⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5755 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3694,(R (R Z6754 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4056 u78 78),Z7064,Z141⟩,⟨(R u84 Z1002 84),Z4810,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2099 57),Z5410,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5856 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4283,(R (R Z7358 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z4937 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2292 u106 106),(R Z5519 u93 93),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3339,Z6218,Z3339,Z3339⟩⟩,⟨⟨Z557,Z4434,(R (R Z7688 u28 28) u92 92),Z557⟩,⟨(R Z1389 u92 92),(R (R Z5018 u78 78) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2522 57),Z5638,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3545,(R (R Z6534 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z778,Z4650,Z778,Z778⟩,⟨(R u102 Z1744 102),Z5301,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2809 126),(R Z5771 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3783,Z6815,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R (R Z6891 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4698,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),(R Z5337 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2854,Z5791,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4091 u78 78),(R (R Z7133 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u93 93),(R Z4847 u36 36),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2197,Z5438,Z2197,Z2197⟩,⟨(R Z3069 u127 127),(R (R Z5992 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4334,(R Z7468 u99 99),(R u65 Z430 65)⟩,⟨Z1217,(R Z4959 u78 78),Z1217,Z1217⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5558 u93 93) u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3412,(R Z6324 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R Z597 u92 92),(R Z4490 u36 36),(R (R Z7756 u28 28) u92 92),(R Z597 u92 92)⟩,⟨Z1560,(R Z5040 u78 78),Z1560,Z1560⟩,⟨Z2611,(R Z5677 u36 36),Z2611,Z2611⟩,⟨Z3609,Z6600,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z6942,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R (R Z4737 u78 78) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5374 u106 106),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u52 Z2897 52),Z5814,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4116 u78 78),Z7193,(R u7 Z306 7)⟩,⟨Z1113,Z4874,Z1113,Z1113⟩,⟨(R Z2239 u99 99),(R Z5469 u106 106),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3203 126),Z6068,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4372 u93 93),(R (R Z7568 u28 28) u92 92),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 Z1265 121),(R (R Z4977 u78 78) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2438,(R (R Z5585 u93 93) u127 127),Z2438,Z2438⟩,⟨Z3447,(R (R Z6410 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨Z654,(R Z4577 u106 106),Z654,Z654⟩,⟨Z1634,(R Z5196 u36 36),Z1634,Z1634⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5698 u36 36),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3645,(R Z6680 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,Z7008,(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4782,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2019 71),Z5394,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z5835,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4252 u127 127),(R (R Z7297 u28 28) u92 92),Z334⟩,⟨(R u7 Z1137 7),Z4901,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2274,(R Z5502 u127 127),Z2274,Z2274⟩,⟨(R Z3315 u127 127),Z6176,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4411 u93 93),Z7622,(R Z540 u79 79)⟩,⟨Z1339,(R (R Z4996 u36 36) u78 78),Z1339,Z1339⟩,⟨Z2487,(R Z5614 u106 106),Z2487,Z2487⟩,⟨Z3506,Z6492,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R Z5268 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2757,(R Z5759 u106 106),Z2757,Z2757⟩,⟨Z3716,Z6767,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4060 u78 78),(R (R Z7072 u28 28) u92 92),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4816 u93 93) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2126 121),(R Z5418 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z5863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4296,Z7367,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z4942 u78 78) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2297 46),(R (R Z5525 u36 36) u93 93),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3353,Z6236,Z3353,Z3353⟩⟩,⟨⟨(R Z569 u28 28),Z4442,(R (R Z7696 u28 28) u92 92),(R Z569 u28 28)⟩,⟨Z1393,(R Z5022 u78 78),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z5646 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3551,Z3551⟩⟩,⟨⟨Z783,Z4662,Z783,Z783⟩,⟨(R u102 Z1757 102),Z5308,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2816 126),(R Z5775 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3800,(R Z6822 u99 99),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z6901,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4708 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1899 102),Z5344,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2863,(R Z5795 u127 127),Z2863,Z2863⟩⟩,⟨⟨Z268,(R Z4099 u78 78),(R Z7140 u104 104),Z268⟩,⟨Z1082,(R Z4861 u106 106),Z1082,Z1082⟩,⟨Z2210,(R (R Z5444 u36 36) u106 106),Z2210,Z2210⟩,⟨(R Z3118 u116 116),(R Z6012 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z450,Z4344,(R (R Z7491 u28 28) u92 92),Z450⟩,⟨Z1223,(R Z4963 u78 78),Z1223,Z1223⟩,⟨Z2402,(R Z5563 u93 93),Z2402,Z2402⟩,⟨Z3420,Z6348,Z3420,Z3420⟩⟩,⟨⟨Z606,(R (R Z4510 u36 36) u127 127),(R Z7769 u99 99),Z606⟩,⟨Z1574,(R Z5044 u78 78),Z1574,Z1574⟩,⟨(R u52 Z2619 52),(R Z5683 u36 36),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3614,Z6628,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,Z6973,(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z4742 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,(R Z5378 u106 106),Z1977,Z1977⟩,⟨(R (R Z2927 u104 104) u116 116),Z5818,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4195,(R (R Z7217 u28 28) u92 92),(R u7 Z315 7)⟩,⟨Z1118,Z4884,Z1118,Z1118⟩,⟨Z2243,Z5473,Z2243,Z2243⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6120,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,(R (R Z4384 u93 93) u106 106),(R (R Z7588 u28 28) u92 92),Z493⟩,⟨(R u121 Z1277 121),(R Z4982 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5590 u36 36),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3470,Z6428,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z661 46),(R Z4582 u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1642,(R Z5212 u106 106),Z1642,Z1642⟩,⟨(R u52 Z2671 52),(R Z5702 u36 36),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3661,Z6698,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,Z7044,(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z4791,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5400,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u121 Z2957 121),Z5841,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4263,(R (R Z7322 u28 28) u92 92),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z4922 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2278,(R Z5508 u127 127),Z2278,Z2278⟩,⟨Z3320,Z6192,Z3320,Z3320⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4419 u93 93) u127 127),(R (R Z7643 u28 28) u92 92),(R Z545 u79 79)⟩,⟨(R Z1363 u28 28),(R (R Z5000 u36 36) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2502 u104 104) u110 110),Z5625,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3522,(R Z6506 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z758,Z4630,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5275 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2767,(R Z5763 u106 106),Z2767,Z2767⟩,⟨Z3752,(R (R Z6783 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4068 u78 78) u93 93),(R (R Z7085 u28 28) u92 92),(R u84 Z183 84)⟩,⟨Z1023,(R Z4824 u93 93),Z1023,Z1023⟩,⟨(R u46 Z2143 46),(R Z5423 u93 93),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3029 57),(R Z5868 u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u127 127),Z7384,(R u1 Z392 1)⟩,⟨Z1191,(R Z4946 u78 78),Z1191,Z1191⟩,⟨Z2310,(R (R (R Z5531 u36 36) u93 93) u127 127),Z2310,Z2310⟩,⟨Z3372,(R (R Z6256 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z576,Z4452,(R (R (R Z7734 u28 28) u92 92) u99 99),Z576⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5027 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z5652 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,(R (R (R Z6552 u28 28) u92 92) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z803,(R Z4670 u127 127),Z803,Z803⟩,⟨(R Z1788 u36 36),Z5314,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2827,(R Z5779 u106 106),Z2827,Z2827⟩,⟨Z3806,Z6830,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R (R Z6847 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R (R Z808 u78 78) u79 79),Z4683,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5324,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2839,(R Z5784 u106 106),Z2839,Z2839⟩⟩,⟨⟨Z189,(R (R Z4082 u78 78) u106 106),Z7119,Z189⟩,⟨Z1046,Z4835,Z1046,Z1046⟩,⟨(R Z2160 u58 58),(R Z5429 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3034 57),Z5964,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4318,(R Z7418 u104 104),(R u65 Z415 65)⟩,⟨Z1206,(R (R Z4951 u78 78) u127 127),Z1206,Z1206⟩,⟨(R Z2344 u110 110),(R (R Z5546 u93 93) u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,Z6284,Z3380,Z3380⟩⟩,⟨⟨Z585,(R Z4468 u127 127),(R (R Z7740 u28 28) u92 92),Z585⟩,⟨(R u126 Z1541 126),(R Z5033 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2576 52),(R (R Z5667 u36 36) u106 106),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3579,(R (R Z6568 u28 28) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,Z6926,(R u65 Z27 65)⟩,⟨Z873,Z4724,Z873,Z873⟩,⟨Z1911,(R Z5355 u36 36),Z1911,Z1911⟩,⟨(R Z2875 u127 127),Z5802,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4108 u78 78),Z7167,(R u102 Z289 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4866 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2221,(R Z5449 u36 36),Z2221,Z2221⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6042,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z461,Z4356,Z7518,Z461⟩,⟨Z1228,(R (R (R Z4969 u78 78) u93 93) u106 106),Z1228,Z1228⟩,⟨Z2423,(R (R Z5576 u93 93) u127 127),Z2423,Z2423⟩,⟨Z3430,Z6368,Z3430,Z3430⟩⟩,⟨⟨Z621,(R Z4562 u106 106),Z7793,Z621⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5049 u78 78),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2632,(R Z5690 u36 36),Z2632,Z2632⟩,⟨Z3620,(R Z6644 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R (R Z6992 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z909,(R Z4747 u78 78),Z909,Z909⟩,⟨(R u7 Z1990 7),Z5383,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z5827 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4216 u106 106),(R (R Z7254 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1125,Z4891,Z1125,Z1125⟩,⟨Z2252,Z5483,Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6132 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z517,(R Z4394 u93 93),(R (R Z7593 u28 28) u92 92),Z517⟩,⟨Z1319,(R Z4988 u78 78),Z1319,Z1319⟩,⟨(R u46 Z2458 46),(R Z5596 u36 36),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3489,Z6452,Z3489,Z3489⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4588 u106 106) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1655 u92 92),(R (R Z5248 u36 36) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2735,(R (R Z5707 u36 36) u127 127),Z2735,Z2735⟩,⟨Z3690,Z6744,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u127 127),(R (R Z7058 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z4798 u127 127),Z969,Z969⟩,⟨(R u57 Z2086 57),Z5406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z5852 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4278,Z7342,(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z4931 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2289 u106 106),(R Z5515 u93 93),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3328,(R Z6208 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4430 u106 106),Z7654,Z551⟩,⟨Z1385,(R (R Z5015 u78 78) u106 106),Z1385,Z1385⟩,⟨(R u57 Z2509 57),Z5632,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6520,Z3530,Z3530⟩⟩,⟨⟨Z775,(R Z4646 u127 127),Z775,Z775⟩,⟨(R (R Z1738 u36 36) u38 38),Z5290,(R (R Z1738 u36 36) u38 38),(R (R Z1738 u36 36) u38 38)⟩,⟨(R u126 Z2803 126),(R Z5768 u106 106),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3763,(R (R Z6808 u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,Z6882,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4691 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5332 u93 93),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2848,(R (R Z5788 u106 106) u127 127),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4087 u78 78),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z4842 u36 36),Z1072,Z1072⟩,⟨Z2193,Z5435,Z2193,Z2193⟩,⟨(R u121 Z3058 121),Z5984,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4330 u106 106),(R (R Z7452 u28 28) u92 92),(R u65 Z424 65)⟩,⟨Z1212,(R (R Z4956 u78 78) u106 106),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5551 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3386,(R (R Z6310 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z594,(R Z4482 u36 36),(R (R (R Z7753 u28 28) u92 92) u99 99),Z594⟩,⟨Z1554,(R Z5037 u78 78),Z1554,Z1554⟩,⟨(R Z2607 u116 116),(R (R (R Z5671 u36 36) u106 106) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3594,(R Z6584 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z6935,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4732 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1960 102),(R Z5361 u36 36),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u52 Z2884 52),Z5808,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4113 u78 78),Z7179,(R u7 Z303 7)⟩,⟨Z1107,Z4870,Z1107,Z1107⟩,⟨(R Z2236 u99 99),(R Z5466 u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3199 126),Z6056,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z480,Z4364,(R Z7532 u99 99),Z480⟩,⟨(R u57 Z1242 57),(R (R Z4973 u78 78) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2428,(R Z5581 u93 93),Z2428,Z2428⟩,⟨Z3443,Z6400,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z4571 u106 106),(R (R Z7826 u99 99) u104 104),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5054 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z5695 u36 36),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3641,Z6664,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u106 106),(R (R Z7000 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z935,Z4768,Z935,Z935⟩,⟨(R u7 Z1996 7),Z5390,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z5831 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4240,Z7294,(R u71 Z329 71)⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨Z2261,Z5496,Z2261,Z2261⟩,⟨(R u126 Z3304 126),Z6166,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z523,(R Z4404 u93 93),Z7602,Z523⟩,⟨(R Z1336 u92 92),(R (R Z4993 u36 36) u78 78),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u46 Z2467 46),(R Z5610 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3501,Z6472,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z4599,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5254 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5756 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3696,Z6758,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4057 u78 78),Z7069,(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4812 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2121 121),(R Z5411 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5860,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4284,(R Z7363 u99 99),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R (R Z4938 u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2293,(R (R Z5520 u93 93) u127 127),Z2293,Z2293⟩,⟨Z3341,Z6224,Z3341,Z3341⟩⟩,⟨⟨Z559,Z4436,(R (R Z7691 u28 28) u92 92),Z559⟩,⟨(R Z1390 u92 92),(R (R Z5019 u78 78) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2535 121),Z5640,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R (R Z6536 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z779,Z4651,Z779,Z779⟩,⟨(R u102 Z1750 102),Z5304,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z5772 u106 106),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3793,Z6817,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z6892,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),(R (R Z5339 u93 93) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z5792,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4092 u78 78),(R (R Z7134 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R Z4848 u36 36) u127 127),Z1076,Z1076⟩,⟨Z2198,Z5440,Z2198,Z2198⟩,⟨Z3071,Z5996,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R Z7474 u104 104),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R Z4960 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5559 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3413,Z6328,Z3413,Z3413⟩⟩,⟨⟨(R Z598 u92 92),(R Z4502 u36 36),(R (R Z7763 u28 28) u92 92),(R Z598 u92 92)⟩,⟨Z1563,(R (R Z5041 u78 78) u127 127),Z1563,Z1563⟩,⟨(R Z2612 u116 116),(R Z5678 u36 36),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3610,(R Z6602 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3974 u78 78),Z6955,(R u1 Z36 1)⟩,⟨Z899,(R Z4738 u78 78),Z899,Z899⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5375 u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2913,(R Z5815 u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4119 u78 78) u127 127),Z7196,(R u7 Z309 7)⟩,⟨Z1114,Z4876,Z1114,Z1114⟩,⟨(R Z2240 u99 99),(R Z5470 u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3204 126),(R Z6076 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4376 u36 36) u93 93),(R Z7571 u99 99),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2449 u79 79),(R (R Z5586 u93 93) u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3454,(R (R Z6412 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u46 Z656 46),(R Z4579 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1635,(R Z5198 u106 106),Z1635,Z1635⟩,⟨(R Z2665 u99 99),(R Z5699 u36 36),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3647,(R Z6688 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,Z7037,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z4785 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),Z5395,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),(R Z5836 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4255,Z7298,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z4902 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2275,(R Z5505 u127 127),Z2275,Z2275⟩,⟨Z3317,Z6184,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),(R Z4412 u93 93),(R (R Z7633 u28 28) u92 92),(R Z541 u79 79)⟩,⟨(R Z1340 u92 92),(R (R Z4997 u36 36) u78 78),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2490,(R Z5615 u106 106),Z2490,Z2490⟩,⟨Z3517,(R (R Z6494 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5269 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R (R Z5760 u106 106) u127 127),Z2758,Z2758⟩,⟨Z3722,Z6770,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4063 u78 78),Z7073,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4817 u93 93),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u121 Z2128 121),(R (R Z5419 u36 36) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z5864,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4303,Z7369,(R Z386 u104 104)⟩,⟨(R u71 Z1175 71),(R Z4943 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2299 46),(R (R Z5527 u36 36) u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3355,Z6244,Z3355,Z3355⟩⟩,⟨⟨(R Z572 u28 28),Z4443,Z7702,(R Z572 u28 28)⟩,⟨Z1461,(R Z5023 u78 78),Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z5648,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R (R Z6546 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z784,Z4663,Z784,Z784⟩,⟨(R Z1762 u106 106),Z5310,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z5776 u106 106),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3801,Z6823,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z6919,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1900 102),Z5345,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2864,Z5796,Z2864,Z2864⟩⟩,⟨⟨(R Z269 u38 38),(R Z4100 u78 78),Z7141,(R Z269 u38 38)⟩,⟨Z1088,(R Z4862 u106 106),Z1088,Z1088⟩,⟨Z2212,(R Z5445 u36 36),Z2212,Z2212⟩,⟨(R (R Z3119 u92 92) u116 116),Z6016,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z452,Z4347,Z7492,Z452⟩,⟨Z1224,(R Z4964 u78 78),Z1224,Z1224⟩,⟨Z2404,(R (R Z5565 u93 93) u127 127),Z2404,Z2404⟩,⟨Z3422,Z6352,Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R Z4512 u36 36) u127 127),Z7775,Z609⟩,⟨Z1584,(R Z5045 u78 78),Z1584,Z1584⟩,⟨(R u52 Z2620 52),(R Z5684 u36 36),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3615,(R Z6632 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3988,Z6978,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z4743 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1981 7),(R Z5379 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2928 u104 104),Z5819,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4199 u93 93),(R (R Z7248 u28 28) u92 92),(R u7 Z317 7)⟩,⟨Z1119,Z4886,Z1119,Z1119⟩,⟨Z2245,Z5478,Z2245,Z2245⟩,⟨Z3231,Z6124,Z3231,Z3231⟩⟩,⟨⟨Z496,(R Z4386 u93 93),(R (R Z7589 u28 28) u92 92),Z496⟩,⟨Z1288,(R Z4983 u78 78),Z1288,Z1288⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5591 u36 36),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3471,(R Z6432 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4583 u106 106),Z663,Z663⟩,⟨Z1646,(R Z5222 u93 93),Z1646,Z1646⟩,⟨(R u52 Z2677 52),(R Z5703 u36 36),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3663,Z6708,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R Z7046 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z4793,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2054 u38 38),Z5401,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2958 121),(R Z5842 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4268 u36 36),Z7323,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z4925 u36 36) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,(R (R Z5509 u36 36) u93 93),Z2285,Z2285⟩,⟨Z3321,(R (R Z6194 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z546,(R (R Z4420 u93 93) u127 127),(R (R Z7646 u28 28) u92 92),Z546⟩,⟨(R Z1364 u28 28),(R (R (R Z5001 u36 36) u78 78) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2503 u110 110),Z5626,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3524,(R Z6508 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z764,Z4632,Z764,Z764⟩,⟨(R u65 Z1704 65),(R (R Z5276 u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2769,(R Z5764 u106 106),Z2769,Z2769⟩,⟨Z3753,Z6784,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4071 u78 78),(R (R Z7097 u28 28) u92 92),(R u84 Z184 84)⟩,⟨Z1032,(R (R Z4825 u93 93) u127 127),Z1032,Z1032⟩,⟨(R u46 Z2147 46),(R Z5424 u93 93),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3030 57),Z5869,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4311 u127 127),Z7387,(R u1 Z395 1)⟩,⟨Z1196,(R Z4947 u78 78),Z1196,Z1196⟩,⟨Z2313,(R (R Z5542 u93 93) u106 106),Z2313,Z2313⟩,⟨Z3373,Z6260,Z3373,Z3373⟩⟩,⟨⟨Z577,Z4456,(R (R Z7735 u28 28) u92 92),Z577⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5029 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R (R Z5663 u36 36) u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R (R Z6554 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z804,(R Z4672 u127 127),Z804,Z804⟩,⟨(R Z1790 u36 36),(R Z5315 u36 36),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2830,(R Z5780 u106 106),Z2830,Z2830⟩,⟨Z3809,(R (R Z6839 u28 28) u92 92),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z6850,(R u1 Z7 1)⟩,⟨(R Z809 u79 79),Z4686,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5327 u93 93),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2840,(R (R Z5785 u106 106) u127 127),Z2840,Z2840⟩⟩,⟨⟨Z194,(R (R Z4083 u78 78) u106 106),Z7124,Z194⟩,⟨Z1049,(R Z4837 u127 127),Z1049,Z1049⟩,⟨Z2189,(R Z5431 u36 36),Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z5968,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R (R Z7444 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R (R Z4952 u78 78) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2345 u110 110),(R (R Z5548 u93 93) u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,Z6292,Z3382,Z3382⟩⟩,⟨⟨Z587,(R (R Z4474 u36 36) u106 106),(R (R (R Z7748 u28 28) u92 92) u99 99),Z587⟩,⟨(R u126 Z1544 126),(R Z5034 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5668 u36 36) u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,Z6572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z6928,(R u65 Z28 65)⟩,⟨Z882,(R Z4726 u127 127),Z882,Z882⟩,⟨Z1914,(R Z5356 u36 36),Z1914,Z1914⟩,⟨(R Z2876 u127 127),Z5804,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4109 u78 78),Z7169,(R u102 Z292 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4867 u106 106) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2222,(R Z5452 u36 36),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6044,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z462,Z4359,(R (R Z7522 u28 28) u92 92),Z462⟩,⟨Z1232,(R (R Z4970 u78 78) u93 93),Z1232,Z1232⟩,⟨Z2425,(R Z5577 u93 93),Z2425,Z2425⟩,⟨Z3433,(R Z6376 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z623,(R Z4567 u106 106),Z7795,Z623⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5050 u78 78) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2652,(R Z5691 u36 36),Z2652,Z2652⟩,⟨Z3632,(R Z6650 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4000,(R (R Z6995 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z910,(R Z4748 u78 78),Z910,Z910⟩,⟨(R u7 Z1992 7),Z5384,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z5828,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R (R Z7256 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1126,Z4892,Z1126,Z1126⟩,⟨Z2254,Z5486,Z2254,Z2254⟩,⟨(R u126 Z3301 126),(R Z6142 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z518,(R Z4396 u93 93),(R (R Z7594 u28 28) u92 92),Z518⟩,⟨Z1320,(R Z4989 u78 78),Z1320,Z1320⟩,⟨Z2459,(R (R Z5597 u36 36) u127 127),Z2459,Z2459⟩,⟨Z3491,(R (R Z6456 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),Z4590,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u92 92),(R Z5249 u36 36),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5753 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3691,Z6748,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u127 127),Z7059,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R Z4799 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2095 57),(R Z5407 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z5854,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4279,(R (R Z7353 u28 28) u92 92),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z4934 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2290 u106 106),(R Z5516 u93 93),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,Z6212,Z3333,Z3333⟩⟩,⟨⟨Z553,(R Z4431 u106 106),Z7659,Z553⟩,⟨Z1386,(R (R Z5016 u78 78) u106 106),Z1386,Z1386⟩,⟨(R u57 Z2512 57),Z5633,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6524,Z3531,Z3531⟩⟩,⟨⟨Z776,(R Z4648 u127 127),Z776,Z776⟩,⟨(R u102 Z1739 102),(R Z5291 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5769 u106 106),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3776,Z6809,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z6888,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4692 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5334 u93 93),Z1871,Z1871⟩,⟨Z2850,Z5789,Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4088 u78 78),(R (R Z7131 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u93 93),(R Z4844 u36 36),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2194,Z5436,Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z5988,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4331 u106 106),Z7457,(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z4957 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5553 u93 93),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3388,(R (R Z6312 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z595 u92 92),(R Z4485 u36 36),(R (R (R Z7754 u28 28) u92 92) u104 104),(R Z595 u92 92)⟩,⟨Z1557,(R Z5038 u78 78),Z1557,Z1557⟩,⟨(R Z2608 u116 116),(R Z5673 u36 36),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3596,Z6592,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z6937,(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z4734 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1969 102),(R (R Z5362 u36 36) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2885 52),Z5809,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4114 u78 78),Z7189,(R u7 Z304 7)⟩,⟨Z1108,Z4871,Z1108,Z1108⟩,⟨(R Z2237 u99 99),(R Z5467 u106 106),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3200 126),(R (R Z6062 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4368 u127 127),Z7533,(R Z487 u78 78)⟩,⟨(R u57 Z1244 57),(R (R Z4974 u78 78) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2429,(R (R Z5583 u93 93) u127 127),Z2429,Z2429⟩,⟨Z3445,Z6404,Z3445,Z3445⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4575 u106 106),(R Z7831 u99 99),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5055 u78 78) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5696 u36 36),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3642,Z6672,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u106 106),Z7003,(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R Z4772 u36 36),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1997 7),Z5391,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z5832,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4244,Z7295,(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4898,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2268 u36 36),(R Z5498 u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3305 126),Z6168,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z529,(R Z4407 u93 93),Z7604,Z529⟩,⟨(R Z1337 u92 92),(R (R Z4994 u36 36) u78 78),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u46 Z2469 46),(R Z5611 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3503,(R Z6476 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5256 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2745 u61 61),(R Z5757 u106 106),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3707,Z6761,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4058 u78 78),Z7070,(R Z163 u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4813 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2123 121),Z5415,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5861 u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4286,Z7364,(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z4939 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2294 u106 106),(R (R (R Z5522 u36 36) u93 93) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3351,Z6232,Z3351,Z3351⟩⟩,⟨⟨Z561,Z4440,(R (R (R Z7692 u28 28) u92 92) u104 104),Z561⟩,⟨(R Z1391 u92 92),(R (R (R Z5020 u78 78) u106 106) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2538 121),(R Z5642 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,(R (R Z6538 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z780,Z4654,Z780,Z780⟩,⟨(R u102 Z1751 102),Z5305,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 Z2813 126),(R (R Z5773 u106 106) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3795,(R (R Z6819 u28 28) u92 92),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z6894 u99 99),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z5340 u36 36),Z1897,Z1897⟩,⟨Z2857,Z5793,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4095 u78 78),(R (R Z7136 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4859 u106 106),Z1077,Z1077⟩,⟨Z2202,Z5441,Z2202,Z2202⟩,⟨(R u52 Z3079 52),(R Z6004 u99 99),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z436,Z4342,Z7476,Z436⟩,⟨(R u84 Z1220 84),(R Z4961 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5561 u93 93),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3415,(R Z6332 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z599,(R Z4506 u36 36),(R (R Z7765 u28 28) u92 92),Z599⟩,⟨Z1566,(R Z5042 u78 78),Z1566,Z1566⟩,⟨Z2613,(R (R Z5679 u36 36) u127 127),Z2613,Z2613⟩,⟨Z3611,(R Z6604 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u78 78),(R (R Z6961 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z4739 u36 36) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5376 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z5816 u127 127),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4120 u78 78) u127 127),Z7199,(R u7 Z310 7)⟩,⟨Z1115,(R Z4882 u127 127),Z1115,Z1115⟩,⟨(R Z2241 u99 99),(R Z5471 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3206 126),(R Z6084 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4382 u93 93) u106 106),Z7577,(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z4979 u36 36) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5588 u36 36) u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3458,Z6416,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4580 u106 106),Z657,Z657⟩,⟨Z1640,Z5202,Z1640,Z1640⟩,⟨(R u52 Z2667 52),(R Z5700 u36 36),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3649,Z6690,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,Z7039,(R u65 Z69 65)⟩,⟨Z943,(R Z4787 u36 36),Z943,Z943⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5396 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2955 121),(R Z5837 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4259 u93 93),Z7303,(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z4903 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2276,Z5506,Z2276,Z2276⟩,⟨Z3318,Z6188,Z3318,Z3318⟩⟩,⟨⟨Z543,(R Z4414 u93 93),Z7639,Z543⟩,⟨Z1341,(R (R Z4998 u36 36) u78 78),Z1341,Z1341⟩,⟨Z2499,(R (R Z5616 u106 106) u127 127),Z2499,Z2499⟩,⟨Z3519,(R (R Z6496 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R Z4618 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5270 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z5761 u106 106),Z2761,Z2761⟩,⟨Z3727,Z6776,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4064 u78 78),(R Z7075 u99 99),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z4818 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z2131 u106 106),(R (R Z5421 u93 93) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3021 57),Z5866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4304,(R Z7377 u99 99),Z387⟩,⟨Z1182,(R Z4944 u78 78),Z1182,Z1182⟩,⟨(R u46 Z2300 46),(R (R Z5529 u36 36) u93 93),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3357,Z6248,Z3357,Z3357⟩⟩,⟨⟨Z573,Z4444,Z7704,Z573⟩,⟨Z1464,(R Z5024 u78 78),Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z5650,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R (R Z6548 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z801,Z4664,Z801,Z801⟩,⟨Z1779,(R Z5311 u127 127),Z1779,Z1779⟩,⟨Z2825,(R Z5777 u106 106),Z2825,Z2825⟩,⟨Z3803,Z6826,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z6920,(R u65 Z23 65)⟩,⟨Z859,Z4716,Z859,Z859⟩,⟨(R u102 Z1902 102),Z5347,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2872 u127 127),Z5797,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4103 u78 78),Z7144,(R Z270 u38 38)⟩,⟨(R Z1097 u30 30),(R Z4863 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2213,(R Z5446 u36 36),Z2213,Z2213⟩,⟨(R Z3120 u92 92),Z6020,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z453,Z4348,(R (R Z7502 u28 28) u92 92),Z453⟩,⟨(R u84 Z1225 84),(R (R Z4965 u78 78) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2407,(R Z5566 u93 93),Z2407,Z2407⟩,⟨Z3425,Z6360,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4554 u106 106),(R Z7776 u99 99),Z615⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5046 u78 78) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u52 Z2621 52),(R (R Z5686 u36 36) u127 127),(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3616,(R (R Z6634 u99 99) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,Z6981,(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z4744 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1984 7),(R Z5380 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2929 u104 104) u116 116),Z5820,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4200 u93 93),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u71 Z318 71)⟩,⟨Z1121,Z4887,Z1121,Z1121⟩,⟨Z2246,Z5479,Z2246,Z2246⟩,⟨(R (R Z3232 u61 61) u64 64),Z6126,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4388 u93 93),(R (R (R Z7590 u28 28) u92 92) u99 99),Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4984 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R Z5592 u36 36),Z2454,Z2454⟩,⟨Z3472,Z6436,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z665 46),(R Z4584 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1652,(R Z5227 u93 93),Z1652,Z1652⟩,⟨(R u52 (R (R Z2689 u20 20) u36 36) 52),(R (R Z5704 u36 36) u127 127),(R u52 (R (R Z2689 u20 20) u36 36) 52),(R u52 (R (R Z2689 u20 20) u36 36) 52)⟩,⟨Z3665,Z6722,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,Z7049,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z4794,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2055 u36 36),(R Z5402 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2959 121),Z5844,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4274 u106 106),(R (R Z7333 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z4927 u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2286,(R (R Z5511 u93 93) u106 106),Z2286,Z2286⟩,⟨Z3322,(R (R Z6196 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z547,(R Z4421 u36 36),(R (R Z7648 u28 28) u92 92),Z547⟩,⟨(R Z1365 u28 28),(R (R Z5012 u78 78) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5627,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3525,Z6512,Z3525,Z3525⟩⟩,⟨⟨Z770,Z4636,Z770,Z770⟩,⟨Z1712,Z5278,Z1712,Z1712⟩,⟨Z2770,(R Z5765 u106 106),Z2770,Z2770⟩,⟨Z3754,(R Z6786 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z185,(R Z4072 u78 78),Z7098,Z185⟩,⟨Z1034,(R Z4826 u36 36),Z1034,Z1034⟩,⟨(R u46 Z2149 46),(R Z5425 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3031 57),(R Z5871 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4312 u127 127),Z7394,(R u1 Z396 1)⟩,⟨Z1197,(R Z4948 u78 78),Z1197,Z1197⟩,⟨Z2332,(R (R Z5543 u93 93) u106 106),Z2332,Z2332⟩,⟨Z3375,(R Z6268 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z579,Z4459,(R (R (R Z7736 u28 28) u92 92) u104 104),Z579⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5030 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2556,(R (R Z5664 u36 36) u106 106),Z2556,Z2556⟩,⟨Z3572,(R (R Z6558 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4674,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1791,(R Z5317 u106 106),Z1791,Z1791⟩,⟨Z2832,(R Z5781 u106 106),Z2832,Z2832⟩,⟨Z3818,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35658 ok35658)
