import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119852807651339) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 94563771777068) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874766004360) (lf 891789700288266252) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 3383707) (lf 7453223278585886048278) (lf 3383707) (lf 3383707))) (node (node (lf 352267) (lf 123159530496084) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 116554944118836) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775720983) (lf 1103509463061299236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309873) (lf 6494019616045590200356) (lf 3309873) (lf 3309873))) (node (node (lf 10403094675) (lf 85768752398364) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8456536118) (lf 3691421747) (lf 3691421747)) (node (lf 15034212570) (lf 8191029983444245594120) (lf 15034212570) (lf 15034212570)) (node (lf 3391845) (lf 936859785516154954) (lf 3391845) (lf 3391845))) (node (node (lf 102815008792731) (lf 94564845453352) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421857) (lf 123159530225748) (lf 106115691421857) (lf 106115691421857)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059)) (lf 85771235917852))) (node (node (node (lf 1597573) (lf 116553870131211) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 954857685714108460) (lf 106113677893777) (lf 106113677893777)) (node (lf 12249124504285802479684) (lf 1103500665894404116) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 3178773) (lf 7969849206241004863510) (lf 3178773) (lf 3178773))) (node (node (lf 774698310208405636) (lf 9060532310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994466657705893576714) (lf 15033221172) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15101272277) (lf 1103490772168654896) (lf 15101272277) (lf 15101272277)) (node (lf 3506491) (lf 8191246171619522560036) (lf 3506491) (lf 3506491))) (node (node (lf 14295408787) (lf 837755296490635292) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 1116994970223034426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1013431976446263456) (lf 828759097586614280) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506547) (lf 8191291226307494019142) (lf 3506547) (lf 3506547))) (node (node (lf 18143888187405) (lf 5771804712) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 136347495727190) (lf 6644359235) (lf 6644359235)) (node (lf 958565) (lf 1044936278015803404) (lf 958565) (lf 958565)) (lf 102263909990440))) (node (node (node (lf 4630618117) (lf 9060728886) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1116987273641771052) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 1103500666028621846) (lf 1728595) (lf 1728595)) (node (lf 3440925) (lf 7305631313796454940698) (lf 3440925) (lf 3440925))) (node (node (lf 1302663) (lf 15033491556) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 1116994970222805046) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122610379350219) (lf 1103490773108179006) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244363) (lf 936849888703545382) (lf 3244363) (lf 3244363))) (node (node (lf 12416376981) (lf 864776898818342940) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844221098) (lf 1008922877649125440) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731273482311) (lf 7010429357724455305228) (lf 57731273482311) (lf 57731273482311)) (lf 3506557)) (node (node (lf 88521223348365) (lf 105559827677224) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 136354475212900) (lf 1630279) (lf 1630279)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929)) (lf 9328967720))) (node (node (node (lf 581639) (lf 954868683447631936) (lf 581639) (lf 581639)) (node (lf 11544076450) (lf 123157785034804) (lf 11544076450) (lf 11544076450)) (node (lf 102762974726248130400632852) (lf 1103496268653133856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3457321) (lf 7969849208440028119066) (lf 3457321) (lf 3457321))) (node (node (lf 14026940557) (lf 9329164388) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 15033090102) (lf 4228259887) (lf 4228259887)) (node (lf 761941) (lf 1103500669920936016) (lf 761941) (lf 761941)) (node (lf 3227993) (lf 7969849220534656024624) (lf 3227993) (lf 3227993))) (node (node (lf 14564139169) (lf 123155772129308) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956079) (lf 123158188245056) (lf 69823350956079) (lf 69823350956079)) (node (lf 893029) (lf 6493947545257412608012) (lf 893029) (lf 893029)) (lf 85765396856843)) (node (node (lf 4228128799) (lf 119853479051304) (lf 4228128799) (lf 4228128799)) (node (lf 15637995657) (lf 1103473177297993736) (lf 15637995657) (lf 15637995657)) (node (lf 2007229) (lf 7969732111551181389844) (lf 2007229) (lf 2007229)) (lf 123156845395979)))) (node (node (node (node (lf 548869) (lf 6711312395) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 1116987273641361452) (lf 35736342732817) (lf 35736342732817)) (node (lf 12175256455500754599946) (lf 1103509461450686476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3260681) (lf 7969741119849947774998) (lf 3260681) (lf 3260681))) (node (node (lf 1400971) (lf 116555078336523) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 119852807929908) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 101166210834470) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 774704904525938716) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 7822284280641524072506) (lf 3959873587) (lf 3959873587)) (node (lf 14967062686) (lf 6125057697579801018376) (lf 14967062686) (lf 14967062686)) (node (lf 3539301) (lf 7305793463174249873470) (lf 3539301) (lf 3539301))) (node (node (lf 120409073885339) (lf 105557411659816) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171361) (lf 1117009263874310228) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267)) (lf 1116978478823964700))) (node (node (node (lf 1204363) (lf 9328836662) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 123156845740076) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 1103466581167652886) (lf 5436465227) (lf 5436465227)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 253969) (lf 136348770959446) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 136347495727156) (lf 12550774955) (lf 12550774955)) (node (lf 16711950553) (lf 1103503966308384816) (lf 16711950553) (lf 16711950553)) (node (lf 3408193) (lf 8191291207615796346916) (lf 3408193) (lf 3408193))) (node (node (lf 14295408773) (lf 123155771736092) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 123157785378874) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 1044936277747367944) (lf 6778806307) (lf 6778806307)) (node (lf 3424633) (lf 8191291228506517274698) (lf 3424633) (lf 3424633))) (node (node (lf 10478164982626875817996) (lf 6845546536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235326147) (lf 136347898544214) (lf 15235326147) (lf 15235326147)) (node (lf 2007253) (lf 7674755338759085572108) (lf 2007253) (lf 2007253)) (lf 116553870016523))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 105557411676212) (lf 29139809902627) (lf 29139809902627)) (node (lf 5839151171) (lf 1103478676064174106) (lf 5839151171) (lf 5839151171)) (node (lf 3178785) (lf 6272631660065350516762) (lf 3178785) (lf 3178785))) (node (node (lf 2214731789) (lf 15033221131) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 123158187737142) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245066907) (lf 1103496271069052996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457357) (lf 7305766428382346068006) (lf 3457357) (lf 3457357))) (node (node (lf 14563942551) (lf 9150539909450900865052) (lf 14563942551) (lf 14563942551)) (node (lf 855786745484361882) (lf 954868682575216704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400238713586335814) (lf 7674512144379207122956) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408255)) (node (node (lf 121506840682637) (lf 116554004594728) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 136354475262072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1693419988130267224) (lf 828750302298767380) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 9329164328))) (node (node (node (lf 1630343) (lf 123158187737099) (lf 1630343) (lf 1630343)) (node (lf 11544076420) (lf 102263037575220) (lf 11544076420) (lf 11544076420)) (node (lf 117112149942421) (lf 1103473179177041956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244331) (lf 6272631663363885400096) (lf 3244331) (lf 3244331))) (node (node (lf 11879587985) (lf 136347898544139) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8456421430) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 1103509466550960216) (lf 14832853205) (lf 14832853205)) (node (lf 3391835) (lf 8191246178216592326704) (lf 3391835) (lf 3391835))) (node (node (lf 972878685320429716) (lf 1116978477548732444) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405471) (lf 1116998268758048832) (lf 106115691405471) (lf 106115691405471)) (node (lf 1908913) (lf 7305604284502109274124) (lf 1908913) (lf 1908913)) (lf 837755301926486044)) (node (node (lf 6375596059) (lf 15033221160) (lf 6375596059) (lf 6375596059)) (node (lf 15638143173) (lf 1103490769484300296) (lf 15638143173) (lf 15638143173)) (node (lf 1720444884832141374) (lf 8560145015501272629268) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 94564845453323)))) (node (node (node (node (lf 286739) (lf 136347495333899) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 8043618180232095678508) (lf 10805829789) (lf 10805829789)) (node (lf 5436432397) (lf 1103473178103300116) (lf 5436432397) (lf 5436432397)) (node (lf 3244301) (lf 8191147084731138834454) (lf 3244301) (lf 3244301))) (node (node (lf 3020005381) (lf 116556688949259) (lf 3020005381) (lf 3020005381)) (node (lf 57727649128457) (lf 136347495612468) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777753) (lf 1103496269055787046) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 882806693040783396) (lf 3408183) (lf 3408183))) (node (node (lf 29139004465171) (lf 864776894657495068) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 864793389747929146) (lf 12550824083) (lf 12550824083)) (node (lf 123710025179345) (lf 7010501413119470108680) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457383) (lf 8560181067388035842110) (lf 3457383) (lf 3457383))) (node (node (lf 6862900449933387776138) (lf 15032811560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 869299194305118368) (lf 1117009264277127252) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023635) (lf 8560027917512914272268) (lf 2023635) (lf 2023635)) (lf 94567328481320))) (node (node (node (lf 1597587) (lf 15032827915) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 981879283478380588) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 1103475377260806166) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 8560262110191096102934) (lf 3326231) (lf 3326231))) (node (node (lf 385035) (lf 123159933182042) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 136347898544180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7010528451209908797478) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856606773254) (lf 7084387479601361141788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 102261427306554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859747) (lf 5534689831825006821388) (lf 1859747) (lf 1859747)) (lf 3539321)) (node (node (lf 88521223397517) (lf 954865381221548072) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 123159933075546) (lf 14161633475) (lf 14161633475)) (node (lf 8121147479) (lf 8559964871516177481748) (lf 8121147479) (lf 8121147479)) (lf 119856096297000))) (node (node (node (lf 11074117765) (lf 102261292744715) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 15032827956) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698569923) (lf 1103503964831989786) (lf 14698569923) (lf 14698569923)) (node (lf 3326241) (lf 8560027925209495666714) (lf 3326241) (lf 3326241))) (node (node (lf 3288473609) (lf 15033491582) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 116554004594742) (lf 103915728511117) (lf 103915728511117)) (node (lf 999920078253867162) (lf 1103509465208782916) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260753) (lf 7305793449980110340134) (lf 3260753) (lf 3260753))) (node (node (lf 10805747849) (lf 85768752775196) (lf 10805747849) (lf 10805747849)) (node (lf 12953559213) (lf 105559962075200) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 5682272791614206427148) (lf 66527500755045) (lf 66527500755045)) (lf 9060024331)) (node (node (lf 8117288054694580748428) (lf 116555078336552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564253893) (lf 136347898544230) (lf 14564253893) (lf 14564253893)) (node (lf 1040507) (lf 7969714097152671875092) (lf 1040507) (lf 1040507)) (lf 94567328563244))) (node (node (node (lf 9740061023700435124228) (lf 105562176798784) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 123158187737140) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 101166076616740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440941) (lf 8560145022098342395936) (lf 3440941) (lf 3440941))) (node (node (lf 1204243) (lf 85765531172892) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1117012562409111606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803997) (lf 5903588682303826657288) (lf 14832803997) (lf 14832803997)) (node (lf 3539291) (lf 972881985465417790) (lf 3539291) (lf 3539291))) (node (node (lf 1269787) (lf 1116978477951549468) (lf 1269787) (lf 1269787)) (node (lf 12886466718) (lf 116554944135252) (lf 12886466718) (lf 12886466718)) (node (lf 1007735) (lf 6051252709085342334988) (lf 1007735) (lf 1007735)) (lf 85767678558219)) (node (node (lf 10805829787) (lf 136347495727144) (lf 10805829787) (lf 10805829787)) (node (lf 14564335753) (lf 1103509461182251016) (lf 14564335753) (lf 14564335753)) (node (lf 3227907) (lf 7674755343157132083220) (lf 3227907) (lf 3227907)) (lf 94567329153068)))) (node (node (node (node (lf 1106053) (lf 102258474139659) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 864785693166534700) (lf 15100813471) (lf 15100813471)) (node (lf 5436383245) (lf 1103486372243030036) (lf 5436383245) (lf 5436383245)) (node (lf 3244303) (lf 936849887629803542) (lf 3244303) (lf 3244303))) (node (node (lf 95118293082253) (lf 15033524310) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 119853613269044) (lf 1400875) (lf 1400875)) (node (lf 189124053770326) (lf 1103496269324222506) (lf 189124053770326) (lf 189124053770326)) (node (lf 3359035) (lf 999900283352629284) (lf 3359035) (lf 3359035))) (node (node (lf 46732801187861) (lf 123155771719708) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 954865382295502906) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709622460577) (lf 6494001586253917896712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091))) (node (node (lf 1286173) (lf 8456142888) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 15033221206) (lf 4765294659) (lf 4765294659)) (node (lf 1728691) (lf 7010555458514021908492) (lf 1728691) (lf 1728691)) (lf 9060139048))) (node (node (node (lf 1409359877) (lf 9328951350) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 1117015864433901612) (lf 6644097059) (lf 6644097059)) (node (lf 1843409) (lf 1103489670912180246) (lf 1843409) (lf 1843409)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 1117012563684425818) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 981886979388424246) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961242) (lf 118759604838488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227975) (lf 855785095410728998) (lf 3227975) (lf 3227975))) (node (node (lf 10671546515) (lf 7822284264148849655836) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 102263037935674) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 6124985642184786214924) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391869)) (node (node (lf 103914386186389) (lf 954868679756480552) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 1117012562409209946) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523800631) (lf 828747003763834900) (lf 8523800631) (lf 8523800631)) (lf 6711214091))) (node (node (node (lf 13221798021) (lf 1116994970222805003) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 8456159284) (lf 55528894275589) (lf 55528894275589)) (node (lf 51132995624981) (lf 1103486373048336416) (lf 51132995624981) (lf 51132995624981)) (node (lf 3227943) (lf 6494019610548032061466) (lf 3227943) (lf 3227943))) (node (node (lf 5436219409) (lf 9328967780) (lf 5436219409) (lf 5436219409)) (node (lf 846771849111306380) (lf 116555078336566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810525) (lf 1044943973053694022) (lf 1810525) (lf 1810525)) (node (lf 3490133) (lf 8560262118987189125158) (lf 3490133) (lf 3490133))) (node (node (lf 14563844233) (lf 981870487519576092) (lf 14563844233) (lf 14563844233)) (node (lf 35738356244535) (lf 981890278728876096) (lf 35738356244535) (lf 35738356244535)) (node (lf 1621361843598295080) (lf 5903651734897633214476) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 85764591550475)) (node (node (lf 8117414157133615890572) (lf 6711590952) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638077639) (lf 1103463281693196296) (lf 15638077639) (lf 15638077639)) (node (lf 958573) (lf 7231862348601457147924) (lf 958573) (lf 958573)) (lf 954857688331354156))) (node (node (node (lf 1187977) (lf 116557292945492) (lf 1187977) (lf 1187977)) (node (lf 11208507526) (lf 105561572507700) (lf 11208507526) (lf 11208507526)) (node (lf 48934106587207) (lf 1103492970386636836) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178801) (lf 6494001601647080685604) (lf 3178801) (lf 3178801))) (node (node (lf 1812127763) (lf 85767678656540) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 136354475212854) (lf 11879686289) (lf 11879686289)) (node (lf 69825364418639) (lf 6124985639985762959368) (lf 69825364418639) (lf 69825364418639)) (node (lf 3318163) (lf 1044942878038360132) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 94563771711528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 981901273710936148) (lf 175926223028272) (lf 175926223028272)) (node (lf 1007715) (lf 7010483400919983849484) (lf 1007715) (lf 1007715)) (lf 123155771523079)) (node (node (lf 10671579287) (lf 136347898544168) (lf 10671579287) (lf 10671579287)) (node (lf 972891882010476680) (lf 1103472078054785036) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 3293443) (lf 6272586621870053474326) (lf 3293443) (lf 3293443)) (lf 102263909990452))))) (node (node (node (node (node (lf 90117) (lf 119856096297012) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 981879282806980652) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1103492968776024076) (lf 1663051) (lf 1663051)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 614411) (lf 123159530528852) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 116555078336564) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106488855) (lf 1103478676869480486) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375413) (lf 828755800930730020) (lf 3375413) (lf 3375413))) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 136347495743542) (lf 3959857203) (lf 3959857203)) (node (lf 123160269373598) (lf 5903651732698609958920) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424613) (lf 972891881070067792) (lf 3424613) (lf 3424613))) (node (node (lf 120407194837147) (lf 1116987273641295912) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 1117015867118256212) (lf 106115691389105) (lf 106115691389105)) (node (lf 679987) (lf 6125057699778824273932) (lf 679987) (lf 679987)) (lf 85768752300043))) (node (node (node (lf 1138823) (lf 116557561364534) (lf 1138823) (lf 1138823)) (node (lf 123705863938193) (lf 954857685848326188) (lf 123705863938193) (lf 123705863938193)) (node (lf 12249124504285802479628) (lf 972858891627593748) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 3195157) (lf 8191210135125922136086) (lf 3195157) (lf 3195157))) (node (node (lf 774704907479523466) (lf 6845808651) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994520702001000833034) (lf 136354475212852) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16711885013) (lf 1103492971191943216) (lf 16711885013) (lf 16711885013)) (node (lf 3522875) (lf 8560181053094384680996) (lf 3522875) (lf 3522875))) (node (node (lf 117108525670547) (lf 864776894657511452) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 102263037804602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1013430876934635680) (lf 7010555456314998652936) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3252619) (lf 8191327255104513048646) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521685) (lf 119852807667752) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 8456536150) (lf 13356277955) (lf 13356277955)) (node (lf 958549) (lf 7231979437793722482700) (lf 958549) (lf 958549)) (lf 105562176487464))) (node (node (node (lf 2483200005) (lf 9329164342) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 94566456541228) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 1103503964563554326) (lf 5839167571) (lf 5839167571)) (node (lf 3473693) (lf 7674566195271317061658) (lf 3473693) (lf 3473693))) (node (node (lf 86871083401350) (lf 15033204747) (lf 86871083401350) (lf 86871083401350)) (node (lf 11068532857727317475340) (lf 954868679756480566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610379350171) (lf 1103500668712976446) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342667) (lf 972878685722574886) (lf 3342667) (lf 3342667))) (node (node (lf 14563860629) (lf 954848888681562140) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844221082) (lf 954868680830386240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903)) (lf 3539325)) (node (node (lf 103914654638229) (lf 105559961894952) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687883331) (lf 15033417828) (lf 56630687883331) (lf 56630687883331)) (node (lf 13872496543863466164312) (lf 6051252713483388846100) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 136347495235595))) (node (node (node (lf 1122439) (lf 105562176667712) (lf 1122439) (lf 1122439)) (node (lf 94569074278532) (lf 102261292744756) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726246480931749908) (lf 1103500666699710496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3522857) (lf 8191210137324945391642) (lf 3522857) (lf 3522857))) (node (node (lf 10805715081) (lf 136347495743499) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 6711590966) (lf 3154468903) (lf 3154468903)) (node (lf 6241820701) (lf 1103503968455868496) (lf 6241820701) (lf 6241820701)) (node (lf 3277145) (lf 8560145030894435418160) (lf 3277145) (lf 3277145))) (node (node (lf 14564139145) (lf 1117015863360159772) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956063) (lf 105559962189888) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693613) (lf 828747003226963980) (lf 7315693613) (lf 7315693613)) (lf 85771235524636)) (node (node (lf 6375612447) (lf 1117012562409111592) (lf 6375612447) (lf 6375612447)) (node (lf 14564335813) (lf 1103478674856214536) (lf 14564335813) (lf 14564335813)) (node (lf 1810621) (lf 6494001592850987663380) (lf 1810621) (lf 1810621)) (lf 123156846174252)))) (node (node (node (node (lf 155659) (lf 9328951348) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 94566456131628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14698504387) (lf 1103464382010146836) (lf 14698504387) (lf 14698504387)) (node (lf 3293449) (lf 8191102048734865047574) (lf 3293449) (lf 3293449))) (node (node (lf 1663115) (lf 1117009264881107028) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 15033090100) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232641372183) (lf 1103486373450989606) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506485) (lf 7010555471708161441828) (lf 3506485) (lf 3506485))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 864793388808405050) (lf 3691405347) (lf 3691405347)) (node (lf 123710025212121) (lf 6272631650169745866760) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359079) (lf 8560172060188781084734) (lf 3359079) (lf 3359079))) (node (node (lf 102815008776339) (lf 116553870114856) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557105825) (lf 116556689080404) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007251) (lf 7453223273088327909388) (lf 2007251) (lf 2007251)) (lf 85770362912779))) (node (node (node (lf 1335435) (lf 119852807667723) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 94564711579692) (lf 15101075617) (lf 15101075617)) (node (lf 5436465223) (lf 1103469879702585366) (lf 5436465223) (lf 5436465223)) (node (lf 3227927) (lf 8191246163922941165590) (lf 3227927) (lf 3227927))) (node (node (lf 385041) (lf 9060728918) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 8456536116) (lf 12550758563) (lf 12550758563)) (node (lf 1843417) (lf 1103509463866605616) (lf 1843417) (lf 1843417)) (node (lf 3440961) (lf 8560262117887677497380) (lf 3440961) (lf 3440961))) (node (node (lf 117108525670533) (lf 85768618295324) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 123157785395258) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913024067) (lf 8560145008904202862600) (lf 6913024067) (lf 6913024067)) (node (lf 3449251) (lf 8191327260602071187536) (lf 3449251) (lf 3449251))) (node (node (lf 10478164980977407000588) (lf 136347495350312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624729795) (lf 123159932862554) (lf 13624729795) (lf 13624729795)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543)) (lf 9060401192))) (node (node (node (lf 11074084997) (lf 981886979388424203) (lf 11074084997) (lf 11074084997)) (node (lf 55528357404707) (lf 116553870131252) (lf 55528357404707) (lf 55528357404707)) (node (lf 14698586323) (lf 134702523695130) (lf 14698586323) (lf 14698586323)) (node (lf 3211553) (lf 6493992588950267789338) (lf 3211553) (lf 3211553))) (node (node (lf 3288473613) (lf 136354475335800) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 105559827677238) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245001371) (lf 1103500669115629636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490125) (lf 7969849215037097885734) (lf 3490125) (lf 3490125))) (node (node (lf 12416376969) (lf 954848891365916700) (lf 12416376969) (lf 12416376969)) (node (lf 12953559227) (lf 981890277923536960) (lf 12953559227) (lf 12953559227)) (node (lf 13208400238713586335782) (lf 7969660049559096819724) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3441023)) (node (node (lf 103914386137229) (lf 981901273039798312) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 136347495743588) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1121531563521933528) (lf 7010483405318030360596) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 94561490010123))) (node (node (node (lf 1122313) (lf 105562176782400) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 954868679756480564) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311307415701) (lf 1103475378200330276) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260715) (lf 828753601639006240) (lf 3260715) (lf 3260715))) (node (node (lf 14027071633) (lf 136348771008632) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622121) (lf 123159932780598) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853149) (lf 1103509466953613406) (lf 14832853149) (lf 14832853149)) (node (lf 3440987) (lf 8191327243009885143088) (lf 3440987) (lf 3440987))) (node (node (lf 972878684649324680) (lf 85770363502620) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105565935583390) (lf 105561572819008) (lf 105565935583390) (lf 105565935583390)) (node (lf 1712305) (lf 7453178237092054122508) (lf 1712305) (lf 1712305)) (lf 864776894657298443)) (node (node (lf 4228112407) (lf 136354475212840) (lf 4228112407) (lf 4228112407)) (node (lf 14564237449) (lf 1103496267042521096) (lf 14564237449) (lf 14564237449)) (node (lf 14093884496544902398014) (lf 7969885233938512265236) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 94567328956460)))) (node (node (node (node (lf 548883) (lf 136348770959412) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 837764095402262572) (lf 106113677910173) (lf 106113677910173)) (node (lf 7315480645) (lf 1103475377126588436) (lf 7315480645) (lf 7315480645)) (node (lf 3260685) (lf 855785094336987158) (lf 3260685) (lf 3260685))) (node (node (lf 3020136461) (lf 116557561708628) (lf 3020136461) (lf 3020136461)) (node (lf 10920940892388331929636) (lf 8456421428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 66526426882133) (lf 1103500667102363686) (lf 66526426882133) (lf 66526426882133)) (node (lf 3424567) (lf 891813892295540772) (lf 3424567) (lf 3424567))) (node (node (lf 46731190509587) (lf 954848888547082268) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 864793389882146874) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025179297) (lf 7305649318299359805448) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342697) (lf 8191291221909447508030) (lf 3342697) (lf 3342697))) (node (node (lf 8043492070650799079562) (lf 6711312424) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194305052832) (lf 123159932780630) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2023603) (lf 6272640659568023879692) (lf 2023603) (lf 2023603)) (lf 9060122664))) (node (node (node (lf 1597603) (lf 15033524278) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 9150566939844758159404) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 1103478675795738646) (lf 6375989319) (lf 6375989319)) (node (lf 3162395) (lf 8560289131788860375062) (lf 3162395) (lf 3162395))) (node (node (lf 647179) (lf 119853479051275) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 864793387331960886) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909905947) (lf 134703731900490) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195205) (lf 828759099599880230) (lf 3195205) (lf 3195205))) (node (node (lf 10256777031044682629126) (lf 837755299309240348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957843482) (lf 1116994970223149114) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971941) (lf 5682263784414951669772) (lf 59930430971941) (lf 59930430971941)) (lf 3187075)) (node (node (lf 103914654638235) (lf 123157785034792) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 119853613351002) (lf 1613893) (lf 1613893)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447)) (lf 15033491496))) (node (node (node (lf 13221601413) (lf 102263910334522) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 6711328820) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698569875) (lf 1103472079396962336) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 6272640667264605274138) (lf 3195173) (lf 3195173))) (node (node (lf 5435957257) (lf 15033417739) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123812) (lf 981901273039798326) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 999920078253801626) (lf 1103496271203270726) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3342673) (lf 7969885243834116915238) (lf 3342673) (lf 3342673))) (node (node (lf 12416458901) (lf 1116978477548617756) (lf 12416458901) (lf 12416458901)) (node (lf 12953559197) (lf 105561572687936) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498665) (lf 6051207673089068548108) (lf 57731273498665) (lf 57731273498665)) (lf 9328574471)) (node (node (lf 8117414157133615939732) (lf 1117009263874179112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15637995717) (lf 134700510175258) (lf 15637995717) (lf 15637995717)) (node (lf 1007707) (lf 6125057704176870785044) (lf 1007707) (lf 1007707)) (lf 837764098019508268))) (node (node (node (lf 1188972292462395396) (lf 105559961894923) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88858040197222780681601030) (lf 105559827677236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9002984002601856041108) (lf 1103486373316771876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3457325) (lf 7969885240535582031904) (lf 3457325) (lf 3457325))) (node (node (lf 1543675923) (lf 837755296490520604) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 119855223881782) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008927827197329564) (lf 5682263782215928414216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162463) (lf 999903583229689918) (lf 3162463) (lf 3162463))) (node (node (lf 50031738724379) (lf 94561624227880) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819316894) (lf 1117009263874195540) (lf 12819316894) (lf 12819316894)) (node (lf 974947) (lf 6125039685380314759180) (lf 974947) (lf 974947)) (lf 981870486713761799)) (node (node (lf 10805829783) (lf 8456536104) (lf 10805829783) (lf 10805829783)) (node (lf 15638077577) (lf 1103463281961631756) (lf 15638077577) (lf 15638077577)) (node (lf 3252619) (lf 8560262109091584475156) (lf 3252619) (lf 3252619)) (lf 9060139060)))) (node (node (node (node (lf 1138821) (lf 102263909990454) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 9150449846254446313516) (lf 10805813393) (lf 10805813393)) (node (lf 6241787917) (lf 1103489670777962516) (lf 6241787917) (lf 6241787917)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 9060515926) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 1117012562409111604) (lf 32438747504683) (lf 32438747504683)) (node (lf 189124053770324) (lf 134702523875376) (lf 189124053770324) (lf 189124053770324)) (node (lf 3391803) (lf 1044936279626416164) (lf 3391803) (lf 3391803))) (node (node (lf 10182981046450943836164) (lf 85768618278940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461588500) (lf 9150539925943575281722) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1013431976714764496) (lf 828753600028393480) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391859) (lf 8560181070686570725444) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236565) (lf 102258474139688) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 136354475212886) (lf 5033730115) (lf 5033730115)) (node (lf 1108019663920054450) (lf 882806691430170636) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 3624206347))) (node (node (node (lf 2483101701) (lf 6845546507) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 94564845912108) (lf 11208532131) (lf 11208532131)) (node (lf 15101206673) (lf 1103490770423824406) (lf 15101206673) (lf 15101206673)) (node (lf 3326235) (lf 828750302701420570) (lf 3326235) (lf 3326235))) (node (node (lf 1187979) (lf 119855223881739) (lf 1187979) (lf 1187979)) (node (lf 59926672416805) (lf 123157785034806) (lf 59926672416805) (lf 59926672416805)) (node (lf 104576584825608357357895706) (lf 134705074077790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260743) (lf 882806693175001126) (lf 3260743) (lf 3260743))) (node (node (lf 86871553228934) (lf 864776897073512476) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916399583387) (lf 1116994970625966138) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678058756990325784612) (lf 6272559594774731063308) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3416479)) (node (node (lf 121506572230805) (lf 105558888153128) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 119855223980122) (lf 14295802051) (lf 14295802051)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679)) (lf 9328951336))) (node (node (node (lf 73735) (lf 1116994971498381370) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 864793387331960884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734814781461) (lf 1103489671583268896) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))) (node (node (lf 9731940489) (lf 136347495727115) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580074636) (lf 1117009263874179126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241869909) (lf 1103509465343000646) (lf 6241869909) (lf 6241869909)) (node (lf 3539285) (lf 7010555475006696325162) (lf 3539285) (lf 3539285))) (node (node (lf 14564139157) (lf 9150566931048665137180) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244527) (lf 123158188032064) (lf 35738356244527) (lf 35738356244527)) (node (lf 2040041) (lf 6051225687487578062860) (lf 2040041) (lf 2040041)) (lf 85771235426332)) (node (node (lf 1302559) (lf 136347495612456) (lf 1302559) (lf 1302559)) (node (lf 14027382921) (lf 1103464381204840456) (lf 14027382921) (lf 14027382921)) (node (lf 893021) (lf 7305649324896429572116) (lf 893021) (lf 893021)) (lf 94567328825388))) (node (node (node (lf 1138699) (lf 116557561380948) (lf 1138699) (lf 1138699)) (node (lf 1368198) (lf 116554004594740) (lf 1368198) (lf 1368198)) (node (lf 48934106587159) (lf 1103496268921569316) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 5570224147) (lf 981870486713860124) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 15033417782) (lf 12953460881) (lf 12953460881)) (node (lf 12913148743045081579550) (lf 6493920521460625080328) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342687) (lf 936857586492899398) (lf 3342687) (lf 3342687))) (node (node (lf 85232590831888008332066826) (lf 981879282806915112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 9150566961834990714964) (lf 175926223028256) (lf 175926223028256)) (node (lf 1007699) (lf 7231844329804901122060) (lf 1007699) (lf 1007699)) (lf 123155771523083)) (node (node (lf 12819095707) (lf 94561624293420) (lf 12819095707) (lf 12819095707)) (node (lf 1044949476048404616) (lf 1103475376589717516) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 3318163) (lf 828747003898052630) (lf 3318163) (lf 3318163)) (lf 105557411659787))))) (node (node (node (node (node (lf 155653) (lf 15033491508) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 123156845461548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6107553867) (lf 1103496267310956556) (lf 6107553867) (lf 6107553867)) (node (lf 3211529) (lf 7010510428015306260502) (lf 3211529) (lf 3211529))) (node (node (lf 1155211) (lf 116554944118795) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1117009263874179124) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641470535) (lf 101166210785318) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 85770363011100) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 8456552502) (lf 3557187619) (lf 3557187619)) (node (lf 123160269373598) (lf 6125012661583527231496) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457381) (lf 1044949475108126800) (lf 3457381) (lf 3457381))) (node (node (lf 102814874558611) (lf 94566456066088) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 123159530422356) (lf 106115691389089) (lf 106115691389089)) (node (lf 111830139851395718072385586) (lf 6272631652368769122316) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116978478555529244))) (node (node (node (lf 1204359) (lf 9060401206) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 9150539918246993887276) (lf 123708011454621) (lf 123708011454621)) (node (lf 12249124504285399777292) (lf 1103503964429336596) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 3227925) (lf 8560145016600784257046) (lf 3227925) (lf 3227925))) (node (node (lf 774704907278172292) (lf 136348502523990) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994520702000933650442) (lf 15033417780) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1777877) (lf 1103496269726875696) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 8191264186018032074788) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 954848888547098652) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 981886980059775034) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 8560081958509419560968) (lf 1859683) (lf 1859683)) (node (lf 3375481) (lf 8560262136579375169606) (lf 3375481) (lf 3375481))) (node (node (lf 51129505521677) (lf 15032827944) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 136347495743574) (lf 13624713411) (lf 13624713411)) (node (lf 958517) (lf 8560145011103226118156) (lf 958517) (lf 958517)) (lf 105557411561483))) (node (node (node (lf 4630683653) (lf 864793387331960843) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1116987274044571692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 1103509462121775126) (lf 6107603027) (lf 6107603027)) (node (lf 3490077) (lf 7969714100451206758426) (lf 3490077) (lf 3490077))) (node (node (lf 1187857) (lf 15033524324) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 105558888153142) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510733373595) (lf 1103503967247908926) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391821) (lf 999900283486847014) (lf 3391821) (lf 3391821))) (node (node (lf 10805764233) (lf 1008922875233206300) (lf 10805764233) (lf 10805764233)) (node (lf 855787295844155546) (lf 954868680964603968) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 56631493189671) (lf 7305577262904345001996) (lf 56631493189671) (lf 56631493189671)) (lf 3359103)) (node (node (lf 121506840682645) (lf 1116998268757737512) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687948871) (lf 136354475212902) (lf 56630687948871) (lf 56630687948871)) (node (lf 1693419988264583272) (lf 6125039689778361270292) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 136348770959400))) (node (node (node (lf 1237127) (lf 981890277923356683) (lf 1237127) (lf 1237127)) (node (lf 11074289796) (lf 102261426962484) (lf 11074289796) (lf 11074289796)) (node (lf 102762974726248130400518164) (lf 1103503965234642976) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3162411) (lf 7969885237237047148570) (lf 3162411) (lf 3162411))) (node (node (lf 11879456905) (lf 136348770959462) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 6845808694) (lf 4228243499) (lf 4228243499)) (node (lf 761885) (lf 1103509466014089296) (lf 761885) (lf 761885)) (node (lf 3342681) (lf 7305793455477668479024) (lf 3342681) (lf 3342681))) (node (node (lf 828750302433935496) (lf 123155772325916) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638576148527) (lf 1116998268758032448) (lf 34638576148527) (lf 34638576148527)) (node (lf 892973) (lf 7010456379322219577356) (lf 892973) (lf 892973)) (lf 85765531074571)) (node (node (lf 2080595991) (lf 119855223881768) (lf 2080595991) (lf 2080595991)) (node (lf 15638077637) (lf 134702523547656) (lf 15638077637) (lf 15638077637)) (node (lf 16376365244) (lf 828753600833699860) (lf 16376365244) (lf 16376365244)) (lf 94564711235595)))) (node (node (node (node (lf 286731) (lf 6845530123) (lf 286731) (lf 286731)) (node (lf 1297054836638056464) (lf 954857684640120876) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 119860392116362) (lf 1103469879568367636) (lf 119860392116362) (lf 119860392116362)) (node (lf 3326217) (lf 7010555464011580047382) (lf 3326217) (lf 3326217))) (node (node (lf 1155085) (lf 1117009263874179083) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 6711590964) (lf 57727649128485) (lf 57727649128485)) (node (lf 65426780905495) (lf 1103489671985922086) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522869) (lf 7969786163542802956324) (lf 3522869) (lf 3522869))) (node (node (lf 7748434236364146507923) (lf 85765531271196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 8043645209526441345082) (lf 3959840787) (lf 3959840787)) (node (lf 123710025212113) (lf 6493992579054663139336) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408231) (lf 7969885257028256448574) (lf 3408231) (lf 3408231))) (node (node (lf 120409073901723) (lf 5771788328) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288670369) (lf 1117009263874326612) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219)) (lf 85771236130844))) (node (node (node (lf 1597579) (lf 119856096297014) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 1116987273641639980) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 1103472078725873686) (lf 6376005711) (lf 6376005711)) (node (lf 3277079) (lf 8560181045397803286550) (lf 3277079) (lf 3277079))) (node (node (lf 647185) (lf 8456421387) (lf 647185) (lf 647185)) (node (lf 837764100167843978) (lf 136347495743540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16711950553) (lf 134702926594110) (lf 16711950553) (lf 16711950553)) (node (lf 3473729) (lf 8560289139485441769508) (lf 3473729) (lf 3473729))) (node (node (lf 954848892909928580) (lf 1116978477548355612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1117015865373425722) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 8191246156226359771144) (lf 6913024035) (lf 6913024035)) (node (lf 3473785) (lf 8560289168072744091736) (lf 3473785) (lf 3473785))) (node (node (lf 10478164982626875768844) (lf 8456159272) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14161600707) (lf 123159932878938) (lf 14161600707) (lf 14161600707)) (node (lf 8523817079) (lf 5682272796012252938260) (lf 8523817079) (lf 8523817079)) (lf 9328836648))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 5771804724) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916739) (lf 1103489671180615706) (lf 14295916739) (lf 14295916739)) (node (lf 3244321) (lf 828752501724708890) (lf 3244321) (lf 3244321))) (node (node (lf 5435957261) (lf 136354475212811) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511141) (lf 105559961894966) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410684874907) (lf 972885279906660420) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178833) (lf 8191210143922015158310) (lf 3178833) (lf 3178833))) (node (node (lf 14563860617) (lf 123155771998236) (lf 14563860617) (lf 14563860617)) (node (lf 12685107373) (lf 123158187917376) (lf 12685107373) (lf 12685107373)) (node (lf 108203214755541699262988326) (lf 8191020978444014092300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506559)) (node (node (lf 121506572181645) (lf 123159530078248) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356253318) (lf 8456552548) (lf 13356253318) (lf 13356253318)) (node (lf 1121531563521802424) (lf 7231844334202947633172) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 94567328546860))) (node (node (node (lf 9740061023700435124228) (lf 105559827677195) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 105558888153140) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510330671253) (lf 1103478676735262756) (lf 121510330671253) (lf 121510330671253)) (node (lf 3375405) (lf 7010528447911373914144) (lf 3375405) (lf 3375405))) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605737) (lf 119853479051318) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305045) (lf 5460866824533992112136) (lf 15101305045) (lf 15101305045)) (node (lf 3473755) (lf 8560262124484747264048) (lf 3473755) (lf 3473755))) (node (node (lf 972878685320429704) (lf 1116978477548748828) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12886466746) (lf 1116998269160849472) (lf 12886466746) (lf 12886466746)) (node (lf 15638077617) (lf 7674539165976971395084) (lf 15638077617) (lf 15638077617)) (lf 954848892238331932)) (node (node (lf 6375596055) (lf 15033417768) (lf 6375596055) (lf 6375596055)) (node (lf 15637979273) (lf 1103500665089097736) (lf 15637979273) (lf 15637979273)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075)) (lf 1116987273641295883)))) (node (node (node (node (lf 548899) (lf 9060728884) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 9150422824656682041388) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730061) (lf 1103478675661520916) (lf 5033730061) (lf 5033730061)) (node (lf 3162383) (lf 891813891356016662) (lf 3162383) (lf 3162383))) (node (node (lf 80999653353768227677749252) (lf 15033491542) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940888539839889416) (lf 123159932780596) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 189121973370964) (lf 1103503965637296166) (lf 189121973370964) (lf 189121973370964)) (node (lf 3473719) (lf 909828290805055524) (lf 3473719) (lf 3473719))) (node (node (lf 46732801122323) (lf 85767678754844) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461703204) (lf 9150449853951027707962) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025113761) (lf 8191093033839028895752) (lf 123710025113761) (lf 123710025113761)) (node (lf 3285391) (lf 8191327250706466537534) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 6845530152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 869298094524989600) (lf 119855223881814) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795)) (lf 3489988619))) (node (node (node (lf 7158066364012550996100) (lf 9060515894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 123156845854764) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 134702523662358) (lf 1712209) (lf 1712209)) (node (lf 3195163) (lf 6051252716781923729434) (lf 3195163) (lf 3195163))) (node (node (lf 647199) (lf 119853613269003) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 954865381221548086) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 134704134553680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 7010555472807673069606) (lf 3162439) (lf 3162439))) (node (node (lf 10256777044239291965446) (lf 9150422815860589019164) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104749883086422042) (lf 102263037919290) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 5903624713299868942348) (lf 57731139018789) (lf 57731139018789)) (lf 3219847)) (node (node (lf 121506840682651) (lf 1116994970222805032) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778691653) (lf 1117012562409193562) (lf 6778691653) (lf 6778691653)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679)) (lf 15032713227))) (node (node (node (lf 11074183301) (lf 102261426962443) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 6845546548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1744981) (lf 1103478676466827296) (lf 1744981) (lf 1744981)) (node (lf 3309861) (lf 6494001596149522546714) (lf 3309861) (lf 3309861))) (node (node (lf 3288604689) (lf 15033524350) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 123159530078262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990912328639266970) (lf 1103500669249847366) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391829) (lf 8191246172719034187814) (lf 3391829) (lf 3391829))) (node (node (lf 14563942549) (lf 85770363387932) (lf 14563942549) (lf 14563942549)) (node (lf 12684992669) (lf 1008926176184057920) (lf 12684992669) (lf 12684992669)) (node (lf 66527500754985) (lf 6272568601973985820684) (lf 66527500754985) (lf 66527500754985)) (lf 136348770959367)) (node (node (lf 8117414157133615939724) (lf 116556688949288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13356277897) (lf 16443179131) (lf 13356277897) (lf 13356277897)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675)) (lf 864785690750451723))) (node (node (node (lf 1188972292932182022) (lf 1116998269764829248) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88859811084653856798556166) (lf 105559961894964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002017000365523092) (lf 1103489671851704356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3506477) (lf 8191246169420499304480) (lf 3506477) (lf 3506477))) (node (node (lf 1812111379) (lf 864776894657396764) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 15033204790) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 5903624711100845686792) (lf 1826911) (lf 1826911)) (node (lf 3211615) (lf 909834889216999492) (lf 3211615) (lf 3211615))) (node (node (lf 50031738740763) (lf 864785690750451752) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 116556688965716) (lf 1581121) (lf 1581121)) (node (lf 974931) (lf 6272613637970259607564) (lf 974931) (lf 974931)) (lf 981870486713761803)) (node (node (lf 12819112095) (lf 136347495743528) (lf 12819112095) (lf 12819112095)) (node (lf 15638143113) (lf 1103466580496564236) (lf 15638143113) (lf 15638143113)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675)) (lf 3624304651)))) (node (node (node (node (lf 1204357) (lf 105562176487478) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 954857684774584364) (lf 12953329821) (lf 12953329821)) (node (lf 7315529741) (lf 1103490770289606676) (lf 7315529741) (lf 7315529741)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455))) (node (node (lf 6346382602072256233604) (lf 6711590923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 119855223881780) (lf 32438613270563) (lf 32438613270563)) (node (lf 15101272277) (lf 1103486374122078256) (lf 15101272277) (lf 15101272277)) (node (lf 3440955) (lf 8560145024297365651492) (lf 3440955) (lf 3440955))) (node (node (lf 10182981059645083369476) (lf 1116978477548339228) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 954865384040333370) (lf 34638307581975) (lf 34638307581975)) (node (lf 1013431976714764448) (lf 7010510420318724866056) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424627) (lf 7674755370644922777670) (lf 3424627) (lf 3424627))) (node (node (lf 18143888236557) (lf 105557411676200) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 15033417814) (lf 5033746499) (lf 5033746499)) (node (lf 2007157) (lf 909828289194442764) (lf 2007157) (lf 2007157)) (lf 9328574504))) (node (node (node (lf 4630585349) (lf 136348502523958) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1116987273641754668) (lf 11476967587) (lf 11476967587)) (node (lf 1712273) (lf 1103492969447112726) (lf 1712273) (lf 1712273)) (node (lf 3375389) (lf 7010483408616565243930) (lf 3375389) (lf 3375389))) (node (node (lf 1302673) (lf 119856096591962) (lf 1302673) (lf 1302673)) (node (lf 11068262641749675245580) (lf 102261292744758) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 104576584816600607743361050) (lf 134705745166440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511))) (node (node (lf 10805764245) (lf 864776897207730204) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276699) (lf 954868679890862144) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 6493920523659648335884) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441021)) (node (node (lf 103914386186381) (lf 981890277923356712) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295801989) (lf 1117012562812010586) (lf 14295801989) (lf 14295801989)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647)) (lf 9060532264))) (node (node (node (lf 188423) (lf 102263037575179) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 954865381221548084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972254741) (lf 1103490771094913056) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309863) (lf 7010528444612839030810) (lf 3309863) (lf 3309863))) (node (node (lf 10805715085) (lf 136348770959460) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 116556688949302) (lf 3288719403) (lf 3288719403)) (node (lf 761947) (lf 1103496271471706186) (lf 761947) (lf 761947)) (node (lf 3359063) (lf 1044936280431722544) (lf 3359063) (lf 3359063))) (node (node (lf 12416458889) (lf 981870489130188828) (lf 12416458889) (lf 12416458889)) (node (lf 69823350956091) (lf 123158188048448) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663147) (lf 6125012663782550487052) (lf 1663147) (lf 1663147)) (lf 774704900767711243)) (node (node (lf 2214846491) (lf 8456421416) (lf 2214846491) (lf 2214846491)) (node (lf 15638143175) (lf 1103469878763061256) (lf 15638143175) (lf 15638143175)) (node (lf 1711434936395595868) (lf 7453223277486374420500) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 981879282806915083))) (node (node (node (lf 106507) (lf 981901273039798283) (lf 106507) (lf 106507)) (node (lf 11208507526) (lf 981901273039798324) (lf 11208507526) (lf 11208507526)) (node (lf 52232775721031) (lf 1103500666968145956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244337) (lf 7010510435711887654948) (lf 3244337) (lf 3244337))) (node (node (lf 3422773267) (lf 123155771621404) (lf 3422773267) (lf 3422773267)) (node (lf 105564995944592) (lf 6845923382) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913288357382577569822) (lf 5682272789415183171592) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 123156845396008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 981901275455766612) (lf 175926222913568) (lf 175926222913568)) (node (lf 1007667) (lf 7305631306099873546252) (lf 1007667) (lf 1007667)) (lf 123155772432412)) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874094915720) (lf 134702523580428) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 3449251) (lf 6272631657866327261206) (lf 3449251) (lf 3449251)) (lf 116553870114827))))) (node (node (node (node (node (lf 286725) (lf 15033524276) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 94564711301164) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 1103503963892465676) (lf 6107521091) (lf 6107521091)) (node (lf 3227913) (lf 7305658333195195957270) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 116557561495636) (lf 1269899) (lf 1269899)) (node (lf 57727649128487) (lf 116556688949300) (lf 57727649128487) (lf 57727649128487)) (node (lf 52232641470487) (lf 134702523793446) (lf 52232641470487) (lf 52232641470487)) (node (lf 3424565) (lf 8560054952304818077732) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 774704901304713244) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 136347898544182) (lf 3557187603) (lf 3557187603)) (node (lf 15034212510) (lf 6272586614173472079880) (lf 15034212510) (lf 15034212510)) (node (lf 3506533) (lf 999917876880851032) (lf 3506533) (lf 3506533))) (node (node (lf 120407060603027) (lf 3624304680) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 116555078467668) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023669) (lf 828752500785184780) (lf 2023669) (lf 2023669)) (lf 1116978477548142603))) (node (node (node (lf 1597575) (lf 5771804683) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 954857687458938924) (lf 12953329809) (lf 12953329809)) (node (lf 12249124504285802430476) (lf 1103509461987557396) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 3162391) (lf 8560172038198548529174) (lf 3162391) (lf 3162391))) (node (node (lf 139275) (lf 136347495612427) (lf 139275) (lf 139275)) (node (lf 11611234467) (lf 6845923380) (lf 11611234467) (lf 11611234467)) (node (lf 16711885013) (lf 1103500667773452336) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 8560199067492894195748) (lf 3375425) (lf 3375425))) (node (node (lf 14295474325) (lf 981870486713974812) (lf 14295474325) (lf 14295474325)) (node (lf 16644571321) (lf 9150566947541339553850) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3408249) (lf 8560289158177139441734) (lf 3408249) (lf 3408249))) (node (node (lf 10477894764999764770828) (lf 6711328808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161584323) (lf 8456552534) (lf 14161584323) (lf 14161584323)) (node (lf 2040053) (lf 8560181039900245147660) (lf 2040053) (lf 2040053)) (lf 116557292929064))) (node (node (node (lf 9463472261) (lf 954865381221548043) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 102258474139700) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 1103472078994309146) (lf 6107619411) (lf 6107619411)) (node (lf 3522845) (lf 6125057707475405668378) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 15033491558) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 981890277923356726) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245066955) (lf 1103509464806129726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440973) (lf 1044936279760633894) (lf 3440973) (lf 3440973))) (node (node (lf 12416458903) (lf 954848889621086236) (lf 12416458903) (lf 12416458903)) (node (lf 846779546229620890) (lf 9150539929242110165056) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 65427854647335) (lf 7453151215494289850380) (lf 65427854647335) (lf 65427854647335)) (lf 3383707)) (node (node (lf 103914654638221) (lf 105561572507688) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027664488512300269574) (lf 15033417830) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1693419988264583256) (lf 6272613642368306118676) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 8456044555))) (node (node (node (lf 1368199) (lf 123158188318784) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 1116994970222805044) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307530437) (lf 1103509462792863776) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195179) (lf 8191246166121964421146) (lf 3195179) (lf 3195179))) (node (node (lf 14026940553) (lf 8456552459) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 136347495612470) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 1103503968992739416) (lf 15101305051) (lf 15101305051)) (node (lf 3359067) (lf 7969885249331675054128) (lf 3359067) (lf 3359067))) (node (node (lf 972865490509791368) (lf 85768752889884) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216705591) (lf 105561572802624) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908945) (lf 7231817308207136849932) (lf 1908945) (lf 1908945)) (lf 85771235541020)) (node (node (lf 4228112411) (lf 15033204776) (lf 4228112411) (lf 4228112411)) (node (lf 14027366537) (lf 1103489669972656136) (lf 14027366537) (lf 14027366537)) (node (lf 1720444884832141406) (lf 7305766418486741418004) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 94567328940076)))) (node (node (node (node (lf 548875) (lf 136348502523956) (lf 548875) (lf 548875)) (node (lf 1297071879269629968) (lf 94564711317548) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5436432453) (lf 1103472078591655956) (lf 5436432453) (lf 5436432453)) (node (lf 3195149) (lf 7305703369191469744150) (lf 3195149) (lf 3195149))) (node (node (lf 3020038157) (lf 1117009265149542484) (lf 3020038157) (lf 3020038157)) (node (lf 57727112224777) (lf 6845808692) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038389123694614) (lf 1103490771497566246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3359031) (lf 8560081973902582349860) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 837755296490618908) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1008911882130030650) (lf 12550824099) (lf 12550824099)) (node (lf 123710025212065) (lf 828752500516749320) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424615) (lf 8191246185913173721150) (lf 3424615) (lf 3424615))) (node (node (lf 120409073868947) (lf 119852807651368) (lf 120409073868947) (lf 120409073868947)) (node (lf 869299194305118384) (lf 116556689096788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023651) (lf 8191093036038052151308) (lf 2023651) (lf 2023651)) (lf 94560953106443))) (node (node (node (lf 1335443) (lf 15033491510) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 94566456410156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5302214727) (lf 1103473178237517846) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 8191327228716233981974) (lf 3293463) (lf 3293463))) (node (node (lf 253963) (lf 123159932780555) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 8456552500) (lf 1417261) (lf 1417261)) (node (lf 2040025) (lf 134703329247300) (lf 2040025) (lf 2040025)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))) (node (node (lf 1237015) (lf 85770363125788) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 123157785591866) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859779) (lf 8191327221019652587528) (lf 1859779) (lf 1859779)) (lf 3506553)) (node (node (lf 88521223397525) (lf 864793387331960872) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 1117015867520909402) (lf 15235342531) (lf 15235342531)) (node (lf 8121147495) (lf 6051207677487115059220) (lf 8121147495) (lf 8121147495)) (lf 119852807553035))) (node (node (node (lf 10000375941) (lf 123157785698362) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 119852807667764) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295916691) (lf 1103490770692259866) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 7010501423015074758682) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 136354475368568) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1116998268757737526) (lf 97318390243469) (lf 97318390243469)) (node (lf 999920078253867210) (lf 1103503967650562116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244369) (lf 8560145025396877279270) (lf 3244369) (lf 3244369))) (node (node (lf 14564139159) (lf 85768618557468) (lf 14564139159) (lf 14564139159)) (node (lf 12685107357) (lf 105559827857472) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 6936696433977169445004) (lf 116554944118824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14027382981) (lf 136347898544228) (lf 14027382981) (lf 14027382981)) (node (lf 1121530463204868280) (lf 7674566191972782178324) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 94561624227851))) (node (node (node (lf 1188959098322862084) (lf 105562445217856) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540153895) (lf 981890277923356724) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 134702523777060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3391789) (lf 8191210140623480274976) (lf 3391789) (lf 3391789))) (node (node (lf 7674638256168252833928) (lf 85765396955164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 119853613269046) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101304989) (lf 5682227753418909384712) (lf 15101304989) (lf 15101304989)) (node (lf 3490139) (lf 891817192172601406) (lf 3490139) (lf 3490139))) (node (node (lf 972878685320413320) (lf 85770363519004) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105565935583390) (lf 123159530094676) (lf 105565935583390) (lf 105565935583390)) (node (lf 15570960560) (lf 7969687071156861091852) (lf 15570960560) (lf 15570960560)) (lf 85770967367708)) (node (node (lf 6375858207) (lf 6845923368) (lf 6375858207) (lf 6375858207)) (node (lf 15638143185) (lf 1103503963624030216) (lf 15638143185) (lf 15638143185)) (node (lf 3195139) (lf 8560181044298291658772) (lf 3195139) (lf 3195139)) (lf 1116987274916986924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456142859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 7822284272944942678060) (lf 12953329823) (lf 12953329823)) (node (lf 7315529797) (lf 134702523645972) (lf 7315529797) (lf 7315529797)) (node (lf 3211535) (lf 909828289865531414) (lf 3211535) (lf 3211535))) (node (node (lf 95117487743109) (lf 15033090059) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940892388331913224) (lf 119853479051316) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1549304248486510676) (lf 134702523826218) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3522871) (lf 972878685588357156) (lf 3522871) (lf 3522871))) (node (node (lf 46731190509573) (lf 981870486713958428) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461703188) (lf 1008922877246472250) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709890896033) (lf 8560027915313891016712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3482023) (lf 8560262132181328658494) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 136347495333928) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 15033204822) (lf 1597507) (lf 1597507)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763)) (lf 9328558120))) (node (node (node (lf 872488965) (lf 6711328779) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 123156845871148) (lf 2886000675) (lf 2886000675)) (node (lf 184723389923344) (lf 101165137092630) (lf 184723389923344) (lf 184723389923344)) (node (lf 3244315) (lf 6125039693076896153626) (lf 3244315) (lf 3244315))) (node (node (lf 647215) (lf 1117012562409111563) (lf 647215) (lf 647215)) (node (lf 59926403964941) (lf 102260353220662) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357961290) (lf 134704671424600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211591) (lf 8560081975002093977638) (lf 3211591) (lf 3211591))) (node (node (lf 84023517546408279781031942) (lf 837755301054070812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559979) (lf 1116994970223165498) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280644) (lf 6051198665889813790732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375485)) (node (node (lf 86322065875085) (lf 102263037575208) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 119855223963738) (lf 55531042021381) (lf 55531042021381)) (node (lf 8523800663) (lf 6272586620770541846548) (lf 8523800663) (lf 8523800663)) (lf 6711214087))) (node (node (node (lf 13221666949) (lf 102263910350906) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 136347495350324) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933972369429) (lf 134702523744288) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 5436088337) (lf 6845923339) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123788) (lf 116554944118838) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 999919527894007962) (lf 1103503967784779846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424597) (lf 8191327237512327004198) (lf 3424597) (lf 3424597))) (node (node (lf 12416360585) (lf 981870487385358364) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 981890278594658368) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 8559964867118130970636) (lf 66527500738601) (lf 66527500738601)) (lf 85770966990876)) (node (node (lf 8117414155484147122316) (lf 15033090088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564335815) (lf 1103458883646619656) (lf 14564335815) (lf 14564335815)) (node (lf 1007725) (lf 828752501322055700) (lf 1007725) (lf 1007725)) (lf 954857684640038923))) (node (node (node (lf 1122437) (lf 1116998268757737483) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 1116998268757737524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834291348) (lf 1103490771363348516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522861) (lf 6272640672762163413028) (lf 3522861) (lf 3522861))) (node (node (lf 5570207763) (lf 954848888546983964) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 15033221174) (lf 12953460909) (lf 12953460909)) (node (lf 69825364451415) (lf 6051198663690790535176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244383) (lf 936856486981271620) (lf 3244383) (lf 3244383))) (node (node (lf 50031738707987) (lf 954857684640038952) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356162593) (lf 1008926177526235220) (lf 35738356162593) (lf 35738356162593)) (node (lf 974899) (lf 828750301761896460) (lf 974899) (lf 974899)) (lf 981870490002604060)) (node (node (lf 14966595743) (lf 8456552488) (lf 14966595743) (lf 14966595743)) (node (lf 1044953874766020804) (lf 1103469879031496716) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 3285391) (lf 6051225692985136201750) (lf 3285391) (lf 3285391)) (lf 102258474123275)))) (node (node (node (node (lf 1335429) (lf 105557411676171) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 1008922876306948140) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 1103496267847827476) (lf 7315431437) (lf 7315431437)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223))) (node (node (lf 702640716170477700) (lf 9328951382) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 15033204788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136904298930389) (lf 1103489672657010736) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473723) (lf 7674737337554715590692) (lf 3473723) (lf 3473723))) (node (node (lf 10182981059645553156100) (lf 85770363109404) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11437512784544503578662) (lf 102261292974138) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1013431976714698912) (lf 8560036922513145774088) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473779) (lf 8191264204709729747014) (lf 3473779) (lf 3473779))) (node (node (lf 15944730714125) (lf 116553870131240) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 6845923414) (lf 5570617411) (lf 5570617411)) (node (lf 991349) (lf 936849886958714892) (lf 991349) (lf 991349)) (lf 102258474024971))) (node (node (node (lf 1409392645) (lf 136348770959414) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 94566456524844) (lf 12013838499) (lf 12013838499)) (node (lf 15101206673) (lf 1103496267982045206) (lf 15101206673) (lf 15101206673)) (node (lf 3391773) (lf 7231844337501482516506) (lf 3391773) (lf 3391773))) (node (node (lf 1302667) (lf 15033204743) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292772) (lf 102261426962486) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825607806998102042) (lf 1103489673596534846) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663))) (node (node (lf 10134659209) (lf 9150449837458353291292) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 8043735284817523802176) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304034852) (lf 828743704692031500) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473789)) (node (node (lf 121506572230797) (lf 123158187737128) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561454579844) (lf 15033221220) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986667575) (lf 7674539170375017906196) (lf 7986667575) (lf 7986667575)) (lf 6845431819))) (node (node (node (lf 319495) (lf 954868679756480523) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 981886979388424244) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726248130400632900) (lf 1103492970118201376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3408169) (lf 999900282681540634) (lf 3408169) (lf 3408169))) (node (node (lf 11879456909) (lf 8456536075) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 119852807929910) (lf 3288719399) (lf 3288719399)) (node (lf 6241869853) (lf 1103500669518282826) (lf 6241869853) (lf 6241869853)) (node (lf 3178841) (lf 7305766433879904206896) (lf 3178841) (lf 3178841))) (node (node (lf 14563942537) (lf 123155772112924) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956087) (lf 1117015865776078912) (lf 69823350956087) (lf 69823350956087)) (node (lf 15168258218) (lf 6272586616372495335436) (lf 15168258218) (lf 15168258218)) (lf 774704907143184412)) (node (node (lf 2214846487) (lf 123159932780584) (lf 2214846487) (lf 2214846487)) (node (lf 14564253833) (lf 1103472077786349576) (lf 14564253833) (lf 14564253833)) (node (lf 2007261) (lf 7674584206371291693076) (lf 2007261) (lf 2007261)) (lf 981879286095626284))) (node (node (node (lf 221195) (lf 981901276328181844) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 123159530078260) (lf 26940786663461) (lf 26940786663461)) (node (lf 65427317923927) (lf 1103503965503078436) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260721) (lf 8560036937906308562980) (lf 3260721) (lf 3260721))) (node (node (lf 10134659219) (lf 85768618180636) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 136347495727158) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 828744803935240200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375461) (lf 999907981276201030) (lf 3375461) (lf 3375461))) (node (node (lf 85232590957989897410068490) (lf 94564711235624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 123159530209364) (lf 106115691421881) (lf 106115691421881)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091)) (lf 85768618082315)) (node (node (lf 12819095703) (lf 954857684640104492) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874766020744) (lf 1103489670241091596) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567)) (lf 9060401204))))))
set_option maxRecDepth 524288 in
private def p27831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b92369c6a50da5195637c86548dc71c54371464f8e2a193a2f7c7350bdd1ace39a86b28ca71cd432945dd8e86177239ec7410bb91ce639c85dc8e431cfc2ee471f8e7a17722c2c7210b091c6638f85848bf31c642c240178bf2005a2fac5f5002d17c62f880168bdf17bc00b4ffb819e016c7fd4fb581f201747da503b83ba40ea7eec5a51fb9029604280a484f7019c13d42ad81120ab22e5c5a70b9511c62d484708277019409d40a3810a028a23bc5a908ed11ce2d4847288df16a423744758b5211d22e6c5a70b993cd60438f348327021c0c94191810e0642121c06704853fee7fd806ca07701fc07a819b02f114be2978034a0731a24339c7170ce53e760688f9c83a30d4416941cf83a2178c0e750318102079c196903102f140de13f82f09fef079c02f831d1fed40d628a8f56813f021406e809ea06707dc28450318c720a92817c513205b07dc283466b869a0d1231cc66b0c711b0e35286c28c671ccc319502b81e604c2814c535172d409e01883bea04b094c7a2502383e6030a810c033077d407e05e85088c37199c15240b98c3602e280ec4ab0a4524c607680c2924324841af8930a0370ddc10550198d6a180a80bc6cd086d185604480c280e3016c05c86150e66180c038800704d13efe17c80c28d7302e47df81328c3302e430a86190e661c8c30186b900de00241e3501583ce01fc80a500f80b6403a317c31d0c5d405607c831d1fa1404e30386688be7034421785f2a023016c1e4500f801201ba30fc61f0171403602d8132a017181c36745f38522016c2f950098c2a02e2134c26904e91c6e39d871b0b09266e1ae899aa00f0b7c179500580b60a0401d806ca0070bdc1c950018c0e19f27e1c0cf050a0b7c3174fa980b600f4037465d86ee0bca317c05b0c5e1be432e82730022001c7d4462f80b6182c3178fc29fff18ac31b4faf802e02e47d785ee8d7f1a9435f4ffd847a097a30bc61701713ec619680b91f6205e27a9c0b9086e3d4c30a4ffb9fa6082a7fcc2f705ad184602d80c7012a01bc30386109fef03e4098429f865a0a7a149cfe3052619843964fe38b3e3f8a7fac2ed06f93fce1ae83789fe31d2434dc73b0d353fbe315864c8cd71c543354fed81be0b3c17e409d810a037c167809c9fd708ac2914fe98e521aaa7f3c5c51fcb1774393873b0e71198638b86609fc716b42e24fe18e921ba639d86e88e531cac3944fdf8872148a36ac73b0da93e2e2d28303062d1a661bc8f8b0d313f7618183149fb707ec1b94fd98aa23d127ebc30906ce0cc23a2c7470e8a3e42311c6230e6a18127eac59f06060cc434c87470e4a17122fdc0db0bf53f3e2d283031f9d199e05c8faf0ccd199639986648cb31c8c32c4fd38c9a181e39186069f3b017c1428f9c9fa3017405c8fbf026d3f3e18a8f7f06613f363a386989f97169418a8f8f0b89028604280a09f3b00e4036460f8e6a183a7a3cf9d05e118062c285dd1e8e1c622f5c6010bd53f162cf86011f213e7e2c28f9f0dfd0276028809c9f7b08941ca465780be3f122fdc085008e02722f6c6570cba17b42fd86030d7a3ef27e4c619017117ce05c86150c3217b42f986030d723ef67de80709f8f1c8c35c4fc5846e09d27e1c06d000a04c27e0c08b018517de2fb80b88c571c8c3154fbf8c561c8c30c45f78bee186a340c5fb0d013ef600483c88c4f1ccc3134fab80ba3eaa7ddc06d1f3702e47cd860284f3019c13c4fb984a62e5a316c6b50c9117de2fb862d02613ede042809e9f4b3e9432b4fb583ca04c27d9c7330cad18d639a86348d6b1ccc35a4fb18c6a3ebe39a8616832b021c0ca4fad817a0bf27d5c0b90c2a17b4324820c8cb718b438a865a9f5304c40368fa78c4e3e9639986029f47192c7d0c7350c453e7e3a387188c3b17ec32e42698cba02e42fd861c84c3098400f826885df0bbc7cec0b90cf23e6e39986149f3302f41b94f9780ce08ec13c4f95804200cc12f4f3b8bd218063a286010e6f1cdc2ee4197810e065a34bc5ad1e7517fe2ff86969eff3dfc34c4f938b5217927c8c5ad0d0d3e3e39386858e761a127c6c2e906f13e2e30086a69f1308f402882629f0f16e42f54f858d4e1a3e3a3868e9f0712bc7ba46878ba217aa2fec68706f617f43554f818e8a3dfe3a386829efb0c5c7acc5dd1eb21a1a2e3c59f0b8d1c76180826f063d1b9e38e85848daf1cac36b463d8dce1d1c31e4f7b8dde1bf43504f798e8e1b9a7bbc0e905f93dd62d3855b0b953dce11285229ee317f434983208dbb1d1c36e4f6f8e561a1a17dc2fb01853db61a985e49ed716e41af831e847f08fc11e83469ed30eac2064f67869a0d1a7b2c2010a053d8e1a885e48003002400280010856120c1e381331ec31aec7afc7150c593d76100813a9eb717743818f598e561cf21e6c06907993d5e0fb85028de71ccc37945cf8952173a7aac5a70b9d3d4e39986cc881b022c20645178a2e1792286c50d0bc93d4604583a508193d3e2ee83790e721cec3544f4d86aa17927a5c4b71e9317743738f478e8e1cda7a2c59f0b8a14e47a1c7270e031cec3804f418ba613742b282bf1e7f177433987170e7d3cf621d80c29e7717142f48f398e4a3cde3a387449e6b042c0c94f338b3e16cc2e34f31889a113c01a427d8baa0c241ac832e8487090c13e4f2f84de0a4a2e1c59f0b85) (ReplayFast.packedGroup 6 0x3cc07c8d328c47188c08d48e78bde181235cc05d0d71238e0f281791ffe04ca46bc2dd046a0ac415048c983f2041409d48b583f60cfc1b548a3867e0ab2444cf6f0d55215642a839490e708ac276910090ab41cc291483b8a4e14e2406c6fb0dfd1efe25684ef0a391e0e276846e866b20ec406864500fa0cd43c1807f0352081c37787bf119243247ef47bf901a191403e83350f0601fc0d587bf11c6129c8588888907720ec2b088d69077203447385d1218120368738335919213bc3df88e3066a22d42d388e700fe020c451844709ee179441d84bf1ef621ca3f4c44b08dd0cd619a84eb21fd0cd603f807d01020d541a787e9101a215418183350d3e19cc2b282c304aa235a882c49f2171440e32381aaa203148c28e839520e60e4287fc7bf20a2238a87ec5a71e9943ee180868d062943e636c873ca1d3081c28e50b989d2112c23847bfa1721c9c4738fe30f7e235a85cc8d70ac2239c2cf85d10dfa232487386e921921a6c85c85e50b5243a287bc59f0ba2136437e50f58daa1c0429b857f08bd43ce27083b5084943c627b84bea17f112c23a50b9a17242fa199c35d066543be074851b21db07dc06150eb86020d7c19050e989c222223dfc5570f7d439e2728782a1cb1a747b78f8aa1c70aa47b350e18926436423050df8b1a179285cc07f010242e286ec2250721436e275818909a1436636c872f0b8d435e2d685c6a1ab0c5c2bb85c6a1a70d342f24fdb89b63f6a868cfe906f5088e1118215842a030a867c4392177128428d487386a60d3c85d887306b22152866c12708e1432e08c81aaa19301fc04184d909ce13b445a8fdb1111431e0ad81d2a18b17742b885c6a1871cdc1818fcd0669430639e85a5101942fe1a78854a17b0aa41a050bb80fe02041a7833310a942e640690b786060cd285ac4a31ee942ce7f285c6a16304644064fdb888a12f235ec33f1fb5187602f86bd1f8e18747e4800d04e942be04280dd018542b600e825e8e33152c3858718a157014c7db507d81d641f2854c3c9203201b2853c1f7214b03ac06150a383420252850c03d01a20a44036509f89de076284ec03d0792426e80c806ea13307e408281909e6b132479a50978956148284ac1eb063a04c2849c3bf07d213a42384f2983be03cc2418133092e1b943184f1f80a60282297c5310a5d3c7678f842d08663c7278fcf2908563c7a1d7c4f10bc90eb61d783ad0b353ec604082e51f61186e04082e5065a186a7fbc31d1fee196c1394e01828e38021c5c38b0bc9424637386eb096d385e0a28e16a023404431b4611806e1842802cf5f0c1201ba7d2c233200a3e94139420b833a082a847c42d0d6142361c385e4a11701bc844c60d0da610da843c00500dd421602780a0a04701948115083818e420601b806ea0ff149c29e507d8a2a08ba83dc03b00dd41e60278fb6a0e3037c0289070a0ef0cb40f38178a0eb0da406142418abe09041325073840624c2838c2cf014141be10180c2a0db0e641e3506b81fe04ea834c1ff00ca030a833c4e10bb941960ce820ca0c718cc0bd506186060cba82fc72120bb1b24212505b9fba3dfc1975059862a1a143548378a0af04cc82acf5f0be9072e0e585e4a0131ac480441cd81c207347db50539f9a1cda828c5a70bc93fbe240820d1fde04ca827c45d0235413611f825ea097066c106504987460f32823c60700e941160288fb6a08717e43415041808e3eda81fc4390add40f67ad853ca0630374050502b8416405632690118c0e01ba806c0e11f6d402630180749faf03840504fd5809e02927e7c64f04193f162ee86af06f53f0e0f486b0838f071c0e485e49f570c7c34786829f0f1084365873c813f013c0e0809e9ebb187430580748e8f07a47d5426980be09a22f5c5d10bd51d0e2d98fd48be7020c2f945ed80c217b23a0c2e520610a7e040829e8e7f10b421b465d85c2197239dc2e720291ce62e88fc48c2301f430846978ba21a5a39ac1df20551cce0ef900c8e57077c7e147238856404238bc5d51f9d1c562ea8fd68e2717447c3471180ca3d722e7c5a70b9d01b602d806c80e7016c039406f80b601ba03ac05b00e912fe2e984be8977174c25d44b78ba612da29dc5a10a7514f62d0853c82f301fc0bc427380be09ca150c081054105ee03f817a82ff01fc0bf43cb80c20f2a1e4c0610791025603e8094878f01841e3417d80fe05f213bc05f04ed09d602f8274826f017409b413380ba04ca09ac05d026904c602e81308633169418c43178b4a0c5a18dc5a5063511962d1846488c7168c23144618b46118218ac5a506290a9604082a48813020c20445c58b3e17122f3c5d10bcd0cbe2ea832e897b174c25e44b98ba612e219ac5d506690cce2ea83328663175419845c98b3e172222fc5a308bd17a62e885e885470204151453f8b4214fa29bc5a10a6d14e62d085388dcf1cac373470f8e561c3a349c72b0d251c0e39587028dfb1cec39c46c58e761b12337c73b0cdd18fe39d863e8be31c8c2f846e18e461b82312c7230c491ac639990088d5f1ac435746a38d621a8a346c6b10d1919de35886768cc71ac433146478d62191a377c6fd0ddd1b6637e86d88d971bf436546458dfa1912385c7170e211b2638b86c88e0b1c5c38245f98e8e17e237dc7470e151a9635287128df31a9437d46e58d4a)) (q (ReplayFast.packedGroup 6 0xc74895438989be213c3af43878ebe0d4c3b4425fa2820c9438b83870f3a44f43e88309003600ac04382790f222384427875f0fe21f6c1bf838904be1f34426810f02ae44b418b885b0d061f7c7e68173066237d467e8e55051634123edc7e70fb63e4c3ec47db89c616cc2ea859f0e3e1ca43ed85c68fe31d7c18485b30baa167c26c8d070fb2216c3ef81730fce177435187150fe1341e3af8d070fb7124c3ed4d078f9a046418b868d0e62171a470d13d11c21f9e2b087e691c344f488a8383005609e43e883090baa213c3af884d021e44b442d87df09be167c38f8f6f062e1f32427c50f0fc521366ba8dcb065a3442424c49d08dd20e629c880b8e0a1a223cec387227a1f4a3adc301062d0e1e8a0802b0eb6206c13c83870a1e213a3b4c12703ad143e1a98085010e35e21c3c84f0ed20e1c89688490f3a202c287884d0ff3139c2f2450f90161e84157801b00561794049825f0ff2093c0458085010e356c6c58d37096a066c6c7850f1ae1202e00d802b04ca1fe43cb8119181d1e763d082af003600ac1bf838904be1fe46e5824f023236bc18e8dd2870f1e841578085003600ac2d484ed0bca0dfc1c3825f0ff2093c3ce880b0126354c18e8d828f77370c0ce8d368f6310142038fae8f3b02240438e491b0a0e146fe475b855e00ac00d82631a0e1ec48a083250e2e201c2cf80bf01121d6c3ce87bb0d2e0dcc47082511d091eee157802b0036098c1ab8797005609e404480871c9237f474387670ad236140ae8d0a8f3b0abc015801b04c609e42ea80890f3a1eec184856310720cbc1ab87971bf920e626c859f20a51f262cf83670d2d1d6e157802b0036098c13c80bf06e61d6c41c85570f3a0d9c3e4483990720d9c470475b855e021404480871d0a3ac472e8d9705720a0c76d875b222a06747364d07a2820c9438b802b055e021400d8d070706098c2b48d61065a359446cc8d90f761f062a887c091b315542ab88d89acb369415a8e9c9ac30abc015801b04c609e404280871ac21e7441c855704a239426b0cd61056a37d47274d619aa2357418e8d649aab440c2ee4d11810a021c6d68dca9a0f1ec42f180bf1a0e0dcc1c94d07855e021400d802b070a341c1968d5504be202a683c2af003600ac6c447b1a2820c9438b801b00561ec41c6838502ba34446838d6104ca392a683c02b04f202240438df91ca6396472e8d07063a3662688c80704563442685c02b04f2022473b8e811bfa342c6ccc2850f39355615a82b11b3134461c2838d005609e415780850036097c68888331aaa0cb43cb880a9b273d647ee4d55810a02240498d931aaa0c746cb47b1a2820c9438b88070f6136de39386851fb91ec63d88e7c9b13358412f8e4a8f6302140448087070e36dc3d891471ac3021404382b5056235823d8c37f070e34440b987b11b1235d26dbc37f070e3444157801b0056097c72581731b0a1ec46c4c32d1b953446157801b0056097c13c808501121d9c3ad8763049e392c6fe832d101736241598e8a8f630abc00d802b04be0e1c1bf8279225a055c42d882d0f62344440147978f2e093c12a87ba8f2f1e5c128880a9aeb02246db8d75033a067c6e34d759b6e02140448d3b033635d26c2c085011236140ce8e689cfb022c04485e51c8f16242af4d7989de08940ea480786a60214043821d2246073c0ea810f09b2201c7c5868d0baa167c6bc4d118112093c7258dfd065a39f468882851d1537f67428dfd063a39da6bcc5650bb9216e045808709d2451238bd14110b61c5c723878902e622e46bc84e7119d35e642d91410e2e391c3c48173117220fc05f808b010a021c26a844b225a233c115837311d60d9c6bc4e479c8e450c89f8ff90fdd391e04280871c8e1fbc8a184d909e213ac44788b90b4645348a7810f043a073a8a7c44508c60ed446e514d8aca175487c514b88c20c5c8a4c68d0db5451e6af82b91cb1392e0428089010e356c72482b31c95451622584d4a2870d4c0428087043a0752723c3531bed1c5e8a18e470f8a204c1278716a287391c41f802b010e44fc13c87c51bea093c409513f855e006c015825e9c8f44f43f74df7810a022416c4df59c8e0c746fb4cfd863a33f41408df69b5b44fc18e8dad1bea06846a85141817e00a409d513f810a021c71b8db50342357289ec3512277021400d8089005644e613282d89c731c8438285369b6f021404480871abe38e40d08db6a26f22f41b3882ca26b0b64899c01b00560992898c3210bfe17127fcc5e3010a02247fc51198baa1bf26e5c085010e36ee6dd8d79a232372c0cf8d78a25f1a6c3484e3d9ee21d2a6ddcdbb1c79446e346911a8bff17fc398512d8052006c096512b8d460cc2894c5631071449e1818f7c8e7313d41b38738a24b08741c85123810a021c277821f03a935b60d0819b1ad94486373874aa23f43e422f511d8e021bf42bc8538a2371cc42e24dbb9b7606846b25119833606746a04d81833e360288bcfd706aa3eda88ac0e9071a0bf2889c0f90d7144461488ec6a21f0b9c0f78fc8a21b16d42f4510b81d244260fa80c2a20f03a48765101858e08f415647458e8a1c927a1cf430b8943fe208840f1a85439e7f28f32a137426c1e34fe19fc212e2864c0eb01ba3522860c1e501f205e2827c045209d42c622e84948c471174311806e9fff) (ReplayFast.packedGroup 6 0x10da6d2c2030a09360602a812c9acb35946c08e449b4713b42384d998b7616c42db8bd089930ed45c6410b821613226cbc06301b6030a6c9c0db2081363e2f182a705b1362e1638ffc9b13112c2684d8786e60dc41a5834691db23b46c3890704a624226c3c24f04a2246a476c8ed11fe09544774d8589de3d326c1c2a905a535f62b085368f3b16bc293879d0b89220644084931129180618086009af3149c2a885c50e4e1c0438d85d70a6d35d614282df1f7535be26d844508bd35a62f38f390b8d1e9e1af87448f27132c0c947578f4e1d5c08c87929acb06840cd8d6e8cab195412e4d6180ca05aa6afc1ed1aa7122c099462583d6235219cc11b0c4a18da0d9c0c1004a06cc19c81909a5f0c743954d2d83623eda692c68d0635347e2d885c69a2317147c783169a1708dc1344d0786363416405853e8caf0b8c32b4d0385023e923a2c7451fc5340615c8f4699fb446c3ad4cf58aee0c5a679c72719e31a143ad4cef89963d42475c6bb1f8e3d7c7e4800b02651f8e3f18d1e91c3149c29b48d585ce18ba462c685063522f645e8e41033e35f245ec1a1033635a2450c5ad0bcd224e1ae8f90910f0794889487f8e4e218e342831490af094c7ee485390a633d4676819d19e5214e4298cf1033e340a429c1a1033633ba427c2550ac614fa426c015000e42a2421c2fd0add20fe35986048ebf158c3af483386a20bdc1ca465b895e196a3ccc44308bd196e32d843500d2018c3cc482986024162411c39921391e662ad83fe8cb7196c3cc480790160c52401d00105e11e664038325095e20a40338ed700ca38bc7958803104603044198799063a0dc478a483385120a14796856d1dd520a62578803105201940348e2b00ce382c411855b1c66150c3dec2890f7920b641788c704de1eca414c807064a019c034880309063b5479084af104603044148799063a0dc4787482980ce01a476a8289050a3c9c2b68ee8904701a403280631a5e34042418d2c9007201c40188ab0182019c192886306e220941af8ecc900f12bc32d880690373b5c2418e0a900f019403480671e0e3bfc70e8ec50906200e450882504de1eaa32dc0c10a0d04de13b865b026d1fc61af87130fdf0de43f5c6af0e9d1f8e13f8d248fbf0d2c1c947db89d617923ecc28505023a223e9c4c508191f462f091388bdb182435d900f078d09d62f682748f9b13c423744c98992065a0bfc4b502fd1f062658f688f63015c1df846b07fd0426084813a8447088c28f47a18456059a015c06704f200ac061479d8e4e1c0429b47978c7a06a23c8c34b0bc91e361e683fc8f03160418c477d8aea15dc8a5451f89de147a3bbc1f50c291d9e2d685c28eab42140e945cd8d961c1a292c5650126135e39086c9084d0ade00e9026853b158c12882ed05890a6e1af837a84cf128485c426380a6029212fc5a51b25044e38f8f6f062902462078eba811f023c3e9881b04be006c015852510ae214c13187a104a209bc73d408f84be023c0488387056d0246047850f0b9a044c12f87ef0f120214043809301221ddc45c409191ba02fc042802d0036216c44783bf06e623ac1da83671b45023e08984d704be1d9c42d88b90fde1d54045808500f6006c044802b010e2374409826704aa39346c38e951d0605d40bb8091011e0a6c14e87b08eef05cc6b1476d902604643c4476784be044c26b87c5111e1fbc016801b005623741df8263076a0944748475f84a214fa26bc4d711311d4e29385a10c01135e26b835304be02fc1b9912489af173412f80bf010e135c28183730ea6397c7798367226e05cc3c64753916213dc46a4717873a3eba292c02b04f1135e26b825f0a49135e05f808b010e164428384d68b9b044c12f883f070e149625785cc870f022c044858f0abd0ade25685cc8227175412f91410116021c2cf8387100e0adc89487671066149441184e3022620b427384d31052210c27a85b1080f1cdc79b85e68227208c27191290ea6167c2ea808500f6022404381730bba1cdc3238f791fb6024c2038d5f1aa206ac0d4829d022e044c82a87348a4b216c4168173010a021c0498d62856f450412f8387100e16cc292885b0e2e0adc458856510b6200c272859f0baa177437e868d0e4e3e2c2e3810f09221ce61158168856f167c04280890056021c26f81730612175472d8d631bf60adc2ee86a306620c7413c8e568e2f216c3bb87170b66167c2ea84dd0dfa1c9c2e287810aae1f02292c38704be201c292875f01160214043876d110e158c04984e51ac605cc43f84d30e72224a3b6c38704be201c292875f09c616cc2cf85d50116021404480870abe165426a85650126358c39b8173226e22f479b85e88ebf1db438b859f0baa13843af4525870e201c3be84e709b20c242d9859f0baa149412f8085003600ac13180930f2e361a292c08b01121c5c3b68777088a157c29286008efb097c3be809311060214016801b118a0efc1da8d9a8b0b161436c845e8ed30d4c3b1c5a9075d1d7e2ee868d0f021d8c12a8fdc8e2f158c3c0438784be0e1c3ec884f0ebe0214014801b010e1f8c3e6812d023208ac1c4cdc91b72067469f43878fa2097c8a080850056021c42d87df071209e43c88717070e1f4404381731cae09bc3f5471790b61f7c184859f0baa021c278875f02e61f9c6fd8e570bba))) (q (q (ReplayFast.packedGroup 6 0x29241b38a5a9e6b13bc2f248a19e6a228290dc09905ad48662778f62a42f0d5404c82f505ad485600c802700c601a41df83f8a31309548c45213888a136c8e94d059a0a0c528d6c255235948460c484d4a41f02f41b8520d94820954556520b843e148a904c43907fd147e27a851ea40f0d7c1bc5205888a110c5a5520389563f7a900c4ad0b95455e12a9156a3ff1d2c84251fd89523f7a849c68d2125474e8e98736a3f712ac20051f9a3b20b12573c5b70b722b9a8fbc7eb0bd13f862db84f7088e3f842f351f58b6e3cea8f9c4dd09c22dea8bbc44522ed47c62708b7ea3df13c42384807900e14e28efc56323bd47b63698650a167168485951df8b42095438f87038e063dbc18d8315021e16048ef84748dcf0c042dc86e6a167095485951eb8aa2155c4f442bf85320afa8f4c5b90b7e2e728f3d14908c547968e98682a2bf09548af519384a6464a8bdc25522f546f62ad91bca3c713d42f551e182e2074a8afd15f1415477e1d9853ca3bb39347c0cf81229929362db85b91499476e09384a708e1476633b87088a9709bc2a551d780d2030a1d6c3ad079947561da8d6f20aa14fa82ed05d0dd93ce62e38f390bd13a1e2cf8e86a13b100c84e46b79f421ada8e9cf79097146f625791bca3a3014c0eb51cf86e20d0a863c161218d473617687f0a3971cb4385854aa18b0c047be4b7789c22dda818c1d32062075a5bbc4dd16ed42ce862868d062a15f42bb90b2a3930bb41bc4023810e008c8e251918b5a46428e3c1f503a53a162cf8e84a38b0d0c1a2808923870c3c1888034a383021c04281d69efb16947be50c58e6243128dfc11b1f4608328dec3251ea9469e27891a6a2eb049c8ba50a38882160c85144678b22119c2e547ef8fde17a28ddc24f062937e627b8df8a37313dc45051b7a10a0d7c3f750a3a14611d28dac4dd15d546ce1238fcaa3630c042f488630e9143c622390f0a34f129c8d351af849e45328d6cfe323573d14393858110c5201e2bb8806a353156c1fb51a7824e11da8d2c80b1075467e2b1919e896f111c25b51a384aa094c4be51a189ba2eba8cfc25522fd467612a82531305466e27b8b9aa3332ebc26f8962a32f137454a50e78b3e439c580519589ba2d528c9c25512f546462d785b1174d463e2cb8340a31b043c0d5518b849e279a8c4c8390635461e2728962a30b1294238518389ca23f28c0c4e512bd24662728918a2ff169487d517d85da3d3a8bdcf6f229945e61af8828a2ef111c5b9497584aa094c4ba5175843a07628b9c7030d5545c610f851ea2df0ed487a516d89ee2e5a8b5c493173945a62ad8f54a2cf158437e516583260dc41a241138b4a044a8b1c439212d45862ad84af1ea9457e1298984a2bb168c2708720a2b709547ecc5270b5e3f628acc3010b7a17e27c6c3571f19455e1298976a2ab202c18d511f8b46447a8a9c25510ff21fc79945cd884a173429e515189523dd2892c5af2249453e12a914d86020c52692cd250bb9452e2498b96a28f095418d50fba1f617728a2c22b0a39450e79f82c2a0bf024c82f513f8232410289cc4e109ca251289bc4e5129144a638387090d1a1b648948318a0831df4820512d89262a2a895c35f204d44a62c18462a24f094c41d51258aa21712891c68b0d1a1b642ee857b08c5445e249894ca22b16b42da8bcaa2270c9c0b24f5b9eb614e243fc30110fd443e7c5831706022af2881cff70b8d43e60458f3108de11c41d28123006943c627b84b6a1c316dc27b85eaa187167c2d08aa8a16f167c2d2880ea15307ec1b750a3821e0c5a84ec1711fb5424e2c18314a10b16e41af85e8a0fb084406150598baa169489350558db21c1a79acf350e95410e18090430eb5414e7c085e8a083171c745c7270d0a1b5474550278bfa1d6a779c5d11de533d637e871f0e4e3dbc67a85c4a04b046418d500fa1f2118a7fcc68306293fde46287269fdf43d43934fe58aae40927d2c4431f493ec601082649b5f36bc0b64f7fa16e3dfc7ee476786ba2cca397c6d90e5e1d9a7d2c1190b624382679ccf31e653e462d685b715213e3e8688f329e6b1ca47f14f2b8b3e168c5424f2183e2030a779c6fd0e4e3f8a775c5d10dfa1c9c3b34edb8e4e170a232c11908ca452418d4ed7820204b2766c1f1045d3ac61ab83929d1711842c183169d1317548614d558b4604646aa4e878ba216b48594e859fca1722741c5ad1d0316cc52c4e7d864e32da292c4e50a4939de02c90929cdb078c7f74e6983ce3ec230dc1e70c351d0e2ea87429cbf034c21b479d8aa21e722f6c0d30bd9397602f910e9cb7033c1064e5985ce3fda6cbc0851b2d05fe0f4817e8f7f087c3df48e381f2238a72ac03f2145394e22390f0853f0b9414f4e5181ae1cfa32ec0d50cb91a5e2cf8696909313b44244dfb89d237ea6c5c0591b151e4e0fe87929c9f07fc1b94e4d86be1c4a725c20306e1392607091169c8b07dc83e473580ba1cd2085c1fd02151f9e2b287e69c8307f479a41cd809e0732717c07f010242da715c5d10e41382e2e885d3117537f612a82c29bf706246c442c19e7e0b026fcc5b70bcd372e24e8dca9beb16442e54dcb88961e0a6e4c55304a2158c41d4dc7805e007413246198c32000c007909a9b73034413a43cb87320f2a6d7d06b02dd213607080a284eb213413a4dad8d9e) (ReplayFast.packedGroup 6 0x43c2ef85e10b4e16a48e0876d111d226e2d4801b077d1eb608c894e8f57177c87742158922177c966889b0f5626343d6811911f208544eb489b8922169c44d8a911152229408c89531736177c10acf070872085244dc54f0922177c2ab8b97113e226c877c439207e43bc7ef52cd8b4e16a45b985a916e2155c4e44f078bbe2dbe21d82290a4525362ef858b1e0e140a43cc5a9129a2a2c08c8b6e8edf16a443c876f02321ffa965c4830902335a964c2532461152e2de854a8df71bec34152c789c63df21d7c5a906aa0eba82dc30320b5496612a88069d6f094c40345ff86ce16cc2aa88cb0bfe3f8a747c1fd24b1232e13788ca8fc73a3c3f18d169d1f3adc14282811d1d3ade73f828b1d6d46b62d68563235949c62d484e90bc946fe07981df237d494627892509c77011c9384d6380ae11ba197c36706120cba6aecd5d1c76358a33ec67d05e1040e080810309a138fe27884749ba317842ef81d29abb06846b14b6b8342066c6ae4b1396d62c4c1b38acc9b9b031c0364dc58b7a09bc460469984fa0d6434c4dc18fd60a6a6bdc49f0b95359e6b3819f033635ea6b3cd67034238fa6bbcd771a7136f66a58dc1033a37426dacdbd033a37326bbcdb5033a37126b1cd770336358a71dc19f1c754b164f8899704aa260a961c24f04a22aa24fdc9fb14a6093c50749fb84a609444fd52c1852201d233fc64f0cfd4afe01b8094a57b03e409952bb81f205ea95cc35303a922560ef8894a56f12c40c952b589da3e4a959c2890a8609d2958c48309294abe1ce842f07914ab627684a10a3a059c2388201021148fe276923e86630c2419852ab8d021972954c3e70a454a9e75e831d1ddd4a960258264a547035c10652a19b8e04ea315c3ab0799187630e83c9001e005413444498c5617c4224924ca3572e2c2508bc2900f46ac2b98806a35746ac2e250418232138c820529f81a2200c0364d1f8e4a347a867c4ed219d4a763f590848e5f110c249872f08c147ee21c91faa243448434346f589f605ec31a86f4a4a33cc4237500386a2400a7bdc05924a112e67bd84b8a423124c90890d6a53712d472b4db985be36e271ec5b91c7a1c4a852c1f1010e429294cc1f103214a5e02d8fbaa52b00e407a819b019e4046808817aa52707b4240924ca52310cc836411d8c523e8408e528f81ce018c837528d885e0e741e3528b81ea07740bd528983c6396a943c1050f25188e01c8622a50b0794099438187021792941c0e11f6e00842064d8989d23622940c4eb20a11cd6067873500724012678ccf10e9149fe2d48790910312448668880a4fb13ac0c4834f218d49ee0c49279869e0d0a866c4f1219940ae08c875a91cf13c4093918491a30c0c19848cb86120c7a463c065063a387244ac0cf2055219e2528ec2905f0014099482da10a41f47b5480580d2019c75e848b1d891ece473806c8cb71ecc4638867105e201446588950cb60304034806700ca23441b8882d06be3b242458e04918f20148de88ca91830c241ac831e900b230446385270b5e158440252118e4e1b543cc50bd869a42f2402cfe510093c7627a8f1ca3b713ac90850c389e2476a6cbc2031b2d360e1a68d829cab032472a418789d6061a3f4c4e90fd1426e2d290c28c0316943004d798b4235e22fbc05d0bed090616382408e8f01fc3a348eb80ba23aa399c1df249917b62f68f5f0e66004c002909aa23b168488e527789ba1c7a93ac1191f1549ce2508da2a1a343442e251458942451210ac2150a453c1e043808b09a93bf6783848b1df9008e1a780bf06e2008a938c0db0141427e1a98225213d49be2228462a4db13d428e436f84060dba583cb0716d947160fa81ce830b00d40c291c4a4d7049c10f84a10a3a073c0858470a0a70d748298fdca1d313d4874837aa4d313d4250851c9f473e8c08d52678606495a932c34f1e69498e0878266a473093c91c52618562418292fc29920c149760438089068d496e2708b82a4a3022c928525984060d0a92bc35d066148961ac8a58830f061c91252558a0e134a929c26f16b142b601790aca4a30e9401a4eeb8b3e3baa927c9cd04de2e02926c0f30265492e17b82da9e3b10c478e43b1876210325d7d19b175d12ce34d871b09660cc2795c5a51e5549260d881b702dd43ae2dc90ea910f122c4434b0796760d64583524786ba0dea91cd1c911123f72690c18309a12b3e91c8ace938f00e403749af8aca0b124cec9ad136e0d644e3499b935e266c4ce47d99a42343c3ec8e7aa48b093c7ee5243968e0d7458d5241855a157a91fc4a10a453f5e0298fd6a47b08040b64d21a47a3482771cee31a560a1476749af86be0d9c4d74f398b5a3ce26b4c5ad1ad12b3e58a8367159d48de2d19236a47b0a2c13f8d1a9dbb34a476e82851d8d075e2788f31006a048c238419783b2075c10881969d1316947444ab786ba0d7c55b523b86ba0cba690ceb30fb2348230cc0610c312c265848367158548e61af835d158141f6349874a95cf16b4573421b843641f2910d2211d660a24690523789c23a2291ac30306022aea919c7a30aaa21c2918cdb71fc53e067c09084a45f09bc7b545fd8bfa3f72916c2370c3548ae4f5826f178948a626e90e0a44f02640ea522588a61342740c5c51fc63a02911c3591051488614382911a35487e27f9096a43b)) (q (ReplayFast.packedGroup 6 0x1b4c7288c7f18060f242b48c80980712c42658c03188d0f262068f6900660e5c63b827908560f242a18c68980707742d4806f252a1824607864f009e04b40cc92a297eb0bdc2b58c61007a3b742ef85e10b5244d46028bf9058e1f44037860d0da63944603840f1806103425884cb17ea07540ee92951b022fca89acedd055e44d266ec41519b944d689a841918f544d62d48611033206846c08419183d31866298c611fda10645fb51138bc20be47df8615010a44d276ec5a705ee0c9c974911301fe04046258dc718de3b7401792eb040632ec76e8025005200bc88980ff1b8e31bc0808c4b25d6442c62b80cf186a03c4018907b0c06189c6af83cd19613f3e0f28fcea5d730d46568279190e0a041198e58a2273b74035858d0b4e162c17b92e9027204340f89112a5d300940148fbea5c3034c0678c6102c232d273ec5a71cf94b766378c1725a73ee408b4edd8ad23b72967c5a7064d3ee696785a71f724b72967c5a725ba124c5e092c784a627aa92ac02f04f13d5e241847d18853b7617b8f571db9488624081169eaf3d5c017827905ee47dc91052499876335460e92cb022d48862d383271962150c64351f780620f327abc031079a47dc6e38f572442058c6374f5785f247dc91083eb02c605340ac8f57195e32ec61a8cb10a6a122c5cf52218ad616a415b83f6a3ef0bdc8ecc5a7064e2f92803c15b17c93fde09c810c9f73124c5514f57804a00a42c6858b018608040fe810c8f5708bc25587aa9dbb169c1938cbc8fa300cc01087d09d371ae44758d2980260f1a687c2831d363b1c1408d2885073b7414482831a1d3b7673d828f1a353ade7b381fb0681346610c85209a1b086428e4d09a4423b720cac1fd098606525f8c35d06be2aea5a9c5050d4a030a3f1c7e31a322fc468487e31a322fc46864b4995ba2c741ac8b4896472c8c574835916a539e64c48975138134663f1828d051e0a0c68c4d09850e342271ac565058513062608f50913313bc10f92029107220c24988989b83110c24984609b7b04649634d659aca36f26b9c49d1fbd23662d68f3a91631374458438791b20e1a6b8cdc11c991a9605f808b010e49522acc0370ab23734352860c8f771eec6d94c8b9ae238d40cf8dc297e30a24148828f1cf11c5e21787168f8b067c6b943878f8a0e1c7c14bd78a0e139c26a47c591ba1f142a988e492a3022c044855e922b02fc283466b8112021c33548a98aae094c7fb8fe291370d34164834703f6030a440c5db10f7155c75b487985520d346c1886385b21dbe06f8fb6870b0d748fb924682230c1c0888316842b158c16291d90a79047e1da8a84811f16342f08089010a497416b808e822f045c10a8491021e047c1c2891508ba2f5a08bc1170b4e162c3b7888111490e3643185810a750e167dc838d022e3ee443d8385042221e243dcbf11f72057408f83d907ca21ec31486311ebe3e8435f8609113603cc4a88be708ba413c0cc88a892a300e403780ad01a232848368c9e91372f6c619803901a201ba43dcbf107ca3ee408f85a912a222a443d821a870b3ee40ae889b00723294037811f07092fae2658f5692a33ee42d3845d18724b4c4a88cbe97af169c2d4924916e5226e5f58c8b17ae226c20c8be69137045c7dc889b043621e27cec265054e0b5a645d0af1f710e167dc85a7064e09ec1ba83851f3a322a652c0d301a232927cec6030c16189c34092d3187e30bc61980d3050a401a645cc9d191603441428f9d05be496680082f297e33ee40ae811f042a169c5f88c45195600e4068806f0c06189c9698cc712a30e14193438d8b4e0e34193411f9f72051c0a28be50072047c65a80d300de182437190b11f72051c0a28be50072047c65a80d300de1834369821512a1047e7dc8215028e32f408f845d07ca32ba08fcfb9023e0874454c2150b5222a4924d2e914f5047e7dc8147028a2f9410a8cbd03e6045c92480eb07ca08bc657845d25c2047c63780c701a209845fe82cf1935492608b8fb9028e05145f2803903e6085465a80d300de1834369895108ba047c11780dd08322ff24a8ccb5259e32c43d6c42b086d047e0cc8fb9028e05145f28039042a1244311806f002603d4302860918961acc7d086e324920ee408f849717fa158492c861088af2e2412989d2862725ac1298904822f045c7dc821f042a22a4975845d08ae04643d6831312a14bae08b8fb9043e22a410a85a925d32dc497092e6a5c716cc88d914c822f3ee411582150922043c2d385a9022e0c9c53d845d122b05ac65783ed1979045e7dc821f042a051c0a292e3122a117408b8caf197a2f9496783e5196232d4215908b81a6422a8d1c991153e09445024fb99f7212442ef8fdf1515462e8d1918b14693ee62ef8491042a4ba47ef8fb913ad4ba697484910bbe3f7a974c5a7172e2e6c973c561100d4b962c08314a5c716a453d52e18b5227245b8825314f54b7e35a86dea5bb16a45bf89cd04a629fa96dc059204340841325019a0324a3296cc56324b135e6112851c8627149c2d785c51af21c9c18987010a753e7e7cf8536a5af406403952d5879e0f6466852d383d64932968c5271c714b3e65e83d3195d4b360698fa89153169c45447ad8f5a2a3244dc02d113543462ef821904061472454ca910b4e16a45b9811912a5227e2d990d08edb) (ReplayFast.packedGroup 6 0x34c2950c2031a9a47662188cdca377035406891359a6a2fe46764d5383b607fc0fd82031a623ffc6a98d4c981307cc0f88c08a22707fc0fd8c09981234c2616c03b185943fe7af860900e941de03f85f6a06f090c0408d3aa05315ac69e501381a64a5a808cbf519d93fee0ff813a9fdb1eb436986309ecf03a48114f5385be3b762b48d3c826f07ac02e831d026e3f247e88659002209da09bc00b001a04da75bc3831c9539f62168f5297af080c2ae8bd70a11395604583871a8e353c1f98cb31a9137c62b48d4e9ba3018c07280c29abb078417086b09a4302041728fc89a1710ac672c4291a8a33763158d46999314442834cb387da43fa64cc6cd1ca1325e16e82df1a76090c69c4c9180763242589c43316263532648c0d300d931ce06c843698a70ac481b4c2d9f2e34da604cfb51a6530160408d0a97ff34ec45a8d3297f3057469f4bf79a962fd60b18d3e9673159c6a74b13885e10ac6a38d4901164a3a587c07519d918be3178d30960f34c469f81471a6a07744648d32959f052c69f4ac9a1ca234255fc35501320762444d1c9111246ea1c4cd5d07111d9e3b38b64929b2c4c59c8359160920165808b6706b22cd23e8c7ab15960d9c58847ab86be0d7455e475796260d7c1ae8abe8ccf2b3c583465395920d9c5874613869a3ada1e4cb47127e046453b425d89d6348212dc25b1be210546a4425b8832103c6a34027804e096c12e8bdd0c26054c0b0814717b22fb45ed8117090612045f48bef00d20f22309c02717ca097612d85a705ee0c9c62b825d02be39f212ec2f70b4e0c9c12d8c57028a30d412e8c1700c6045c2408cbb079307dc889429f98fa30b463b87ab181d097612d815702a2315a12dc0271dba169c2d482f7064e476412d8049027e04b461a819903be15ac65a80d72546194436987ad086e32c4214862b1965096e2b582f70b4e0c9c60b82af04b62ff472a86130c9e068401391d9040e177c65a825d186a053473e852325ba4a8c0ed92a084bb3954309864f0342077c951425b85ee169c1938c17004e476403182070bbe0be416482cf192e31bc9018081046a4b4c0218e7d029a0fc41ef83eb186a096c65a8cb1195e01740ef80f3195a035c215839905ca3eba12dc163040e177c90183df07d60fd4637825b197a30d46588caf1976122c814425ba0de080c4a6421184f200cc1e64179829e2f9209ac1df090604d207ec0f30bed009e2d382f7064e16a476e83c901fa096c16480270b1a0bdc1578c97046a305c0bc8199036208447b38c4b01ea0dac656829f0c7241da0bcc0fd0792021417c90230b523b741e480fd04b60b2464b8085004e01ac17c82f702d605e428c822f1d9a07d462592eb003e3eda0bccc17186a01ac0b582350102016c1578cb525c205e41178ecd03b607dc0fa8c4b197632b421682e50cce0a7a0bcc05b0a2632ec2168179197607b404086270d62493417282e3100a442c656425b8382318207ec02701fa0a3c3ab41798c0641ea07ecc57019e009c1e482c9192e08d4042803b05f20ba4157806d0c06181433286330ca6097412d87d103322fd408781b718960a7c0ee8ffb06f21aa43428f8b062e03f40bc4bf580d605940328dd103f2030a3e8d0ab195e14d43abc56919790f2617b83c9259e2ff21e4c3c9004e178412382d908221d5c17b92ce8eaf157465943c98bc2009c12382d91dba16a417b82af07921d5c09680570fa215ac2ae8bf68fa330145ff856d18120a3c29a843913cd1d5e2d381990c220c9c5fe43c9879215ac60f43c98bc2009c12382d90112169c17c82f7055e0f242b683270ead1eae24181168eaf16a45fe8cbd0c220a3c0cc81a1033e1d5c62b8c4b03e21eaa1e4d2cf1969009e5fa802707920b1c3e885a91b4a10d40358569079a0fea5fbccdd19912fd60138bf50ad630125fac3c9006e0b1c1578f970ad215ac6488ce5193208dc17182890542404c6e643c997ea009c5fc8037018e01bc30686d307921eb463b43c980d2009c5fc80370bc20b6404483c9220e31fc216908a804f009c6298bf7059e0b24635808107920be47f68199036207046238c0f007203d4034808500b6441c03790af2046442c63f860303b630b4639842d0c4e18cc358817906ca04c27f6c02700d2314c5fb82cf059231ac04080850792016c76e85a918c2303c01c8fed003e441c13c90af18fe31a403781db085a0b8c7cd4fed85f23eda013cc53086a2fdc1e4806b05f215a401383fa98c3013c0964027859e02142d4805318c231e41df90ab004e06640d881c1220e311c6078c7f01ea00e425a81e92021318602985a91805314e1678bf497ef0b3c0698bf58ad631ea1e4c2f70792033c0638c531fda2fda1e4c3c90ad616a417b8bf518f633247f682c700b21f441df4bf587923b742d482af17ea318489a8c5b17fe18440cc81a11b02306a89ac2c70fa216a46d2c059077d31862d48c5318ea2fe430881990342303c603c05702592fd61e485a9059e31d40298bf518070e941df4bf587920b3c63a8053059231ac629805b1dba177c2d4858b18f210a4601806f000a00e4607812d036e066462384d51cd20774639920317ea18ec0bd84b51b4a31fa5fac42917e9300e214860d17eb1b4c72f43c98ad60bdc01e8c6117ea0b3c63d806f0c1a0f242078c7887930b3c63d8edd0d7e)))) (q (q (q (ReplayFast.packedGroup 6 0x34c405b80f103be1ae2119c61d23ee351402f8d310906352c17a8d4d0466077c8178d34846705fc02f8d3124aa34e41ee8d3f0c2e35048fb8d450906352c17a8d4d00ba02dc7e486070cb208cc1348eb71a7909a614282ac8467495469c81071a66017c698805d016e00bc60282691a7608cc19f88a3116a34dc88082af06ea0bbc69e465984de01d480843dd80be34c405b80f107b9185e02f8d3124aa34e405b80f1063a0f760bf85f686ff132c20642f580be34c40f691f71a8a122c05b80f10c3a1ae40bfc08101064a8469d410782fe041a156c16319d905fe92a8d3900be34c40f2807f23ee351405b80f1004a00a4003861d018603b46a4842b1a7e221c2fb8d4d063a3adc6a0410780be34c492a8d39020e0c746a08171006200740128029000e05fc02f8d31000e05c469e810724aa34e418e8d411a7e0bd46a691bb03ca02dc03f805d07ba185c31a80f1000e0dcc2ae832905590bd6014802500620074725837306fe470c17a834687bb017c69892551a72041c18e8d4102e247dc6a28031003a00940148007085e351c2ae817f86e6470c6c341079a7a495469c91f71a8a017c69880250052001c0838d4102fe10ac58980c3219233b43958d3482ff34f40838d412376017c69881e500fe47dc6a280b701e2009401480071fa2122c2418d4d1a9641bc664902f17ea03ba083d1bb24aa34e408391f71a8a017c69880250052001c21580c31a92039c8648ced1a5e34d2083c05f1a6201fc0f280f1016e17da02fc007020a041c02f8d410d86351c32c8029004a030c0628d33016e03c46c3837306e20ca41ba82fb1a7a0bcc33d863502fe0f72361c55d1b0d196601492551a7218bc6a786591a7615a42b3855d1a7a35246a38285196633b232cc105020e017c6a08299000e361a317c007050e0a2469e8dd119d9017e0148025000e030c30e81051a66495469c80310c5e017c4758d4680bf00c432c83cd1a8a18740828d3300fe02dc0f392551a72017c0148025000e030c317861f0d860e74003840917af12c428446598c3a0414699807f016e079c92a8d3900be00c40148025000e030c317861f0d8635345eb8d47096a10241ce865897af34cc475c05f0aba48b469d462f8c5e35342198659879a3512317c007079a35142158d49087f10fc283461d804a00a400380c5018502de0178279016d0ab60bf8d46816f34e41718d3b05ce3504156833f000e02dc1eecd4d05eb2f5c2298508816f34e41718d3b0aba351c1738d41055a0cfc699832905be34f400380291ba233b4012910b1a6a02dc07884b502fe18dc31d86070d8610240048136855b34e416f8d3d000e00a41738d41004a030c1718d3b005e0ab417a836a84ef078c73e425b84da01ba09bc0cf00dd04d613d8d38802323ac1e34007800e3524008813519c901c62148cdc8023001c6a481db07ba34d40088d4103fe07ec1018d311ffe35340388d4b090204cc317863080e301c48084011800e3524136825b00e233b409b827b1a72017c0ed82e700221874698401184f634e402f80071a9209b409b81db05ce3f2432c831d04ee00442fb4137800e352413681351a8a09ec69c807f016234cc0fc81fb03fa34c46a08d4d026e12041ef8d4a80e3001c6a4826d04f634e4038807f0006002c69981f903f634c46a09005212901c61ee8d35000e3524136827b1a7201c46a7828925ba353403a873b8c1a18be3698e5080e309ec69c8f53000e3524136825b04f634e40ed8071050a3b721eec0071a9209b413d8d3903b607cc0f881f50e7634c2136c0d301ae44d212dc1351a8a09b467683d51a8604d46a2862b000e096a136c3dd04f634e4173827104da350487f911287bb04d46a2827b1a720f746a58c091a860f4c6a782891cba000c3174c0984f634e402f81db007a3ea4317860304de189c358807f001634cc09881f91a610f7609a8d4504f634e40ed83dd07a2353c6a18289007a4a5c0418cdc826b001c6a481351a6207e4699807f03b609ec69c805f03e634d406b81ff1a820b9c30ec2011cfa353209ac0071a9210ac13d8d3903b6187469a80d7026a122c6a6820303fa1cee6a08d331ffe0b9c18e9076826b001c6a4861d1a6a10ac06b85ed19da04d45fb461d800e3524215827b1a722fe40f881f703ea33b46998d4d1a82034c245873a826b001c6a4842b04f634e424181351a6a2fe40f881f519da34cc6a080d30e7504d60038d4901ae3fb409a4007800e33b45fc8d351812352c30e863123b234c472c813584f634e409a8d53259d47660038acf19d9302600390108c3b1afc6048d4f000e33b413d8d3907e20f6c1f38d4b1a8a350c2a183cb08fa120c30e8d4c9cb30f6c6a24c09800e0fcc676461d840234c2003cb3904f634e4144861d019e34d40f981f103ea34c46998d41063a302472c8f5f000e1824039461da3b209ec69c828903b64b846a285430c3a0b9c6a090ff1aa5397613d8d3905124b746a680750c06181c3138e5d1a8207fc0fd8d311a6612047ff9284a5c309ec69c828923b20f3c6a1803d0c5e0b7c814462f84f634e402f81db1f7601fc69981f903f618ba8ecc27b1a720a2405692dd1a9a10cc8ec8d44a5bb09ec69c81db0402080c69888d51a8118be3178d40a59f0c746a052a18aba351a8ecc0ad04f634e40ed92a11a8247646a6820111aa) (ReplayFast.packedGroup 6 0x351e0fd86149a07149c2a884931a052ce659c82da8b933fbc2e44d45894e37d48614d438d260c7a465c5bd1195350617b8b392495340e68187989a7f100482483fe9a7b04a41de847290ab37248b98ff48fd716dc1ae8ff30fd61a1a156c4ef06a621541564d3b877611ba69cc4a1219934de26f817323a534d62778f729a67043c8f04d3189c245ba697c59f1de5342e2778d788a97149c2a54d0586b20cc40cd8f8e9a07415429b4ced89da4512672c7e907661492152c3510549337629183e702cd32ce8af883a858b024c2728f3f0589325e883856e98a7127c7aa4c2d8a4e17da0b2ce3b02c930267c2831e980b16cc5ffc59f1fcd2fe6129853897ef1754184871a97eb1c3c2a545398b4a1c842ee87050d1a14e25f9c56304aa1c043428539a5ca14e25f5c5730bd12ebe6db90d696733e741304b138a5e157a587c4e10bd517b621585ec960f077c1064adf86063412567c5510b5e3f2a518c0dd01451196271846484670b1c11948eb886611f41e3883fa5be1252147c28f0a6a01cc41f83b891ab4a247e981368c4703d431148a383aa013c0e9471781061c5a443c05b1ae91ef638f85790a6d1e061a892708ec7013c8064751820207c40c9472b956e2b12361c5650ac228c2360cf510abd1ae65d78bc88cf713fc12e440984a6102418d4659a3f214e216cc2a9069a0b6232bc7010d0a1e0429c462f8b4a3d3a30eca97131e280c6e48a988c2f0bdc2b745f7876a35f22f9c5791e89144e2d885b315bd130e1aa81d28813202c29d43dd84a627921c1c4ed0a450c86114909685eb022c87642ef83fa140a156c35321b90a9617b838e84eb159482f42738aca024c272914284db0af481c831484d31244866425b9eb246ba077c34f01dd08ee19084810e2506d61978715054218e40bd41b38b1e164c154805f213a0d1a0bfc35f239104d6249810788860ed4270845e81df436c056ce8f0a0d01c6101850680bf0aa42af402b869e1d8a014c5d30b46484a006c3530725002e0fd91c48013035c8474007826a34fc00482e71a820b7c69e8383000e0dc2004c02b0012002c68590c880170024083800b005603bc01480ad1a61002e004800b1a8a00ac07680711a91002e0148d310056041c21584331a92432402f8d4c801304d4004802b018a06cc69e800b06ea496400481b48017002c0148d3102fe00340f68e4b1a9906d601580c504d10036004800d005506ce004800b1a7e0e0c0bf80291a6200ac0748d3503be0036062810705de33b2004c00b005234c401580c50176041c676805b050a18bc69e8d4f1a7e03b407483831a9234d40ef817f0d623f243018fc71f5200346a18009000a17dc137872307a635120bfc08100fe2ffa006c02b018a041c0378cec801700a4698802b018a041c676805b1a8207ac0068d3d02fe34e418e8d03001634da0bfc00d1a7a35040838ced1f2e34dc01d802b005234c40768d4903d6031402d82431a763484303825a801b041c676800d05160a140da8d37047634e2006c02b018a041c67680291a6235040f5800d11aa34e2006c10719da30b40148d311a8207ac0838ced00b600ac0628fbb1a8200a469880810006003469d817f1a6e08f40da81b30c063ecc1368f971a7109b618e8272836b041c676828504f234e20d9c02b018a041c0368cec82ff00a46988d41020e33b414590371a720c743cd40b78a262faa005c00b0d6217dc3019086801700ac0148d31018a041c6768081001634ec0988d8b1ebe350c3048fa8805702dc6a2810719da05fc0158d39050a001c03486151a760b7c8dd81b30c161a041788c53055e34dc7ca83cc8367041c676817f005634e414291bb00e900a60148007027502de05b80b5036502de0158d39016e35240da810719da05fc14282df237609d20dac543167106ce05b8d4902fe00ac69c82df020e33b414291bb1672150c2f98d470aba09b469d40b782fe00ac69c82df020e33b414291bb000e10ac05b8d3b0112030c0328d3103661d4417741b383d606cc6a040b7805634e40838ced02fe0b7c2158237055a350417a81b31a6241a4043808b1a66351c1ce80b70cd21b041528175081106ce014800717e607940f681df1a66353469a8087018606cc2f281b50986064a17ac02b1a720204215810719da05fc16f828523760bbe02d9008855b00ac69c80810856041c676817f05be0a148dd805b201207ac583417f82fe34f2015c007005505fe6f8813502fe0e1c003854323ae35120bfc10719da05fc03387bd1a7109b67ae865684d3041c587417f870e05fa119c04b1ff9041e03c81071a9e0e1c031817f800e030a097c23b2549041e08383e11a89041e0838d3d192e2b3c69883f31a922fe469a826d17ee03c621581df090603c40078e9a820f39540038dd081e3077c2418010816f0a148dd9046815b017c6a684331a8a0f5c097816680bf34d4676805f015a40a202fc05f01160e1c6a38d4f085e0f646a240ad815a02d40338d391a5e0a146a080751c9618241ba864f041d017e0038f3d0a0d00a601891f71a8a041c6998029086610bc05b8d4c805300a402f8d34805300a430e8bf919da03c435f860d00e903c68fb8d4505ea353411981071a6600c494680b786fe351a014d2551a720bd46a680250052017c69a8bf9220e33b41428d3c80bf05fc30e823300be)) (q (ReplayFast.packedGroup 6 0x88e00c82229c4700647e04e1f80323dea498c0191261387600c91089137006444d4b5380322d4a70dc01924a1386600c90a4830b00640c2421b8032086a70ac01920e9075e00c81d69c2700648e140238032008a3bbc0190eed378e00c91068c2b006430a4dd58032442a439c01910e5370600c8fbe9b4700648574d7d8032429a6bdc01920dd358600c907285f7006417d40c38032030a01ac019006934c600c8f309a4f1b646e04d03876a340a67fcd311db533ee1298527060245647fc4c37895a482a5f0c34d1e41231e154918f00bd14be00c852e915717dc82a8106914b089c1c9488b8ba63d2a43ac5610e4521ae1a98fbc8cb709fc5f040198032196a420cde319f60a046ea40679b0a028200cc0190456019a41ec55311c120d627490be904b35ec24f85911b45207621583c6902b12c4206480f83a639240e747ff8ac221ea033cd7300cd1fce1aa82d28f470d5c85e47238ba649da312cf0f1c45173e1808fca8937149c20443a1815201ba060cfa71a9501a622185d1223d019e2558439242900667c2801880cb138c86540638ac24b4200cc65b00321ffc0318065095605b46b08207021e1e8c412912b1155006600c84ab102a03043f94019803216c40318065095605b410f82071ac2043c03483a10936173c0338efc8b9f01a40328e151c3611f470e449b8b6201a40318e4507f20ffc1d9854f1a2217142c083010e4e20d43808d7c80cf1e8c103849b00ce01a4031886b090612044208d271d7a3bfc7228efb01a620d44548624893701a40328f5d1dde384a1d0c7a300d2018c1ab837b0d561ca440e85c4803300642e7806900ce0194031888b094a35840b6810f024e081c85b880f114a20f418085bf0eb61a0c43a835710d630dc70a8cff1c06386c23e84790936231c2fc86df1c8a15141d086b50e46386243ac10f0f46173c813883c90e3078c1064019a1aa1154032806302da006410f865a903b153c90440c18f4603041af8371103921ae40e806900ce4a9c18e84831d852076032881d1c26120c778481d80d2019c03292a71c3d1e8e4388875103a16bc86d87a310d609bc7d98527239542ee27690baa1bb13b428d50dba46621d643a8f850b9f156c2e7865a9f0b3e1432d50d58956196a865c4930f3138867878e209f0b0c9c21c80630ab612a47c24d7389da35ca110c221244d403e15583469e5f015c8e84f21a1be438a6b0c0631ac1059646481649b17362c18b857d0b06403a6e7c5531e5d35fe2788476945328a42498a1e952b462c8d147bb952a1eea6adcd5b033e06746e74d5b800e066c6bf4c8b810e3c8254acc8b0342066c6ad4a8b95162a5274dc5df0a3500462f08394801f3a6c00780109ad701f40418d6a898f131c1d850c98ac2438278ac34d06813b8624e84ed08ed3b7e77084831dbd3ba624184811dd13c3e787848b09023c32787cf0f09063c5284ec45d11d52cfe2238b3e8773117402283b89ddf120c77750958926275a847c52303ee146a843c3cd07f141de02882649d1317442ea8b3a85c715847444237846e0b8c1505065a1fe04ca82fc34d05520b5a7e1c07f1f8524de2408d4a900703441488803214124864908923126d2a2e55284f71515411e8b68bc2a06f40dc4818551120140de2a9855712d940a62e8917ea0234b0c4da500da2be2664804c25104a6282a026c04d077d4016270913695272a4c2498a869fff10cc7f64ff181020b747e44fef9b160c5a7f6d06d007a4b5a32cc56305da094432c4fe988fa120470f48498ac2159451e478984a6215c2a991a4875b0d541d689688f0b178c25590ee875b0d544a9896d0b760eb44a484e1088624741a68935060617547f343ad9fd21e142f185e1093a21247ef843908ee16442cc8151075a0fe23c2c355123a240c1d98fe90f0a1e241a689350bc612747ef84390a3625a464b856104a6153c56f4fe986aa258a7f3c5610ea53026604837a9b8b1a3c6e24fd19ea644bc6e24fcb8b6634427ddc561159533d62cf8cf49f6716bc2aa85c49f3b0c9c0b44cf199e239327c7c02502cd25061bd8fe91fc5009601880210259006600c802500c62502289c5131a213e260b991e51f1512e62718173088a12e41984f8580d20ffa7a7ca69126e046458e4921924624824a0c12d02d5248e7a7894106ce248a7b9c20724d93d761bd86a90d561a1439490d4948f0d7c1ae8a469eb34894534489391263fc493345779f9a15dc92b4f5386b20cc27a7c35d06b224ba7a2c2e705ca3aba6d4c19b248d20168a483188fa31f4440244138826105c20f8da88253048409480349a9b07746a64d318ac234c279fc0eb22113cf60ee92949e0f00f446a4cc984063322078c0d701e13bce06b87ac9dbb155c9644eb781a24b0273ec22b25591b9e2e886e69cbb138c865443b850a4442190c43b06413966215906c9cab0b2c7c44dd1811637420e8c2f703a1373601b8dcc9bfb12ac7834df188fa4a42016c19b2515006e016801a8ea306bc3a84db781c242aa259c5d5096516162d18584830b0d3c0c24d8b8b46448a2e6c5610b9935562718d5490e712844394d8789de49aa6bcc56123a91b9e2d286e69aeb158c6fe402389e243e200dc01b0045354e1a8924a9a9f03748554d2d81ba34b2177c4cb05dd353606490649a97079495e4d4985664afa680c0cb1a01) (ReplayFast.packedGroup 6 0x23662cf88d88efb04643be8e8b0b8546fe1159162a37708ac84b511b888a423e08c91e720552d2688c8a5c8af7446c8d7422d8a46423c11680c288bf15ec22f8b488d830aa436051b390f2014c16c51a589ca10928d1c1fd0185086610c82290185451689b875b122d42de7f187250b5a174485b8bff23461f242b28a0ea16f429c8a290d7066242da8d1c56514251cbe2d685d117fe17de2b091a28aff3f8c39386d50bb628842fb872f0afe159423183b51455340e4fb89d51a0627728d1c56512fd17de2e2872f0e4e159438085f71455343658b8a21242215942b08a2a99bb0864686820119b9463e518884d0a45462e0ae92a88c27240c04989828327184c0c9517f8872421a8bacaf519fe2b52898c5b3061244c28b7c4e509ba256a854c251135d018e1da8062a07b024c5164f5b9ff227aa6dac5a1207936be3b38bce9acf289404989489a87359c6da800697e321e402782d8962f15846a1436fa1520dbc26846398ae626ba11bc1dd01f205ec31c82369617138458b465396162fc43294d438aca28fa67cc5d10ba62ef2160c4e501260b0233dc67b01852dbe1a08371068207ec1a34b618956178c5b74b2fa47a36ba591c18909d6114420584d496172cbc5b0835915f51cae3958b22956f16e42f48d430e951cae3958367156e2c2a203c5d1080d2d262e885d316f928862b08a2090c7218c1694a218aca2882593cb4916132c241ae835f156926be2d08f5a919f174c2ea8b269107220c4674853812626ba419c83310a50476079811d249933de67b827f19f120ce3dd82810f89185e30b88329ec713b47b15001896a2e4a179c2df05e5185e89e8616856b39ec6ca82b51d5d0bce068828505e64004036516d807200dc003516b819e083a8accba1176a13dc5e75149a2922d0a8a5c4ed0872433c8478508a293124c5a7491789ca245a8a2c4e5126523f647e84df13bd36a69338da91f15450e2b08d2ea26f139426e8926a12b138484a49299252137c57547bd8b8a1c9c39487010f7944d62bf8462a25f124c67f512d944e124c51748b19716124c5d1485b90b622c2895c0d300dd245e26e8916a24744b453f4b3da40a2cf2890c34f02154406129914c9ad70a14880497592ea39e412889fc83170c440c5422186a208826a4c0c71a9117ce2b885f28bdb033c2f64c3789de30da463c34d118d112603f8d6a847716dc11d40fb81f611223dec5a10f79447e2e891208f67016c3d9428f80760a3a38bc0610e2d221e068888684eb139413a489b810a226a37ac1e90de917ce2eb85f283670d340d94d5d81aa3572004c1e30011097e2ea825e9a03015c1df4b3f80fa340259ecb3f1679445e272896a830702f40c1511389c22732888c189239d34de22384f71a6d429e27290a696d72dac56a510b82e206a2884c4e509ba23ea489c4e509c2244a883c16f01fe05b2880c2df253d38de10b90029a77129423884a51a7604a26bbc5b30b5e2bf25b5c49315c125368b58b84858f370416386128eaf1d5c4a647c59aee2dac3e28e36a1ff452c5bf4fa59f4a15442ab89c28eab47ac3aa50f989c229fa877c4e115b943b62708ad4a1cf3a1c87350df89ca24a286dc4e509c2252a86bc4e109ca251a86ac57f0a79432e25287e8a04f138481350bf89ca24ea85bc4e5125523be27288eea15f08ac6b94fef860204641da8fee9fef13745d64fd79fae0b4a0ecc0dd05ad05961a98127043a07640b281d28317062c7fb50a789ba255a852c6830d1e3daa84ac4dd15a5349e93a81191a4e1a2a83bc685235d41d61c78391042e0bea839c05100aa0762837c5d10589409e27288f69ff342544e64945a22e25124b0c4e512c13f5e82282d69c8b0d5c79c46178c2e39141524fcba1ae1cc435787270d360d745d792611fe535fe27685a9024e087c250810b1afe148c1a790d31fae07627e0c35d21c1075e1dd81d6820742e46c484e90206426494c816c9f7f0ba481f4fbd8d5e3bfa7d3c9e10aaa2eca7d2cb630aaa27027b6c2431f2e0b4a7aecf5d1ed93e2611592028eab1d544f34f8586a645d27bdc555173d3dce8238baa9edb27cc2aa8bcc9ebb15442ab89f68eab15545df418384260d4c27581830ea911d623883e308e90e0e250822b07051d563aa92b89e97464c4c74f3f817a141a79dc05303b135061a88d409e630e1c2a78dc10add3c8621e80c28b37133c2ef859a9e1f141c0fe84d49e0b0b4c83b82d69e03009c7d64d639ac611c277fc37905d215ba162c56505893bf626f8f889df7138c7d24321a03e0c8277cc123006920162e88f3a88c3110c08c880508c13bde18091b29deb043c71f4ef19f8a3dcc2f54eef8ac2177276dc4a109da14726e7c0d504b246fa198c3671e6e3f3438984f5066205c46c44d0b844a003238ac7371f9a1c52156c2250a1e0ab46854da1a2321c9a6cfc5a909da3db26cec301159d34e61a78d388f2f1e5c25e4d9b9b423c1420c8ef89b0f361c6ce8411081e366a6cecef5083236726c3cd9f1e02105477b4d39824e13c410f84a103b2148c7eb8d7e901f07ec8e3410b89e2361c69c81270942087c6bf85230a3a014c085880e9917037c051466384a2372417687090cc6373a00cc019191504a600c81288f0b00643c24e4580323cfa6a3c0191a8d0ab600c82ac992f006464b4b1380322c4a17ac01905e9))) (q (q (ReplayFast.packedGroup 6 0x30142e985d517aa23bc41a8ee113bd23be4d889cd139625dc27390d291b323bc2b0857107660ed44c3898b180a174c865898e8f7b17442b9c35f11b115c62cf87bd0ae615c471c4a9389ca15847f74a65893a3b843f4810f2289195e2cf8a691d06247c32b85c494ab174438f4a4389ea101a514cd9321560fe2511c5651211284e08c899599ea15c42be8d1088c30c0c230454b8aa6152a35ec2850d7924ce2e88ef091371694821486b8ba64242427c5a11f3d03ee02e80fa8f2f137c3cb47ff89ce148a13bc0d704ed118627184608f3b169467d46bd885636e233dc0df1135195e2728da08b93159412f457b92562b5c6938ae2862724cc58c8b1f09261df2032c3130eaa0c4c032832f8a9e17ca189c313065e17242bd86398ffe27b2189c06506260bdc32b43138af60cbc35e80650c3a172486d85610c7219ec129831313aa349c4ee467b86062b7c56783b5171d18e64db8f4f163a094c1da8d068b930cbc5e1832f00ca0d4417b8d53256a360c5c584e10456195c8018d93052e17241b9849103fe059a287c50f0cf50cbe197863900c91d7e5f68ca7051631f20c9c2a910f246cc5f8801d004220d439785970326438a397c40d00bd0cbe032872f0af60cbc427879d0f0234bc3af9182909f1584197c6bd0e5e3f8c393869b00ca074414c832e8e5f1cbc032479d90f6409c697472f8456400c1ab874509ea458a2e4c09f20f23e64801457f876a2a1a2bdc57f0af62aac4cc85570ed22a1c27083b50ac22a4c2e4457f8af62a942bd8aab1332155c2bf80648d7b019417b8d828aff08ac555835105ee354c95a90031b06364c5438e8306e633fc05e81ff092241e40b3457b8af615fc352c5510aae265232bd21909de0d444358d0b1b060b4c35e8373218e43422bfc0650af615fc31cc2f705f60d5c34b457f8afe24648a1457f8afe18762d48f628aff244c17b8d831fc61c9c2cf856116920ed43ce8a550f9229922bdc57f0af517ce17b903e8aff264c2aa8aa6865f2bd41978b288af7019452987c905ee360c53144138be618e45ff422d893a13b421c822c872b202c42741258942049210ec4ef1f110596440891280cb01940b28f5d0ed242bc10e8395230617444f38551132a467c4d4439592fe15444c0421d8ba2167c2ab8555230228ec2b2871f1ede0e520b2c0650afe059410e898513e64b644cc421d88260d4c278821c8827460c3974165a322059458b841320123f6455792d91485104e5558b010af628fa0b2c0650afe104c30e865702ca158435246579fc61c9c30e856121ed187620980650afe187493f8165216d187626c861c882701942bf84130ac2195c3528353043b049c745821d03a638ec46484a502cd104e50980650b5242dc1a984f1024e3a2c10e81d31c7623240b38491211a104a509c0650afe195c93f475f9a5e21ec8cb46a59a5e21ec48c46579fc61c9c2e8859f09b2459c30ecf3b1a5d15fe857806488bf443c55543a987ce055c23b42ad8fd2452a092c127055a049473e4183941e17fc509406580ca1d540c143958aae155451d8aa7235e2bf20c1c0652322060c8af8f4323862a5429f883b15422f1c7f18727235a195c22e8a22830701948c885c30e4e1a140c189a522261cbc4c289f3229e266217dc21d0019060e03283a908be1a941ca82fb03050e568c885c30e4e1c042bf8e850ba615e430e8fe5176d060e0c18353043a0e54006827b09d617943af927d06e51d7e6498ca704fe31f2352c0650afe117c697465fa3da394217dc4eb0d4a0bea2bfd1f1110243e222fc065232215842e187270d0a2a5488d917485f7060c17d44139c8a00321d4c755227246448af8f4323860ea44c88d2f19662f1a1d4cd2f178e402441d432184a6367214bc96b0efa2aaa092ce3b02ae427a032c899238a0ea411581252322167c190849122c610e427a80650a9e3d741d383f71ed235bc209840680cb0ea4115916309224644032845f1a5e22c48968a931a0609445f9865f0a123e242f1822b22c608041018a29072601ac174829688bf288458b845d0afd0c8611591c5024a458c27a83211ad23d72190c32101460ea48c885c30e5a198422f8f890bc608ac8b184ab0a1202fc0fe8201040641d41c982e90ebe28a67c7917e8ebf01ac0ab82971aca23b222fc5f708be340c4f9445f8bee3baa1d4d0d7204e220448b43a7991621342b7412587663dec092875523222ddc686845f1ff23d0c8e1875f145104967bd83b31f0a13ac1a9821d024a0efc01983a9074e0e948ed92409ef747141d98d6f845646442cf8f891132458c26c84f500ca3d742038a210bee15849088f7a80cb35bc873856121ea1c9c7f18d03225a2a4c3af87070e121b6434691af125e2b740328ae8a1cf439c4588a210aca48445154d6fa322170c6b7872721ea439a8e2c4e71f11470e8f891c2a1cf435c87351c395ea17143938685153e28d48d78d2f13e5457e2e28727152a15843428af52237453454f50f58e02238429f8d2f22be2aba873cd2f16022edc4b58b8b22362aaa22fcb772322170c39387010d0a1b546b7845f11c243d456c8a83229e288a22fc45f21cd35be2e187270daa28846b786c29f0b46443aa8f4322723e1454a853f1a5e2f0a7c2c5611e77159451a4d399a72042a092c1251e75065e278801d0256065a745c4f11f09) (ReplayFast.packedGroup 6 0x8f48d483f907ee28a40ae856905b62fcc7498e991d223a5c23e8cf4847b08a411e8df7018508f67b48229045628c417e903f0ab60c9c6c341d98a36139c11e8f510a4208ac11e81d900b209047bb423d83b2146c277809d0ad21484200815d045634647bb8f311b35076628d84ef0bc64374290857f04c236940ec823d04ca012c8434cfba2da422a67acdf10d761b8c24c4cf3902a05ea480c5a11201192e325863501f205ec659c4b10a0130164378a0897e72fcc9624bff950a2a6c6bc8aa897e72d24961919d14112d264f892c314792c4e1018614919715fc206431f8b720c7c83e87128fa7155497142a596920a9211fc367119507461a582a905ee074482f8f051b8e15fc028823f0fa62c4a5f8c47d091638c25eac6af0d1a1a8c6d44b67869a0aa48b24b49864e089c8014b35a2da01ba4a2c94512c52c764a58093144d2c667098348933b26747734b179da6120470349cb8866272a588c0cf00e90a267718b1105220a2475a4b119a460a1c68e4b0f938a26d41ae89f895bf400c1a881d894cb0184041842f1f9125d64ba8e7914e6093c50c4a359d1e1422511c5a3161d284e12a907e940f169469249fd81963fc24e5c0d105be4aca4d8c6270d6a122c2198d291abd26767748e1108fa383a4cdcedf1c1918967f48624932b266c4ce49778b42168c4e7495f9bea11ca4a0cebd08663b1248dc2ed058924666ad8e431ab635b46df49119b460b6a0ecc1d91fad23ee2fd8a3111f511865128a2d1216118450a490f8ba2174c5db490d8b4a264a483c96b155604645c549018b46169454048fb9faa05ba477c25313e914fe894853e916327e42a98bd091272e3408c896c90f304644e9486f944a046448548079e96464c1288a028fcf05cc54d47a789e204ac7978e3e8f0b168427080628e870ed45c846a789c2287a352c1fd0a0d065e04d81968c7313845a041d783ae386a2e7c4ef043e407204cc0990a9e173c2f9857a8b9f1d5404c457f80663ec217dcf8b1a66234204cc23b0af60bdc03282fb06ae026434b86391549143e15492168133371c1a9913b09de08946c290730b1609946a08033054e0264589850f081915ee13080648ae7158c854445f85522dba156c49d0559104e2e885d313c90a6e2d98ef702c90a5e8148af6847708ec14d82970aae1544272856102ca091c2cf89a91eba174487d429b8d4a0a5e11d84e50ac205941238412847708ec14b855712090a5e14b8165048e4b9a14bc91f047708ec2ab856102ca091c7ec89008477059412385611fc61c9c380853f07661a14403911d0afe299448c41658476117c14d857302ca460414b8af50602173c5e1457382ca08ec54f429b82ca2e5c11dc23b0ae6059414d86a71df6139414b8b010e860e1c2a7857b17151d0e0b288ef235623ea353c165174515ce14d816515550a6e11d84e502ca117c14b8d2f070e153c74385d10ae61e1414d423b82ca117c48d892b129e1a9c88b8165214e435c180835f04ce043c679875b04761a0a353c16512560c044a7829712d6173e2cf85d11d0e0d7c11d873688bf01940b28297217e29cc5b38acb169e167c2e88e870e6e431424891491e6e043c85c91b916ad105e27a90ce85372b8c24992b515ad0a5e3a1856502ca0a5c22f829b032628d214dc16512be2f0c6bb87ab082e171c2488af5153e0c045948b9704761a0c353875b0536043c0cd90b91ee6224a11dcf370d1e08ea20bc7ab0e4a105c79b86871ee60cc4594445f852e05943a1856508be064c3f38a07141e28ac95a890d0b9e043c13386c3162e13dc3d3445f88be0e1c3e4c54f0af51d1639387310d0a1a6c3578da88af71e1495a445f82ca117c5808165166a0d6444f82071ae50ef61de847688bf13b43d589410e8a081c93444178e621abc393869b0d0a294c6d48abc852f059414b90ff153e0c4e4af904116fd0a5e0b285db0aca1d0c4378417052e1b542a78d770af60c4c45885c70e4e1a1434d8b351a0a117a189c57b0f5610e494e8efe852f05942ed8313052d1e661378aa6852f2e2c4588296862721bc18986d5869a19ea189c1650bb615ec3e4831314c515ee529857b1579105e03281651aee176c2e0894f128e21e424985c50e4e1b543cc8417087212ac1938f0290df05945118a21140e3bec515474380ca05942b2893b1f762864483819316b621bc95a8743121b153c3c2474394e62c442e7810f04ce2d5c0b987d10e85241e032816512762d0c8a485db227e29ca47dcc05132a174c08790b9176d23be6978b8b14262aaa43cc16511fe15544b3467b9b0619ec01387f88cf719ec43c859700421cba46cc3b508c519ee16c90bd0cf6360a440d0bd1f1a360a3dec093053915fe2b089131a5e15fc2b8465789623da20b2c65709ca15843de888110f6155c0b28917121a247c7f1835f0e4a1cc419886af121e47240c989068caf15843de85570ae20ed42098d2f10f615842ab86572012064c54348818f7a019446c888109ca244246cc5610f7a21ec46c85b30f7a15842ab8065082615c45ff8251076a17544fe8a6b0326296a46cc5610f7a019443d8a488f7b01942b088d91f4a154447787bd135123be27289008f7b1ef47ae48d991b223bc813918309ca137447888fb0b66498c67e48ef91b2158496c80650b820c9c6978571132a0ecc1da810f135a)) (q (ReplayFast.packedGroup 6 0x4fc70144c981b603a46ca42a181c23b041508d95099213f620c8eba89930fac00a82a1099240bc73544c99b2a346c0708ec1087e193420c8ebb08a735342088e57087733bc75f42a18542036c06f8d1b1d66106c75d843b1d6e0fa4763443b81c23b0415080c59d7a10ac06290888837036c68d8ebd018a00f4037860d0da60384760842b09910a860708ec107a23aec092c40f0c563afa074c0e101cb1064760406d8822365200ac0e11d823b140368ebd024a36540728e6b0bfa03a475980e31a360384760842d0832157475d8eaf1ea20054082c43f0cd1005615982dd074a018415088d70462005473d8e1f08a6106c4fe81e903da395c0828e0288373f1c30383c70876122c73b8277827a380a072c07d00c20384760827701c23b0420d8d1b01ca3acc16e8eaf0aba17f220dc1e301c23b042168c85191210fc37b84110836107420c8ebf1d763d442ae84b11e8a13f48fa84fa887f181c841412580da3af4762843f1d7e03847608ec5081e3aec75f808301ba39ac06f8eb300c203847608569024a3aba2b4c05301be036c0708ec10ad218941658ffc8c4b346c3ec8c911cf515a630686d30ad110fe0708ec1085a031421f84368ad30384760842d0993031421b443f81ba39ac06d8d1b01c23b040628569001101b6762806d087e3afc2648d950ad3037c2b444c99d8a01b421f8ebf0992346c07285699d660b7410544c981c23b0421680c52112420a21fc0e11d8210b421f86cf0c0e15a475980df01ca13246ca456981c23b042b48d95081e3aec1e9843b0c3f0f5468d443b887637322b4c0db1a3615a475b8ec68ad3038476083d3012110fe0708ec10822365406f8c731d6501b60708ec11d8a10b40368d9501b6037c06e8eb3087e346c73580e11d820314004c05b0d9e1b343038009000601ba21fc0e118e63b02036c0e11d823b1421680c500fa01b4701805d03da187c37c841908223aec75f8f69096213ec24083d11d8501b60708ec11d8a10b406280bb087e39ac0718f671a363acc01b856900da18343698c728ad3346c75980e11d8210ec20c83d31d7510fe03e80e11d823b1421f8569001117f62088ebe8ad3016c03c8d1a887f038476080c50c06106475d83d52102346a0c8c4191b2905362078ebe81db053470140e181da03840738eb31b2a346c0c885fd1b9906460c8843e8417157475741918416181430786030cca039c68d80eb1cd603846ca80ed1d6602f42ae8eaf05ba35241598199033a0a8c72b8329220e064221fc0e11b2a3afc21f8ebd079e15a221fc20b1d86180c35a80bd251a11f421f8ec48bfb159c21d4569882a3aea105c0eb1cd6144406280e11b2a15a46f283d7041515a6304864f03420832288c1e303c23b146648eb884173af4304864f01ce346c02d80eb1cd603846ca80ed1d6603142b4842f12823afc2888cc905de3ae472b8377041515a6301807d1aba3ae46648ec51362050c7014521882a3afa264d0831a350d663668e5e857f309c2f2427da2e6372211bc237222609f412790f884fb43e4876823704fa18e488982ed16ee44e42ed91af244620a43448b0b06ae19cc1a78189057e0d1213ec27d09b244e41a9905124b508de11b86a709b244e487e925b04fb02648f8423796ee12c431c84c924b61a9c29091390332136487685b30b8a1c9c392869b0d1e14fc5858359226209f47a988c1046e227a29fc18917c1148692d91f10aae444a264c6a72272136487e4217888a046444d4107842e27d45e8810716d213244b68a4105da2ab412785a520dd143e2d285d50bba1a8c12f82470c5e418417482990fe5085e5e2810716d2085c5e8835f16050bf62d18d8a842f0bf410b8b8c85fb2f2c4fa85a91ae613b410390d3166e2ab40838b6904a617f210bcbcb13ea22644b68aad04a60464462874917a22b9c2f44107820e0bf459b8217155a2c0c5e885b906ae0bdc1a882a905a6091c8d842278a1e385210bc1072006085c11388e50185132644c8bc485fb0bf45dc8bcb0ac2132455642fd820e0bf43c08b8c85fb2ab45e5856109c20bf2264c5a116061c8c7b7910113e9041e5e28bcb241a29042b18b03155a0c0408390af12da13945c6889309920c6618c91290d1614f41e4c6d92269049616e8276820f2ab45208b03179645ec5e58a410aca2f1458186c7174a04945c684c909c2110c0838d35086a109c8a7808d0d16427c36c810f11b1041e5d28125171a2f2c5818a410922041c36d868d079104960928bc4893315942d2871e879346bc4fa42fd91de097a120c5a5223108f6496811915b508a608c853e8433189471041d98432090428d84e7047a3d4429084ef1a9e07640b285e321ba08a481f82db056e156c1e983ed180e2fcc68a8ea51d423aa48b6842f211508a629082290456126417e42198a42146c277823d1a9e08a411581d909ce178c86e83c904320bf21e4c165207e0b6c15b854f0ab6301c5f98bff1b1a3784746861307920bb443742418a36139c11e8f510a4213bc6a78229045607640b285e321ba090424c816505fa40fc15b855b07a60fb46038bf31e3a344c67d8e9e8933148428d81d90bc608666fb821884830f0423e84990dbe1ad44d8928d04820b6c2b483ff02ba385a120c22904560bf481f855b17e6380474a423d8a4208a468c851b09de07640b284e70bc6) (ReplayFast.packedGroup 6 0x3af41ed8d7d02d9050e7018ebf00763aec002814307b63af494686bb1ebe352c72b8191036e0ae20c8c03b1d7610546c98d948287380c75f803b1d7603a468d803d018201cc30186271a960e42039cd1b00e6420c6848d0f013a3652060c03b1d7600f420a8d95038206dc7358e57018204da01dc00501d2015c1f183e7079e3b0c68d8ebd0076380c2418c031d7e04149468d950d7636dc7af8133836e0a8201dc05701d2300c75f8005027a0f3c75e83e71a360f8c761803b1b6e3654082847d026500ee002813d1cd60f3c75e8ebf07ce346c1f18ec3033200ec099cb2f1d8900ee23e8381251100160028ec51d82000c099813d1c0600ec21482f51d7d00ee0a18ebb00763b0c0c8848320923af20c8c13302863aec02b80e907823af40c881e51cae06bc76b43c1800a3b140fb81431d76000c1e98ec7070e030a0c8c03b1d863b0400080130c0606448958d1a83230544099c1431d7600ec7618ec11cd606441ea813f1d7a380c241842b03be004c3668ef280271ad431383c7002604ca0c8c03b032205b21acd0830c12193c229419181fe00143888ec4800b3b040c88199000a380c09f8d1b07820d6473543c1800a09da1acc65f251100160c881991d8210b401d8ec303da12041ac8d1b0782189c1fd81331cd6001446a43598322066476081431d760f5475e863901b90646760842d00763b0c0c88e6b027a380c1fd83c106b10fee24081ed0c4e1bcc49b84fb1cae12c43a843c181a610b480b41919d8200ec0a18ebb0322380c103816d07aa3af44d88c9883233b0409f80099a3639440f180d70d9e1b4400486070c9e420c03a907b22d636541758e7b013a3aca0a1c03b1d863b040a18ec507f639ac0c88e03027e346c1e08f068323035c0c88e5701f20f047364191820606dc0c843fb9d82050c762842d00763b0c09e8e0309020fec0f68e570ea212c427d81510dee346c30392cc87f7050c762803b1d863b0409e8e03126e3d7c30492cd06b3054468d4143828639ac0a8803b0835050e0a183591c05050e760810303be3b040cc92a3083236540db864b1cad00ee760815502b2050c7358d1b1c0600ec75e83d11d764b34304864f01ae2c1c1e0c199020500ee0aa8e6b0286380c0ef81591a36016c76080d701d208dc642842b0bda122c2448ec507f60fa476383870c76395c03f84c90c6e3f241e08eb3007636540ce841d2576104444543c180060b846bd8eb88077056468d81551cd6050c7018ec101ae17b42458ec507f60fa431d8e5700fe03e476383b3091212341e084af092203a46428c8908d62c4430186b50c4e3ed48388e7b0076150475f83a50f61150611b839d255e1ecc2a0830b0b0a17e468f89d28993346c30384c88c773b1c0fe836e87f7050c70181551cd63b040ac8d1b08560f0406b8003190a322475d83fb007a4b341cc88230a9e180c30286270832365431d8e57036e41e231dc5ed0912123402d807f01f23ed42f7830b0a5a1c6231cc0d71362192458341038006040a316d0791b29132684180751b2a3424235d0711a1d11a60aa8e6a88770c04852875a883740b491e850687233b5c72b43818c5a4a32074c3811d8603a4760841b1d761fa421d8ebd07f218941c8443b881e3da475f43918702106c75d83911d8603a4760845508763af41f08d1b07624b3221dc41b1d760e0476180e91d82115441f8e5888370e441c08ec301d23b0422a800308d20eec1f683d31a363af41fb8d9511ce41e21fbd0830c12193c1fb847d09063b14701813d1cd6353472b841106fe3afa1fbd0830763182437184948723049c1c08ec301d23b0422a800307223af41fb83ff085642ac09f8d951c06033495886e11b590e46093838101d20e4420087e91b263da46c34391824e03a476080032156365431585fc870311ac75d80e91d82000c0938103a0f20642074c1031d7603a475f8003024e41e415cc4151b2903a6433810308aa12443f4840d07623da4019803100420e5c2378ebd00460ae424180e91c050ae62b381cd1b2a178c75e849101163b1c1fe836f02a239ac4758ec50f264a3c1008e571d720e44701819d1246238a081c46b08d20f9c1f28ec705723d441b7838104ba36240c68102870307dc91e436f870e000c0614359840241aa15cc3cf1d7a11ac761846d08d2115475f82b91d8a0cb6787850085730e7447542a3a5be125a150cd4b1cad04962418105a032420a074c8eb1eca3b12071c56b1d65038615780df8572098473d40dd82a239aa062cd1b01a601fc643838107163ae47598e6905c23abc8098e550fb100de7a88ebe805b232470140159e7a395a001c0e11d82038c75e842b006e3654150802d1a36037473580df1d6600540628137000603a475c901f0ffe01c2074c05b1aba0d62062c0e11d820314071c0e320923aea071c0371b2a03847608125083500de00a80e11d82104475f84191d760e941bf8e571ea2131c26080bb006e39ac6f18eb3005a346c2ae8eaf05ba0acc07181050545038e6438329065a3ae41c0836e806f00b468d8037002a038476081370c12193c6a68e5701d23aec208843a805b038476080db1b2a13f401683d51d7900b606d8d9501c639ac00a80e11d82132475d84111d7e0e947a8837f0962395c0ce81dd0c7200b40bd8de501f215a231cc63b0da63bca312c4830ad3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c05a81551d8a346c0608ebd018e3b040268199250e00c2060c403016a05547628d1b0756030205ac0b507b602d41ea80e51d7502d605a8ebb07ce056205acec3028a380c75e8399000a379422e8061007e01f400180f3090605f476281f7033a41b41e580b5249a047482b86150c5218c41828eaf0d661b9411a83b9159e125a0cec45d107d05f69498f611be1056675e80051bca3b0402680cd0332067c72b81450063380c0ac8ec509961e4c018840c82b310ac4d890168193100c0aa80051bca3b0c06481e30342013410683e70c9a3aec7e38df101d1055668d80c70259053676180051bca3da485c83cf07b20f6c75d8ec71a3611740688eb320e239ec1418535139d04b60968ebe802b00146f281f303f20054735412d9d8600146f28d1b007201bc3018627252604b470141438aba3d12096c00502de022c00190228207406403740df809a004c026861101c60abc02c82b31ffa3aba026cec109fa3b042fe804d1d8200146f2803f01be3b14216908b0c3d037e0268ec1020639ac06f861e820701341d1861f0183022c8418f6906fe12c40248e56809b030476080cd000a379401f808d1d7a104475f808b074a040c735812d09820dfc2638f511cae11c4258804d1a36012459a404d874a0132096cec11d7a10ac762908b086e346c36689b1028a380a081c4111d7e033477986d10c9e08346a681e31cae0dfc76240c19d8213f41f58ec1019a346c20c8ebb2106183436983d10f5a3af2024c0051bca067c07a86030c0a18cc307817b000a37940cf800303ce3ae43bb8dd5018100b601683f11a3500b60818ebd000a379409686030c12193c02481990342365494184cb1d8a26c40164049800615ac2888eb31c460384024412d819e00144e38de4820700146f283f11a3600e4067901507e2346c06780051bca395c0ee904a81ff000c71140ed840e0014248816881d30f6c75e40e181aa406a036cdf10d6e413a033c47d091603b47614037800a379410081f703fa380c7358e5703362c1a007c14d1d81001600780371d76019c21c800480cf040c7604057881e3b02027c03d026d01260fd8eb8806f00dc761800f000a412475e80491d8236dc6ca804f1d7e015c68d810508fa3b1428a8b2e80af01241f38ec0809f00dc0248ec107ce346c0078db71b2a412475e80571d86420c30186090c4e193c371804f08aa04b407f81011c06395c2418d4a809f00dc761800f25621254701847d01fe04f4762879300cd01268248049009e3402033ce571a9a39aa027c00f0006013a024c00f00060124027c3a51d7e42ac036404988aa3af40278d1b006e3b0c02483f71b29013e22a8ebd006e3b0c2158435000a189424a86df0dc21ad43678c73251a3acc75f8dd11ea2054490f40498006003c83c403789560012007cc87000a003c6ca8003009e019a009c3e71a35003e0cc800f1d76004c68d80371cd6012476080df818e420c1ac86091d8a193c43840498092395c01b8e6b0026346c04380c70332000c84186050c12183c327820d251207847628eb91a8e3584060ceaf1a923aca024c0371cd6004c68d80491a9900de009800f1d76066400281af1cae09dc0f280c10a2a14647628ec3126e18a431a92bb096212d401b40c19a36030476040dd83ca189c31986b11f6a43041b2832906d63ae2060c1e5210610443018ebf0c664aec035c4b11ea1004e06e80c11d8200140078ebb00d60564761819907aa3af4215856903be2c1c24180130c91030600783e71d7501ae064803a809310fc326400f801e001201dc21f1cd5003e20c84391d8100160078199000a01ac6ca803b07e615b468d8eb301c2184201dc00f007639ac0e281c30083321c2f2403b800a01ac6ca800f033200ec76181591a361844157856b01be3aca01dc03b1d76043c07480050182003c035814309220ff47aa80e9027e380c0ef8ebd0906012401d8ebb073201840358d95008201f40078c871eb604cc0aa905701f2395c0dc81bb0bc90556118824904ca39ea0a1cd95033208dc64483d707b63da47618f551a3612c48418f070c063b1431987c11cae107c0ee817d02f60c347be8133a2462a8a035c00f02aa0012007c00320f200140358d1b02b23b0c07483f31eaa3d6c00280e300d6346c09f8e0302a239ac6ca80c9000a0f6c0ac8ec30266077c75e84831d8a25044d8800f0c920bac107413380d6346c0a88e6b000a05641f98f551d8e36541b78755020e07f42a98e57033a25a2035c0050ace00ec75d814300d6371c099406b80d600142b58d08828701ac07481431b02343a0a1c03b1d7603a46c081339d8e365473d853502ca1562060c1331b2a03a40608143000a04cc6ca8155839a321c0e5414381fe3182099c03b0a423aea060cebf000a000c701813307de0f641f98ec31d7a346c24180c1020a18b2099ce031d7e00ec75d81331d86050c02782b8826700ec75d800502b20f5c68d8ebd085e0554082928d1fda365435d8d091a1e3d7c099809c82ab00141eb8ebd085e056468d8ec700ba020c01d8ebb09163b140aa819908d2064601e838700ba000c06781df112a3ea430186330d62332475c80c306b607f48608e5682ab00141eb8ebd085e00ec75d81591a3600f404180730c06332475c81551cd6357407141439d8e0e1c70180050922050c24084831d8a) (ReplayFast.packedGroup 6 0x3b040048ebf012200dc75e80150092365401881e3000a379400183d51a3603340204037802a01246ca80311d82078c0048ebf00060e7402b8ebb006e3b0c23e881d0d76193c06692a280af002475f801500ad00de00a80491b2a00c476080d703c6000c1f583e909921934066820c802b00c40f180091d7e00146f280371d76011400a806707e20f5c68d8ebd019e01bc3038a6480cf3b0c0048ebf010600dc75d80310862078c00a80b51a3600146f2845d07360f6c4758ebc802b00c405b80151a360f6c1f88ebd08fa3b0a00ac0b7015600146f280371d760114018806700de180c06f8ebd08fa26c47618e0307de022400a8ec71d660e1c49840df800a379400183d707b23b0c7639293070e380c061801580123afc0fc929b002902de05580b71a3600146f280371d7601140048ebf006210c403786030c121ad4371906d1d7a0f5c8588ec2816f002475f80371d760e6c01880051bca0f6c1f88ebd213a3b0a044c00305c20b7475c8eaf011241a2033cf5f0c1202ac01b8fa91d7500de01b803103c600146f28013008300e409b8fd31cb500de0028de5033206846db8d948063002475f8031085e10a475e8ec1006e0f3c75d40379d8a002475f8031000a379401b8d1b000610542028d951e7a021408e403780123afc018842f1d7a10a405b403180ce3ae40f08ec500123afc04180051bca000c0188d1b0072033c09b80df0c123d1432780370c2900c60338eb900623b141038005000603b402080e31e8a185410081688083002475f80611d7a03a40208ec081d3018407440ed81ae035407640e39d8a019c75c81e100123afc04180051bca000c358864901c6365404280ff033604768d18e5681ff07840048ebf01061ac432480e1254603b6759856b1d81038e0f080051bca068402480e101c5037e02d8f9b026d03360cc90aa816f0f6c76040b580b6033c7cd804e80cf00c4103800502de019c75d8ec500123afc6cb82b8812b03d472b4067816a004c06780051bca00e476282030006185409b86050c1e019c6ca81a1012a037c15a40678006019a05ac0031d8a01246ca8067810a35ea020c40f008100c60188ec4809b19746ae8678809300146f281a1009900c601880091d7e00b475e842f00c2020c0028de500060f8c1f583e91d82346c76380d7007201bc1c384c90c0618dc3138d7b1d7207846ae8d211d5e18540fe82011cae380c07a819b2076225434c81308063002475f802d1d7a10bc04180051bca000c75d800f07e20fbc68d8ec7070e030c0fe82011cae380c0cd8190801f3aec004800e805b002475f83d11d760f5c02b4009800a379401880b51cd600246ca81a1009a0f5c0048d95016a39ac0028de50342013401680308013002405a8e6b006200146f280491d7a3da43e084b107be395c79e8d1a809300240188c870092346c6c98e3b06aa019c28585e480cf012468d8e3b1b26066405b8ec10856018400480b51cd6035c0028de505de395c26180f509d6140c1018eb91cd2082a024c0b71d82012475d92cd0c12193c00480b51cd6035c0458003006e030a004c0b51cd602dc76080d71d8a078c033820d0332364c004406780923aec018864d0c0e4b3468d806707be3af2033c0491d76193430392cd1a363f1c76280671cb103066c98d851c7502de05a8e6b00620f5c01640b5806202d41eb8ebd00923aec04580051bca000c17a8e1920463b144a08e571c06122c07a806d1abd02d60248ebb0116000c76080b51a36016c06992cd0c06030c17a801903ea3b1472b8eb9085a050c7e140b582be00c2054c42b0143357c245806d8c621afc8364049806200146f280491b2a0f4475e806d1d82013406681a1033e39ac72b815f1a362cd430181491c0626c405b8ec480db0f8c0184049874a00c402984a5077d00c6024806d006201061ea8eba806300c40cc806d075602d472b80411d8a07a40028de501ea3b0c82786210c6633ca018c0311b2a012402380031f6d01b60188d950092011c0018fb700823b147618ebd08fa25040028de5016a395c07a819900da3aec03586f48093010476280311b2a3b0c2018c871a3604b406080d1019e3b047598e6b029a41c475e81c708fa00146f28db702ca3aec22e82a31be101060028de5016a395c07a80311b2a3b0c00180ed1d76010405180a11c7606640108d1b209e188c2068621015212c48314041800a379405a8e570062365400180410042011c2068d1b09623cf417a8e6a808300c46ca80031f6e012473581c906aa0102076c0311b2a000c6438f1f09823d3485540e581ea066c19c903a816b02d476280c9899607f428440b5816a3b040188d95019203940d88e6b03c6035c32f820c81cb00c46ca8403016a3b046c980c0819300c46ca8403016a3b0406081991b25030668d80d3025902d60188d950806000c64380b51d8a030426280c90332364c4268d1b025a03440678eb31cd60e2c16885171d99032606084cd190e00c46ca80b51d8a03fc12e81f11b2636dc7358d1b1e0e3aea063c34d20a1030664380311b2a02d47628ec3000a37947a88f69081a3aec75e8397213902d626581fd250606f42868504806300c473580c91d8a012676180ed040203fa018cec3011600146f280b51a36031c84180311cae067c311804900d63aea018c0b50806055476284cb206a)) (q (ReplayFast.packedGroup 6 0xa843e142a39aea45ec33842a18fda05f446d829709de0d4c128807f01021794408826118d63dfc623833f10b10a5e408817d044a400c14b885902fa342c174822506a601ec03f808300fa02043f687c3049e0af4136866d0b060bfc7bc834324f6060445b89310a3e12fa14bce2f0d3a3dbc14b87ed248a1f0a14bc17d044a400a147ce2f10210a0e8728e2e84ff01fc03e8d5504d3158446d417da37a233209ac595089e112c22680330e5e05f401a41278ac20314093811d10f625f2093c127075e08ea093c1270aa200b45cc85b1026a124c86c4127846e15842b880ef876a00b2062c0ef018a2f1a077c0c50ac6456c55240c5818a01941578260818b03bc06f827f024e03148ca844b047629c412a8269175d031609380ef0ac60a0c14780c514910a3e2e8919f02390a0e2e88ab3233e296a093c0ef024e037c2b180c50239049e13f80ef05061544147812721723fda093c27f024e08ea147c49101be3f2c08e40ef847609fc00d80ef0ac60a0c2a8811d04aa3fdc14b4283a35a0472077c34f08962c8c0c480ef0f4e384a13fc2370ac609fc4a690b3023909fe11b85630b8209fc0998e8684ff174411b8563233e2dac743427d825e00020e3c1c702390996019826484ef1f9c5334249848e36d2019c0330a620a9c124425b85ee2b7a124c40d0abd084e29385530ae50036109800c846b305c2f2422195ce36645d4421788961422105c395229d072627082530ac20ed418c40038392000c54641c984a607220fcc57f03ef36943c641f1864a45a20f4c4d908de08da0f2ca53023224aa0e6c5a11219072e6bd83928393093c51541c79f16037a0e2c84119ee0a2c1428dd283870c048ee835f0fe209fc18f41c18d1a4b920decfdd01bd06ee468819b1f1506e61808fab0eb506de293910104a6154c41c41b184fa47220d7c253063610241e4868a83431694317825f0bba0ba412386a324be0b4a0cfc70104a60e320ced1550321065e2e98216801f16e400740e183c2038201bc355006d06462b18a1282fb0d540cb417b89c223620b7c951018505a626d926e82bf216c11b40638b42018a0acc5d31a6d05560b183a8829b138c8474143876a0bf209bc58d020504b69158af8824b153c971411d82362a8c0848099153d046e8de8109954204244c88553153d04265388aa502122a8c74087251e6e421452841098ab603fc5528a711f0626442c98a5104f609bc1af8ecf06da040e1a6845e81ff03b4551855b13222a84528826f153e2a54130855300a503b6502856515422a7c54a8fd881c72afc110810f02e22b2206fc9b314c22cac06f80e281d3091c0b240e3965a155455d92e304a62ca206fcb2b165226cc2a991bd0ab62aec59589b304de194c1b6827b1d9d03762308a0881a740f44a940cd84a6278a062c25504bd02de2a5880d11c102d65ea85dc815728245128c0505f9028608c82fc812b08f452b409189023c9a044c5b50fdd01ce1b487de80cf2854522835d1435015e4fd898712e609544d34049a01a27cc51f824f155501062f0858d068d00ee271877c806f026c16b402d806e287c01d8ad500920d4492782f700820b4c121802c80a709ec73f404996fe2b544e680490d221a148808a7e80932d0456a8a7f139a2e04180922f1709010656a924f1f2e00b401dc9cd16fe2e0c2b0887b14fd00de53f89cd16fe158c5c285d1046e005456a402d864a000200ac5a504b5004e275853e801f0bb4004c35f0fdd001641d87090d1a0c542be8538800726341288a008003005473580031d7600041e78ec100123afc2088d951a9e0e8c029800f1a3600146f2803901a601bc3028fa1033234b472b80f5023611541df4003800a37940078d1b0072000400a8e6b00123afc643840f1d820f640018605210600ec0394003800a37940098ec308ba003c68d80091d7e0e6c000840f1d820f64763828f1cf6005473580031f4210546ca9045033206c404a904e802700b4000400f80020f5400783db000300547358001028a346c01b801300123afc75e80151cd6321c082803b838e365201bc01300023af400a8e6b00123afc0028de5006e3b040a28d1b0072034c081403780260054735800100123afc75e80051bca000c0a28d1b02923b0c0828d95251a36dc35d8ebb0dc6117424b904502c9004e00a8e6b000207cc75e80371d8611f476285071d7a00dc761847d1d8a004c00a8e6b0a2a3b0400a8e6b00123afc2078ebb0822353c6ca4037802a39ac0a4800080270054735800102923af400980151cd600040f980090212232401b84eb09a900de761847d0a023b12009c015007500060028de51c0603cc0048ebf1d7a10bc00a8e6b00023b040098ebb01423b140fb85150a0d00c6022906d0d761afc7af860d07424932009ce0300023b0475e80311b2a004c0048ebf07c6049476140319c06000476080151cd6321c0e38db6800300146f280f300123afc75e839d00c200547358083000610442078d951d76014c6a78f1f1a5a06640e48e5703ca00c406980d91a363acc0af82c9059e3b0c7578e7b0906000411a9056806307940028de501e6005473580091d7e00c4314863502f612d476281f71b4500c60f280051bca03cc0048ebf1d7a10bc03080151cd6020c9268d5f09063b1476181f702be346c01c806f018a03743014015802a) (ReplayFast.packedGroup 6 0x3a3c88842a1a4ca230a14bc66f048e0a5c342914d0cde01f40408d750f9d0a5e0d387e4852b05fc1a69271014e01040bf87310d5e1a1414a8247110205942cc82ff0b2e0c5c3608ef4852b1a1439486e9062a45342c182830082167c2b0872310550a0e03f8083056622ca112c69b014e01fc0c7c18f0fed05fe020859f02fe221427082250fca159437e85d111bd09b63e5914d0f9d0896041807f0dd222147ed869b04d2091c11242698082059445980130165089634280fe83af1ff48a68820834f01f40408e3482ff1c9479b86c5014e046c4109085112102c602085b30b62209a053c0b1014e010404c87b88163010405881379f660cd2058c0b1014d046e041807d0ac243ca058c7270162091c3428041013203fe41b914d101102ce4048e2f10a102c60328040815f01fc04187fd1fb62002053c86d0ff6207c05780a70fa902be03e80810545029e434886d0ac21fec053876b09de01fc0408f4d075e04dc42f92371089029e0208199047621b2020c0a700821e9405380410ff6207c08d87d500fa02048d7824f0d1219cc71a40a7823603fc3e580ff0236029c05980af01621f943e783010f1e0cd488082530aa609bc2de85270d121a0c38286610e161a3c89382950a9a0c8c2eb861909121e7207fc07d010205fc0d382070f6a03fc32186730f7235d43ca40ff8f3609b403f807d01fe1ea472e879481ff0894256826d01fe01fc03e84ed0a3a13d43ca82690f5e075c26f918c84d344140878cf10f8d069e0bf826d044a01fc03e82690352069c3da84df09c6043c3d791050f5109a63208f6f02fe1e6c3ca914f0f7105fe0bf824f04a220220bfc2ed04da03fc03f807d01020af433886751ede1914141820702fe3974134831b10622084087826703ad0a0e33986ad1fe905fe176807d01020af433986ad0fea05fc40b426d81fe1d9407f876100821dac08d875d0eb209a6180807d01020bb4127826c835738bc0c7411b84d203fc03f808300fa046c45d878b035622447ed86f10c8e0ae20d5c11b11a603fc3c582691176137c03f808300fa22b422384bd0f2e1bc410386470356043c0eb411b852e09a403f88af0106046c72988968237089414b828304d222bc26f811b0b4a382c37782b50e790a5e14182691c16010403f8081054221944598297069a200442583330d3a3dbc42b87ae852f09a411285a70bca13b414b887c85430a0c1348e0b0542227426f807f010601f42d08561051e1cdc39e86471ef21b2c0d484bb0846081c27a8435212d0a8603f84df1fc10a0e14186ef05410a0e13480ff05061dd2150c0ff0eca01043b5874d21090a0e03f80831ca61dc213fd14d105509a613488d3050609a442e834d04fe0892141c26901fe1e2c13482250542234c882810f05050a86134807f00fa224415086a10c8a0ae672e8816854309a41504297810601f42b083b522ba1b248d2428f8b423bba134c2250b4e03fc020807f00fa09a43b5886909ce434c42287fb1c5e1a843228e5d10be441408784e5035509a62e8822501fe09a41a6827f118615843bd84e50b4201fc041807d0e4217743648647084a06ac1d983b5021e20d4016427f89ce4142134c22504d209fc06f426980fe0204199869d1ede0104134828f021109a6112807b052e09a4461429790ae1ed4147c22504ff01ec134c4e7044d089646688e90ba2236c2d080ff0f0e020440882250fda09541394225902209a444685a9044a22dc27388db01fe1e1c03f808121a6216427282e284d323a42e880ff0f0e09fc408422581fe1e1c03f807d0962137c15c86f10c8e06ac0d4810f040e075c112888c83af13b491f84a11dc249cc6db8f510a3a390422440ff80fe020c07f829709de09a43368f791f9a075c14788b710b23f6c1a78f931119075e07f807f01020a5c474804110ee09a43368fcd066621641a785d10ce6075c424915d111a16a43fc426981fe075c3f6804110ee01f446d829d0f85075e134801301fe09a414b807b010601f445b82c909ba1bb436482a90066236c1678561013610941da888d093a075a167c29700fa02045fd8d8484d303fc42c80ff051e3f342ea82cf111a168c27082690e6d0b3e07f829703320eb495a42c981fe0ae603f8083114e111c159c4dd09790a5e46680ff80820a5c07f82b311a61f84418811b06be0c0444487b481ff03fc1a782b92502219215cc81f05661f5407f807f01061fec15c885f1fb61bac7b791af0f490ae61a784f120a103fe159807f00fa020443488d301be1f8446183330d3e19cc6ba80fe85070a0c40b42b386aa0ebc94082b3056b158446142b3918608dc03f808300fa22bc0168fdb076a4172150ce2f102d0a5e21c8c36844f12a42ad8fdf0872325c0ec418f9ea61fd20bec24f0f5101060be804101c712b40f84041902201043f6807d0102038c1a588591c5e1a7c3398d7511b5038e02087ed031e038c3c3817d00fe020c03e85e50ff213b445b888d1fb618f472e418f80fa02042d48811111a236c11386751ae90106071878702fa01f404083510c3a223411386a1051e216415482970ff201045fd8811031e318408c8c12852f1e1c03f808300fa22dc7ed86f10c8e0892113c0e30f0e01fc03e8645044b397440840e3854205f4408829706ae13bc112835300f6089c42c828301c6043c40780c28543))) (q (q (ReplayFast.packedGroup 6 0x153c01d85a92322170c396870b021227444ea85271ad2122c2a44109804e15bc2a79191225e00ee2d385a913e2273c4c9803b11fe173c4f340038b4e00e4013856f0a9e16a400189d913b627248c88cfe8007009c2b7805d00721784140824304220b4c08483e900062f7c63d8c7f18da31ac63b8c75194a07b42168ff11f8e3962084c0270ebd00e62ef85a70b52124428d8f5b007209ec1404039892200e42d485df0a36169c013856f1eb604cc0a2854f0afe0f341fc92cb076602cc08b849a815f009c0844039804e02bc01c8109994a03645f140af8bbe124428d8c3f19c602bc60f811708fa334c1e692d30afe31ea057c141196900e62ef84910a36009c2b7803917de0b3c5ed873f0da2193c1718109015e2f62084c11708ba11f45f383d317d102be0138141027a004201cc0af00721cfc36786d10c0e193c966907b138e04240d782e702a6050461542e7981a051c60541af83c645aa084c5a9195e4b6c6374039988632ec0138ca90282309413d803905e63252057c5a706ea02bc1938cba815f0dd42ef84910a36009c2b7854f02121cfc36786d10c0e193c17185a9005a08dc2d3807520f64b344e3831b035e1a345e080af177d0b8e2d4802d02122f6c5f2814702822f745ec81e302324a8a0f2c1e515ad0b462ef901c859f16a474d802c858f124c08b428185020b1c5ef828518d10b1e145865a8503009c5f18c6d0502320a0a8c543020d016602c85a9204103f66208c6319c2324c6618cd518420c7406b82e7085603f20a2d0ff1781026e0a283e107ea054461a8cb1196e120c04d412d8b4e16a40998f5b1f72094c87f8ba0804f0b1c2ef8f890b4e0b3c013826117e609ec0968c68859f009c2bd42c98b1a17842d38cad19763a3c33381270fa10b1e0138f010b4e0c9c1308c6f12ea015c1b8804906be32b2161c25100810ace18083170d0a0aca15ecbd5051d06f61af83010b6a149c2d0910d1f021d243a5874f04b2093429986850e361a4c38786af0a921d6c07b90eb06f60e7c24481df03790ae62d082b58dfa0ace3a49084847f149c1b383090b6a09bc2a9823f063e1a4434a8bf70e1612142a642a386ba0bea150c4e301410a5e0e88790852b03640914283861e403a00bc52d0a56195400b427f847624ac77d8ae284db149c30042698f3a175c0db41f79f2a07da0e4c5d323a502ce5cf8ba715ca07245a8835f0ba22a3c2d080b304d21d243a5874f0d0a1bf434986af229a1d6c27084e521d60de46e7837a84d307248428b50844f16a46c242258aca017a0ebc565002907268de810701322e7a059c561173d027612a80b280a700b44dc8ac300a62d1c5a18b45064229aa029c1c916862d1443089b90aa612b4561826f14d6094c8b0855b22a210e481f82271132076469f827b00a6164c64b8157013a0b1c49c81950f8907265a18a1714d62d144dc8dc90e121a348d78ac281c30c0444440b983c20b84070864f0171013613081648047008c02641bd8046415a07ec02301f906ae0118886834f008c6ae40fb804603ea0c7c0231f5d05fe011929682fb008c2fa4137804617ba05cc023017104d601186b0802f008c00b412b804617c2091c0231e8d026e04d8cb68237066c7e740ff823a416c06f40ed876a094c2b081c90b02160c29e905502f503a62e88714818b42b409d40b38ac614e2058c1190a2502be3988fb2814f2ec405380af0ab62ef2053c0af177a029c276882518a6054c8fe40a796fa029c5db40af953a02bc4f28555177502be5db83dd25cd029e54e80a712ba22645d840a7972a110c57983b50299026e08b8c16810706f408e408190f2265a03fcbbf13ce09bc57a407d8ac2056203dc553224d017e2d190668083174448d4033923a024c50440238082008c3938033066a44943dc40338082008c3938136804701f412380c500f60b646c180ff010201040b2809b0162171c24880a706ea004c01982e9069a0aa45b7859700be008c4108009112101ee34d80a700fe063c03e824701fe0314040869b0d0a010403d8e2f108e2064799875b0922043c059823b026a47ba03ec08300fa0314342834d03ae4ad407440838d361a14053807f035603b203ec0c50d8a18fc03f807d010602bc009811b101239743bf40af8d8a1a6c08d80b28107020c03f86e91fb61154342827f015d03fe041807f0dd23f6c06286c50d36046c13440c58cde03140d380fe818b031409187d702fa1ff2091c08300fe1ba47ed82470d8a1a6c020859f02ca046c27087e5016622cc2b2834f09d6062437e8bd30bc903fe342826c81db0a0c3fb40c5810203b402087e1018a230a076c335008201ec2d787c90b8903a6020812701fd0206112812b024605fc2d4866f008201f404087cb01da4994404856301d20b0a076c0ed00810896095812302fe029c1ba8109069a4ad2095c2250247048c34d8e2f0d0a04ac141d14d103104ae34d8e2f024602cc129879e824705fc37486850cde0a5414b8123048e0c6c18a810f0b0620d40d3807f01060acc3ee4123852e0a54020817f0e521ba4342866f0b3e01f4040816509e2428c09182831aea21d43ee4123869e01ec41a8189164604ac0918e13201e00d214bc295014e01040bf85a90e5219bc1ba859f00f601f4040829702ca13c41a782a11aea158439187dd03122c8c6fd8f2f1c26) (ReplayFast.packedGroup 6 0x177c2f085a70b52026c62b8011005a117411a813f186a3d6c078848305d62d3200cc4390006009c2b783f50bbe148c0018027013615ba001c0190006177c2c5803909aa00c201cc08b000600e40388dfd1af500e601c8003004e13d42f085a7205a141c1c98327059100e66fe8003007213fc7114039800600c62ef85012066480a00cc0030192391c00181fd0c2a37f479f4003803200e402d8003004e16a42ce843d087208dc01d83ef07ae0f8c0188ca9199e335c67580d1007a0e6485083870522180c302860b0c0e189c340804f1886056c0b08c2518ca03cc39a81df0cba1ccc09b8cc50b7e1224118830b04f23c8464a81fb05be08e46288a6510d63cf2027c0271952013c662865d02923192018c3ef07c60f5c0a7815b02c2016406880311d6e0e1c14886090c161a0403a8c3b183a317432e8cc11e4207ec08d8c4e80eb3adc303860301a2016c21989cb136230bc61581e31fe2090c61840318bbe178466d8cd1188a00c415f4059804e327c6508c33182a00c6219848b006100ee001803b00ea10e401c856707fa009c2d385a900b23d6c0968c6d0522320203ac0750076000c01c805b004e339c6538cc319aa034417081ef086604d430185671d6e33a203ac03b000601d41d9856707f901d601d85a9000610e411b843d0072009c2d38075011a051409988830ac2027c66d8ceb1956013c70e80d1188a319c4d88649014200b204fc439004e169c2d483e51eb604b464f828518ea3e5c646408d99960f9467440758076000c21e8039004e0e1c8348e1d1e4207ec0468c4119ce329c6318cd5052201d4588408d8076153c1fe80030bbe162c2688f510b520adc21c8237007210d42f085a7028a04cc2b08167021e301c0cc81d5011a109c3638f6f1f16027c6218c3d185230ec25a8f571725027e01392cb11c631246288c4f1d6e01d64d88602807700e40018027079e00ec03a809f18724b546678c9f199607b41c3848101a20a44790906503f603e4626409f86ae0f6421c85a70b52027c6748ceb188a051424083b516e61a5c4a6409f804e162c21c85df070e3c840ed81fb09a23da404f8ca91866329c6248ca30902400204fc5df0b1613447b4803d0522027c6738cdf086206ac1088c92813f16a421c85a71eb501d600183d9087200e401385a70b52027c64e8cc300ea331a04fc02700060f3c21c80390b4e16a404f92d5193e01d4665409f80060f6421c85a70b52027c67480ef0289027e001803907b200ec04f8439004e169c2d480af1866329c2408145076a049c5b940af807200f400183d9013e07bc2c584390bbe16a4068829105c2200c0bf82af086207dc3158c79099e14d47b9409f8b5210e401385a71952339c675807585223d6a01dc02700060f641e7843d003200e4027803b1952333c6758cc50522428430586810cba051c632404fa28241a201dc0030072006421e84390076013c0a38c58809f000c01c8019087a10e401d804f00060f6400c8075028e319a03ac039004e006403a814718a901d601e81ef01a20a44170817f0862051c3158c5e809f0f3c0a38c5a80770f641e78027019e00ec96a8c9f070e0a448348075197e4aac305403b804e177c2f085a9009e3c1c016811d0c12046432781af028230541bb82bf18320e1c83440198072000c0138019193632ec01d8c57087a10e404f80af079e0f646578cbd009e0e1c148860b20d21a0432e8cac815f04742d4802d196e08dc65d85a7196211f40a281170ac2050a04fc43d004e326c02d83ef07ae32f46588387052210cc8348023195900ee0018019007607cc07585df0bc210e4117813d2382408a01dc0270b1217841c7801103fe03ac0b74019997630d400180190902122c65b83d71961006601c8003007612440b6816b087a027c5fe90830c06189c49b8019189500ee0018039004e32dc64d83ef07ae0f8c65e8cb1195e0a447ff403980062fbc01c8bdb00762fb424081170b4e16a421c8145026600b45cd80ed1ff102860508b0680772fbc01c8bdb03da000c1eb83e317d22f9c245843320da1aec7af924d200e2f6201ccbe517de000c2ef85a9029e051c0a08bed0a3a2f6408b802d08fa11745f483cf17cd000e0018039004e15bc01d8ca5015e30fc6218c41085a0fa461c9089259902be01d80270ade02bc1f4814f029232bc65d8cb518ae1cec96640af804e00ec652803919c232dc673842d0282308421b900b138d00ee001803917b605e45f640038072000c123913304c2371c2bf8f97055e0f3401d80af0212048c2d38ba1152216a45b98247004e36044a9811908ca2f6460a8c11076e35aa091c0270b12161c2c685e10b4e162c11186b904ba166c061855d243504262c68109151a2e8c5d78f390f462c7a084c5611fb202ca057c5a70072009c2b7854f0b52338c5f78ca919ae325414286bd13b2276c4e4854719fd00ee013856f000615fc1e68261055e3e5c01c854f0b4e16a40578ce317de32a466b8c95050a1af40848545007622ac4e941098b5216c42e187270e0222844ea8c2d13e502be02e81ed0916009c6698ca117d2323c057842d05be0a1409140038072009c2f085a700060424140824304220b4c1678bf3009235a42458ca105162fa2167cc7f091631da084c0270ade153c2d385a9007604244e981070a4e22aa084c0270ade)) (q (ReplayFast.packedGroup 6 0x263c00c80a700b200c48e684f50f7e2a2a02cc0af0152016405388071f0102be05c84d9015d02e605380a90162158402c40b18ba2169415a40af803243f401840a98062006402c80af01522b4c05389a304a60ed484a809e815f016400c80a71346094c01891b5013e0ecc1da91a715a502a686185992242042c51a87be80b32eac57680a7003200c43df84f50386278201dc35d03410066053805900322bb401d8b25176617fc4f0403b8006006401892651755006600180590062049c6c292650032284401d8a028033016405480af149e29bc058855705da094400c40b1931e02be00180af00b202a401881271b0a1b0c2d6825522b6414c5ac40af800601640548031024e13bc9328ab9161a297c8a9914f0922013a054c0590132000c0188bab243215ec02c40a180060a5a02cca9b176a033402c409f8ac2174404ecdb503820a3a02cc059014e2ed42b08a9b20522bc204dc00324c902361d982ac80b300c48f98d7f2341013e1af86830d0a3cdc35490e91c9900c60538059009e026c5da8aed095a2ecc2de89e104de2a5c18085a512ae00c4046809f06be10ec2768c09034624ca04dc0590062023402785a101362a6c4c784ad149e029c54c85d106be16e42a989170f0a24cc2768a7c813700c4046809b1346029c20991090571026e2d08031011a029c2e8809b15de256427282b48137029c2e8808d036e154c89b8bf8806302340188a6f158e2d5c5ac81b713790236361800300b2023404e90d309da029c04d8561013f2a5c4ab8aed16f22ecc08c826f08750276018856116ad0236018808d161a2d5c0188ac70bb2029c4de8b59047e2d2a046c5d9014e023452f8a4f152e026c54c823f15110236046856117650236053808d013715844f0408d8bae026c046877312ae06f4493409b9572023c592408d811a1584576408d8b6a0d74181808c811f094c7c0408d9fa209bc21d819b181101d604e852710aa069432c406d8a9e2fe202dc00321a5016608e8bab014e17442d2805900b61a0c346868f0ac2177449488fd06023dac1378bac80b7158402c805b125244044ef405b814e17442d282b515d501660188b54809f00c4008823b15d900ee76e897a807345ec52a4031806246f401c803b12b62bc45da8a9316f500f61da90d502f500ee01c80310476243c576895716f20c046de80b11756153c2f986c2807300c401c823b15da3e9c14d4039806246f45788bb50072000c1a88bb51172278c880868d0c3a46642f281d1119e0a3a01cd1bd117208b48de8a3315e246642b189e319f20052018d1bd153608ec54b40278006179200ccfe30e621abc149920724a5004611d8165048e00245398fa525c50026004823b02ca091c5558f5d25c5002611d801100320024174854f207e2efa004c5b3001100461af80110d2e153c1af85b31f7e1fba008c23b002200661af8696802315544f34003800600440a5816302ae00e401383f307c20fb49248019007a31046708ccb19ce03cc05440198022000c0b18157029600e401383e1249205742ef851d0032169c7ab8b9a804f009c01c8003002217840ab81630296177c15f8ce9188a4884675402780060044013803902ba058c2ef851d025e00642d385a90a9e00c41ed804f020e05142a98f5a8073000c008815702ba00ea013c003004e00e41f883f50add00e601c80190006169c2d4805900da016c1f083d51902334422e84571509016e01c806d00b6045a036c059003200e43b6810f0022000c01385e10b4e31f467483f307c20fb46708cd519962fcc16d80db02ba052c6318c4103be03cc0548ce71af63db407e40598032009c2f085a70a9e01640368c7d009e2fcc12182d280db00e408b805900b7043c00880030bbe05740a5829f24063ee202cc00307b600c62a780308073004401c803c809f324c67485a702a2335201ec00302c600f201cc011000600e41f9815d02ae0b440968c0e8073124400c80110006009c2ef85e10b4e055c6078c15057e0a344f885351836462c09640198022000c0ae80190072043c01dc00300f200440a58163004e17842d38f9d011e072a01cc011007600e400c8003004e17842d3814b00f2013c1c38d7b07263e72027c039002200ec610801909ea16a400185df0bc20afc45083f30a46253201cc00307e20fd4018c0270add00660088003003200c40b18038807b055c61040318022000c0b1804f0bbe178408781d3033200642d4802700b200c401e8ca718c6339c67080d903c610b4016820d0c920ed445f8bc3034e3ce202cc10f000616a41ed83e7024e232487f8c412492318c6738ccb09161ccc219806c809f006400880030076013c1f983f100b2004401d85a90006009c2f085a70476052c87f89071f3a3ac479c40598bbe17842d385a918420afc0a285571eb5013e008800302c6004401d80190b52009c0188039007a329c6318ce719c20364216802d023a04643bc896501723ce201ec5a908ba00b201cc03b0b52169c610811d1ff20514454894c806316a401c802d00620b1c60d403b82ae000a018c003004e00c201cc003004e332c018c3ed0add006600880030bbe058c28e40118006009c00c801100620fc42b74031802232f40138c9b0006169c2d48cb71eb604b4143827d18dd004600183ed195e0fd465b83e119620fcc65a80271936) (ReplayFast.packedGroup 6 0x4091400b80160744028913d06a204bc589916280170744028822905ee0b2c075805500fa002c0064229a27a030a03ec051048e0aa40838351004e136409182290f02006403e823b0ac214e412f8553028901f62d0814f00ca06bc03e81e484530144154823b048e048c083852706a2009c26c8229023e15846da422982460d4401384d9048e08a4083852705160ed41288553206e2a4c02642518b4214ec38285611c5508a60a7825d028609440b28561045103ae02882cb1a8101460e8835105ee0b5c16980511fae03ac13241d1851a0d4490b825b004e44f40e88f98851b02f4154837305490a2e0918561034a048c01b81b7020d03fe129819c8003000407f41238002048a075c00101d50a1600090108067000401942818002359a04ac001012902060008080844300041104277800209da069c00101a5037600080dc8157000405540678002019a13fc001180908f6000823c820f0004083427d80022fca136c001161d099e000861284bb0004458425180021d0a08fc001023d090e000916e8477000474442398002401211ac001109108c600083ac845f0004333422d8002490a111c00122ed0846000919a83ff00048c341f980023ca20fbc001102507ce000888e83df000424b41ed80022c820f2c0011521076e0008b1483ab00045af41d38002240a0e5c00112c50706000890a837b000453b41af8002299a0d5c00114ad069e0008a84834b000456d41a3800227aa0cec00113f1065e0008a24830f000451c41838002286a0bfc001148905ee0008af882f300045b6416d80022cea0b5c0011751059e0008bc882cb00045c84161800228520aac001158105460008b1a829f00045584149800224fa0a3c0011269051600089b4828700044b84127800228b2092c00113b503360008a08814300044c140658002247202cc001132d015e00089c4809b00044d5404b8002254a01bc00113a500c60008948802700041da81228023061c00c400988960062000c009000200c2004c01301a20042000c0010012049c5df80df0bfe2bd2018c013024e00440688bc28027049c0098aab1eba0162009c013000200240938031006e2cc4553830306ce22242bd8b62806f00c400980010012049c7d985ff0e4e41dc5314031800200240938a53157a015c57e85552461004e0008009024e28fc0c18a3a8003004c2bd827b00220d3c06681270b820002009c011024e170413d80d100260bdc000c32700fe0002009c2a91b0600dc009826480230194004812700222e7c571855505350046093804d00220d446bb8065014200c4077816504ca091c02581430922124c0fc812515ad050e0b28247024e21fc0f2910280630044050812700ca17040a2803081430044032804d0012049c30e8165048e2bd43e98bbe8023049c0088065009a09fc565892b1602028456b8745157a0d3495a8af4814300240938fb315f901960938aab02ca44cc0268009024e2a9c52980110bfe02845314009828e002409389e7028601941238127134e0cbc97141478af600220a1c1271325002609389c113ce269c44c8008827b133c00c41379b120062093c23b1132049a099c3b30e46372c00c412f83ea3754488412d86ae42f43e840ff81fe4b1c08e4123978204b40918142825b25a4554813317120464271812f025a04f2099c12f12d204b45998aa90b4a2f3c099801902b22e82099c969026628f45e0812316ca0e0c21a84a1155216945e785d119c904ce5e0812316ca0e0c276812d16662aa41818bcf11ba0d44439815515fe39f41b3810f15920c5c0b9868306620062097c12316ca2f04097861d109104be5548969025a2ccc5c48119025e006422291591df904be5e0812316ca03bc1a88848825b04bc0968848825f04bc0a78018825f04bc4b484df179e04b451e8aff0ba204dc554412f8246051c5b2412d824605245b2412395522f040918151025a2f3a091c1511782016c09184ed1711048e0a88bcf026605844b48123003204bc3a4911517d6065c57f416182a20d3c0668bc082a3048c1ba8bcf166636bc1818ba122b216dc3f5868705d21d243a786850d362f547ee923b12d2091c14c82b10fe628f20a7cbc109ce048c7c48b6482472f3c0918bc0828f051c5e040eb833203aa0a4c8dd0141051e1ba8143843a2d9209fc5a50e6d04f682c8b32826f00544f8413386be2bfa097c34d03321a1433d92b5048e40945c4412d93e2426c51e8b49013601044b4412393e22aa4273812300b628f45a482ed22f22bfa091caa906ea2ccc3b38303247228f409186a90d0a034418b8969021e04641338b8882472ccc2739247040e480a075c3ad01d5046e505899914b229e43318aae822f24140a6844313b9042e22385bb04d904264dd80b314da2d3c2b081b7158903f612a819c8007000c7a640c180060302077c0030ff103ae00187da81a3000c6c240cd80063cd205cc0030f2102a650390c500ad029e7f982b1247502662508cdd1dc10166580804925c500c604c8312803300648de80a900b229bc02c8ac7014e174400c80311f0626f42c88b5921862cf43ce40a980b200648de8b5680b302a402c8a96815302a402c8a4e815f17442a98062815302bc05480310172154c02c83af14fa03262b083b5016d02e602c8a98815301640548a02815f01644c740a980b2)))) (q (q (q (ReplayFast.packedGroup 6 0x43c3d0807900ee030c0fe904d04fa1eea017c0e303a6026410e80a30456020408782010276232401790ad04f220ca051c22b0956087442680a3231e425c05e8bd701dd007610e84ab03a6043c07485fb0146322c05287a116c2229400e8ffa81d308742d181d301c6026413f8211023212ac1158217012a03a40d78093021e08a407887a081d3038c0d7800d012205c4074814e81e312ac0878d6508ba350c8c583d507ce03bc45e9097123205cc27a8d511ab212e41b280f08453084408780e3013208741159099012a04640d7814f06ce393c6dd421784560874087873911f642641c4421181320874071808103a609fc0488065028e093c2e441d381c60002040c08103a5080e2bf881483ff069c0cb824f006d02660878ced24e6026410b41f98122001c503803283d702447c3413d81e604f2089c12304a6038413e406380ae0164276819d0ba2016c0a280d100c6024415e407f80fe041c21c8113024501fe21c83b303f20f8c0f8807f03d607fc5ae8553137d07fe2a7811d1a8a07fc2a9825312c2027a0ffd18303f7158405841eb80fe10e45e3855313d901fe2a783e303e2119c0fc843917862d6c08e89e700fe070c21d9047021e07aa0fcc4390766153c6a290df023a2bec57a89a504a6027a0fac00903d703cc23841918322202c8a741d78422059a0d2c1a7034a075c0cb41e98246023408f41d18ba2053a0e7c0e1019a0244032814f024617441478677037f1ef402c401989a200620cdc4d30031063e26a8018831b063400c4189881600620c0c4c5003105be0c4801882c7114400c411789d60062079c4e9003103be2738018807b158401e40e78b4221d204cc4ed013103962de871c81c300040de909b029e038408e80e501a206bc1ae85d1001a02440328737100a09dc2bb40e58246053c2e8800d069a016c04d92b5020e136433d811f0a4e0922070c11d015e00040de909b029e003407780d1069a02440d7835d100902be7c8814e815b02446cf81a2812307fc121823908960ab493983b3021e13940918091020e070407e8064812307fc11c84e500c5021637d831a80170fcc005400f8ba21e12005c08500160f9c00783f10b963d542c885ab02ae11cc0488439046e0382048c9c313ee27bc4d4898112ee27441af8563007f1384402400f87e200fc04281091eaa055c1f385cb0b2211cc2d5800b087207a4048800f145e28ac0578a1c801f003c5d1866315d1003e2e8800f04262b8a048c97713ba06042fb8804807f039c7aa814b04f600fc0488439015a24546bd80cb0a8638142418eca81973c5c2418e24815b032c2a18bf11c66120c7964091807e3d540a5808507b602b47888f251c5a392c04840ad81ce0f9c1ed808504f63d540a58157007e02b42b5800b070e03cc10c899d06da387419480c303f610e40728f231da637ac7398e291cca0b7c06a819b0e8e13e44f640e584c203942408a951bfd03966f68e751e32399c22e804501c903ce2e5859108e635ec7868f091bce117421c802c815b15ac21c80ad070e06fc6bd899b050e3b22056cf111e4a38b40388090807f0f9c1ed827b1eaa055c2e5811708720d5c0a5856b010a002c71d816302de00fc2a985430fa202b4065c81b091611f4704403f87860f14030859108e62fc40e78eed1c623b646f98dab05c207ac13580f3007e032c0c741cf86ae120c7138db11c66355c22e80ad16122c720b7c59103d211cc2d5816f039e33647928da71bde38b422e84811442101c58e41cf86ae154c3e880ad037f26741438b171da905be78d8ed1050e3b9208bc439010a26541ab80e71eaa055c1f385cb0b2211cc2c78593001607a4056899506ae052c0b7925d0686009c08b84f3031a030a0b7c5f7132a0d5c0ae816f12ee08140b8833b031a157c00c84130806111c7a484bc815b164c2c885070a0202b40fe85e30692157426a4181821227741af89a082c7039c7aa815707ce02141ed815d0296073c0b8811706da058c2a987d103021a9410c418182122c7c7e88ae282c70db43298e251bd23c4478b8f0b1ce211740fc4117810e0604061410393aa26b408b899881c3021400583e707e23e0c8b0859102ae11cc48080e10ac22f1c2e885dd0d1a047451b914f15ed03865b18afd179a0d7c070408587e207c2005c3f30016185c0b181f080170fc41f985cb0016164c081400b87e60fc47aa814b02ba172c03b843907ce16440ab84730b560f6c1b6856b010a2ce432985e306aa06fc27a850703fa0cb46dd855d0016091c0e881f50d0e252c48f890512d625bc497844304d107d63a48685010507464a18955129e158451141bf8b9616ac0c9c219021204744eb8b9701be2e741299052810b0fcc1f88f550296057403b80e708720db40428d931c9243f494081bf0a020814061417d9ebe05f2070cafd14762d8c0708aa6825f24ac47f826f12cd02de2a980b68227154c0d140eb823a2b2406f406384624ad2028c05100c60004907807101d600ac822819281d7018c00082a9069a0b645b78597067a157c6c488ca80c701440758051020e048c11b81a30aa6018c01640eb8ba2059a03ec113029d0156129805680a30154028820322c5015600081f506e10146000834d01de026c5b38dc70cf500362b0812280170b543f98d92800307441148e3700a2002c1ab82a90532) (ReplayFast.packedGroup 6 0x4942e880910246168400390e101e600248ef81ce8053174411a80010122048c2d080070306049c7e285b7040e17ac0c384f51db5009612a814e803f35fc003401d894a113469881290779005607980090e05004e004813c8003426c0918107000e000400a80130aa6097402c80a1009a02b401c40138026005600082348027001c000827d020e048c2938769013602444d74007800e004c00081a302ce061c0bd85d1000e08dc00680150239001e0158011087200a40178007004a34040ad9086800f004c01580110002098413e8123003a007c01b8267076a001c1318dd8803f00c4009800104c20074017802b0022322c05281c5003e09e2018c123002600040158011003a001c14080ed006500be009801d024600a40158011000203040ab8007050200cc0768266805700ac10e8012805700a421c802b004a34040ad8157210d00ae009800104fa098421c801d06ea377c015822b23763fac6e180ef032a035c6d981dd041e194436984371de610146ed86571bb900ae009800104fa007411d800d0056322c0fc402b801a004c00e800104fa098424880dd207e048c2a783e9020e3764293918903d100a6009800104c200a4015811c805300ac014802f049e004c0008186805f00bc0098001005231c401582371e56003438f8a071ede09fc8d7823c805f00ac11b800d0022097c06f402b805600a40898013003a375c091802f043a009408f8d011d2100be009801d01da048a015c029034e003409180130002065c00e91470d121c1403d8106805301640098001033a174400681a3003a09f410e8076802700a408e802b0052004c0178237001a097c79585d50e6e3f3412086a90606061c0538166802700a4009801101bd004e0148013046e003401682a10286012c4a28068805f00a404b800d005600a411b8021047600bc1aa822f034100be018802f005500c6016802980563cac006802902ca069c2e8803d032e00840a880b9012200c201ec02902ca17440d381230056004c0068255013a02440088151045a02d2014cf2b005200f202ac14f035e0d740e8807d09ea45c40e7402980260034014868d00e601542e8805e80e7175402f4029824600a442b819d0056048c01488570baa0ca40098f2b001a0d7405580910dfa04fc39e85dd0d523f3436c926702e202f408c8073010102f62318169088215d407791e3003102ae09188570baa06647ee825500be020618186af0d46491c7f99267247603540ee82dd05e219fc10640298246004c0068055010200a4008800302c21744091825509c20272040c5d10122004c00682a1013a051c12a8021015501560b682a10022050a015c05309c205e42e88f2b001a177434681230056076c0de80551fb900ae0bc81bd002600840c185d1001a048c008825501220272009c02b0026014a015c02b0022004c0a88165034e0c0c1ae80b90102065a05cc16506ba003428780d1046d02d61818081911200da039c143028e020418180a68057004c015803702ca048c79580b880570244795800d0042038411d802b02ca0544018c0b5006100be006809101c24164010823b01c20244006802e8057008411d8f2b01c20244006802b00e600be017811906ba08c40d0402b84760244006802b0e3e3dbc091831b04a6051205dc213020d02e60cb8053058600c2057c26f156d02a608b8002812f008406f40819fba00ac18d405181de016a010c05101020d3415488c7068a008404b82030319025e33580c31b82025c82f402185520d3416982d905f2009c0c08fb70042205204bc2a91e2a0c441a68345118e02f404b92b70312384a017c02f02c9026e2e9823b01e602e204ac1cd0e6e02a479b8999131242144c3403d81c2053c270800d03a21c7c36b87210e0a00f4057880480fb003439b8f370e2606aa01ec12300fa06f400e827d007901f60e7835d013606ba015c14702320542014c00d09de075408b84ef09b213c4795802b017600a4008809504da037c2e9835d0656044c03e409589b2174c2ee86af0bc602541bc816d029e067417681a102fd02ee2788f2b005600440a8805302ca0d7404ac4d915ce17aa015c4ef03ae045a00dc5d30b4a177484981c88023026c04a8123003602ec01582210022088c0bd85d30ac60c043a98106812b025411b408b8116063a05dc09b0239025604084dd02be0252051c5630b42095491481e481333a3c5eb401b8136006a04ac34f02de00243d384f1069e05bc04c82831df240c200dc081030d00460b781170022022c05d80bf0036025410e8b528023026c08b8099069e0a0c10d88a3030a384c01a834700223cfc589409982c606240c7408181a20264091856109ba000404080e0813305bc1a7805105520d1204ac16f022e066a040c16703aa02c40bd40778122281a039c09120b100be0a781190285007604c810f01c600740f9802f095601cc03b87a080e7038c000821d045600bc464810f01c6026400e803103fe028c06287ba805f0264071801d005e05442ea821d006e02440e981a4805f08740718099003a00c41158073012a0ba400081a7006e065c0ff91af2072214a00ec099043a038c040809503a609fc00e8065235e3dbc2b285a31f121c8c077401d81c604640fb91bf003a0804017807780f2030a00ec1d301c6007408c91bf03ee08ac051834b0956)) (q (ReplayFast.packedGroup 6 0xbc2d080331506198c11f89ff14ba014448990c8806700a44c5402f950200a60108029005e273c00f800100a6070c27b80ef09ea0c041af85b7095a14741038c0904de2e1a017c029004200bc00f80530052158481380b0805f007c00080530386440427b80ef095a013a014c01f00a6267c56b8ad90aa600bc50680330ac200a2019cad70bb613643c4805b156900be2a985d100e900ae2b08004804313940108b708053007c02985d101622fe44cf4021803e014c53d8b7503f62b4200fd1bd0001006e2da85b7016500560b792788017000407984ed002232cc2e585ab0b2616447aa84f10bc607c401580150036002c0a583d50ade00841198b6f06da007a00dc0010022172c2c8802b002a178c69e84f1005236dc00d402b8002004413080f309e207c42768a95074e32cc012802900560ff403f806b1d563ab46c88ea31a2e3a9c23e8104805700040f88011004a00a407985d3079e257c087826104f613642b587e30bee0252014c0111a7d0096000800b00f2210a011c00103e20db41fe807f1d563ab474e8ea308fa1caa010c001002a34f40108db70ede156c2b740218002156c00a83bb0002172c2d585930bc60b6c69e88631bee03cc2768cb3002a11b40f88dc12092363c01a8139021a062c45a801f800207c43298192802b11bc23987cd1a7a00543b185e3003715ac59c4015800211cc0088f5502ae1002008c55b0001003647a82531275001e043808a8003001c26e8025000e008c27b84470b6e000400d80210022003400f85d1002a048c2d085dd0e6e43847e0888b03921a3436e835f06c6019c0d782850636123c07a802a8047006c0108011001a001c00f8025024600f409381ed03ca1374051825e8043009400d8123001a0084066827d0045008600381230b4202440068025005213dc00f84470392174439b86dd0b6e005424780f91ef212dc010836306be177433b802b037e0192015c05d0b4217743468255228e027418a804507360c140be81308053007c012801b0246168400685d10122177433b812701a60a740924021805e006e0708021006e02440068007004a048c2d0802921c2006c0f64029824616840108037001a00942e8801f01221cdc79b80071bf200f2003c00d000e002401285d102461684000802b004200cc04885dd0d1a012c9398029021e018c089831a809700ac01080330122007c01285d1024603840e582bd01bd00ce00383af0057001c00488e7000e0024079801f004a174409185a1012217743578647005649cc6b9810f040e00cc8ef8ff504ce06b40324033800e433c27a80250246168404881270b6e101a015c091000e002407980250ba200ac091402582ce001c6b982070066007c09185a10ac20244156802504761bf4354837d05d240fc0ce806d029d00960198143000e00840bf8093004a02440918561002a0ecc1dd8263079a053c600809c8067001c0b3849d0066002486640338022001c0b3814f02da048c2b084dd04be089c012402b80560472014c091003e048c2d0843900a9006e048823b003e048c2d080290286158400d4029812208ec00f8123057a00a411885610341007e000801f0042076c0de804b02920244091856102f217442d080328097001c6bf804a803f00040ea801f0002060c09181790ba2024405d8056809700040ea403d82d60d740f6402b800e477c0c34015802a00ac01bc3af000d00ae00a80110056037c69c8006805700dc015812304aa3f747b78015000e039c01dc00911cd00e62db868709ea13dc09b4037802a001c69c8186805700ac07080cc8057005415780071a72047200ac0150002008411d809102461684070802b029205e40ed856100670c0c000800702123df40ac8031821e03cc004918480570054070802104760244091802b028608c40a38561007500ae00a80e1012200ac010823b02460af42b080ff04bd00ae00a80e100420244091816d0ac202c40aa401b8bba1a8c38f8f6f03763f1200ac02f046a0004091802b002a060c1b083630002168404885d10bba1abc38f8f6f0e421b240e08183000e03340888023049a096400d803106fa081c10481870e2e108421a923e80630334129809100c2168401884d703d610bc59f403180c210ac14a401b8036001a011c5d10122001c04e801b811a061a00ac02b0ba200bc11a809102461684003802300961c8438f87370ce63dbc7bc806504aa005418a803121e213dc1838305082a006c3a08d748063095404f402382461684048802b0ba208d40038023011a1c84339800103461ef40ea40238056174401782350122018409185a10062078405d85250856035c01182c105ca04d436687ac806300ac2e8802f046a0244091809300c2168400085dd0176149413a86af0c8e10ac1ce81a9035a079c07a803104ae092c095803306fa015a019c2e101b22992018c5a10a4a09cc1628db501b214a430d402b805e08d400080910246001c0bc814302fe00940498031020e149c2e68db50a7a085420185d30e0e0ddc0798009005500c60188006805f00a4017817e806302340b3402582fe0094091402f800205e4091810703620672015c6452216063a014c0290ba208d400080910246168400387210d9200ac08481490b6e438404985eb03aa13d4046801308064692015c5d1012208d409185a122fa) (ReplayFast.packedGroup 6 0x268400189a5087200742b084068047000401180270005008e0008023004f154c12982690a96009c22d80848047149c0008023076a00a422180451f020acc2998459016100a60a6801900ee226402c4023876a17442de83010a4e082c0118561109d008e00884450886008c4bc8f81056602a408c8098804f067c386854a80331b9c8ff400180020064001898d023a00cc21c8987003a00a2012c26f06be0092000c0010032009c5558a5306be421408e874f08723ef2013c0010a9e2aac00c800114a60d7c553804f004b421455b874b0b022fd2000c0070b42000400d802f023a10e444c81d90ac2244c52140018156004400c811d207e00cc000843905d207642c985ab0b9e34fc0488031016a00ec0328fdf004a06543f78dbb123d0066036800700ce01a402985530192017a009c00709b208dc019851c801701e41af89a68013001c010894a800f001c0418d72800f00e40038037016e011a003c039002200dc005846f0776001c1e683fe800f00440418037001600e4238808b007a11bc003806b1966163c0048013087a0064102855f066e009a00cc009006e004404585930031004e01b800b0072358c23783bb08e2040404380350022022c003806b0b1e0024155855e800f00e4008800901e6001c02a81370026063431580371e420ffa02ac03901e6001c008800900aa063c3158071006e0ff46b183bb0aba2c6202ac009031a141a01cc0110b2200dc0454019814a18541a440098012028c27692030012028c02a80b88013002401b8019010648fc5cb8ae1173a16842b091e9100a137401c401980e60024008803700161154045859108ea11bc01e80ad00fe0f9c78b8e251a5639c40f780cf03be1b7c00c8627105d00260398009006e002c05d803d08ee11c41f280968177004401b800b0116164423783cf00fe032c78840098012020e01b80b8807307d4018c011016e34fa004d23f023a48fc06f85d500e6115491a8009006e00c422380bb017a05cc0ba8177017e13dc01c8e6f1e261d243428083038e010c7d192a2817f2bec8f48bc3178e13747f340bd9cc2398c46884f708fe120434e8f7115f502ee005923f02e223240758219021e11dc23883d3012d00c691f813703ea05c408780ea801332cc27a80090b6e1a1c3a486850062071a011c045088e110c029803703ea008c01e80bb1e4a11ec71640bb891211e471840b9815a002c2388591011900f60a0803c816f055c01e40b582ba00f2056c15300790266293835f060216e412c8255049a169412388ed01321fc4726831f1c7a447c6b8874904e2077c06a86850eb603ec33e40998a4e0d7c056809906f102b618085b90b4a174435486ab0e361a4c875848711f102661af83010b7216941748d8311e6421455b83850e9209c40f186850d362fdc25981b501ee1d6a006c00d04a624ac180835f025e2ada01ec02f0079007627a84f7003901961a6809900a1011e00584708077036c02385cf1f6d009601d8f5900c9007e00f8024801b007c0064095803e0252055c01f0235029e00f812c814b007c1b840a3803e194a050c01f0fa1027e00f875680034804000409da2a2000204dcf830001025e233800081271efc0004091803e392a046cf750001022e2e580008103007c5ae407d803e24f203cc01f1381014e00f805280ef007c47a4075803e24ea039c01f06d901be00f8b5a80db007c53a4069803e2622033c01f14e5019600f8a7880c7007c5b14061803e2b3202fc01f1491017600f8aca80b3007c4df4057803e286202ac49f0001013e3cc8a52809b00844a3404b804223da024c0211249011600f81088077007c523921c805b000422a823709c630dc478401d81de146a00cc3b100dd0026659803b003200dc0018045003a012400080f3001211bc0fa810f004609ec2ad801f06da0ecc1ff828900fe24843e88757093600b2024c00101e6031a00ec1f5024203cc0048d63000203cc0048007003a01242c990b480930004153852f04f609141669050808b00040fa815722d1008e079800908de0eec1e64019803e00040798009006e11bc1dd81f5000e000c0248261007a011400e81531fbe3e0c2ad85930b1e012c7d6827b079a141c69f82450032008c19d8026809700042ad827b0fc501160ab803da2d2000201bc4a70001000e00189ec805f12bc000400393e615844cc802f09de000c4c289f7006e35fc4ea403793e60ed40c889ac806712b4000402f805e00dc4ea83b5020500be482802f00662752017c491120a13944d689f713ba13b4017800903ea1e0c08783b320b203f44db805b130900de00089ad093e27744828037021e07d401789f6806f000427284ed093e16943ad90c50d123dbc2bc8cb918461c1409981530a6e333403f8522806715841da82a0803b007469d402d805a047455584ed0ac2023400f8aaf155629e452c8999023620f402d86ff1b8a29a2016c001003e128c00590b50b2211bc1d9802d14e615844c4801f14ea02dc524402d805a139408e8a530b4215845268439148642ea016c11d082e00a6000835f1c9a1d3c35784390ab63bfa010c02d005200844ea402f8ba6137c0854021803e00a456e802100a62a1c0178b2717162e3c1348663088e0144513402f95ba00bc0728b8e805f1a443429101171500a60148a4b003e00a4029802106be))) (q (q (ReplayFast.packedGroup 4 0x1a14815875b11fe010c08a80a9002e111400c4009800e001400080090016012c00185d111fe138c08c85f70129002e0038009000a0004026800b1212046402b8a3f0566283a005c005001200042d2824f002600540058b00802b0bb412791af22f21a244b5867310a5004e003801100120004002804d00ba01d40228443029a01bc1d9801f23f5002e020892a8013002400288991785002600280010b4a16d4004801300f225fc4d3800b236e3e0415d803e8027009400080230b6a00142d289fb141e414c1768abd01120d3c1ab8013062a0bfc1a0801505323d02009c2ed0b6a174434186851ede3cdc35485e706fa13d4103801309310096002805d004700242e8800500020c04137882d00ae46bc34682248013001c0008053001e002400ec30106be02ba007c007000a273a004c005000e2b5a002c007001e014c004801d0aa600940248561001200042da801d04a6154c03d80050dfe3cdc2f384f501250076003800f00a60024000804b0ac200748ab80a909ba02c44cf401d800e014c7c0899e8013001c000800f0046002400e8a21036e2b72011c00713a900762a982530ac20344002c007046e0012007c0070046003c000801d04a6154c877802a801f00742a9800e803b00040118007000616d42d2802f003a08dc21c802c803b) (ReplayFast.packedGroup 3 0x9bc2de80010016014c004800500ea04640dc809b0b26029a006c00b000a0172005c00b000600240028001001e004c00a892b001a3e0200ac5b506aa024c10f84ef09ea179c0e187490d0a1a6c151805b1579004e007800b00120014068896a801f00040018005001e007457a400f800a2f0a005c00703320084000811900060024002800b160216f4137902b03721a0c0508f79178600cc02881b30119002e00381990042000408c8009000a002c342902b06363e2c1238199157a1b5457a400b8b6a00240028749210a17a43d58ae3210a37e40288af4800700240028001001e000c4d387b700f20abc8428f810e92)) (q (ReplayFast.packedGroup 2 0x40598b0508860ed40a6889912dd0026004800313d20004002800d0006002a006c003178e0026019800880172efc0478af68013004421c8d3e800f001c5c74005800a002400180808013001c0298003000210e41da804500c2110c0a685cf00f9001603180038006002c002889900dd000e003800d0006) (ReplayFast.packedGroup 1 0x280030012000404e8593000e006c0198439002207642b7801f05d2019404f87ee80030004003800b13d1001e0038bcd178e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27831 : (runProg 6 (evenMask 217) (s27831,get4 s27831 0) p27831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h48 h64 h76 h84 h90 h91 h100 h102 h107 h114 h117 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4283 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R (R Z5199 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1870 100),Z6075,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z3341,Z7209,Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4562 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R (R Z5376 u90 90) u114 114),Z973,Z973⟩,⟨Z2196,Z6394,Z2196,Z2196⟩,⟨Z3550,Z7501,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4916 u84 84) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5498 u91 91) u114 114) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6761,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3776,(R Z7754 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z628,(R (R Z5068 u84 84) u115 115),Z628,Z628⟩,⟨Z1635,(R (R Z5769 u48 48) u115 115),Z1635,Z1635⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4331 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,(R Z5271 u114 114),Z798,Z798⟩,⟨(R u38 Z1945 38),Z6154,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z3412,Z7261,Z3412,Z3412⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4602 u107 107) u115 115),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1046 u53 53),(R (R (R Z5398 u48 48) u90 90) u115 115),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u76 Z2281 76),Z6506,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3595,Z7549,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z470 76),(R Z4952 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),(R Z5557 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2505 u128 128),(R Z6829 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3840,Z7824,Z3840,Z3840⟩⟩,⟨⟨Z663,(R (R (R Z5093 u84 84) u91 91) u107 107),Z663,Z663⟩,⟨(R u1 Z1675 1),(R (R Z5805 u107 107) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4366 u91 91) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5305 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,Z6218,Z2083,Z2083⟩,⟨Z3454,Z7300,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4650 u48 48) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R Z5429 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2323,Z6574,Z2323,Z2323⟩,⟨Z3665,(R Z7592 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z575 76),(R Z4990 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1495 u125 125),(R Z5610 u48 48),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2616,Z6892,Z2616,Z2616⟩,Z3878⟩,⟨⟨Z689,(R (R Z5121 u84 84) u114 114),Z689,Z689⟩,⟨Z1765,(R (R Z5841 u48 48) u114 114),Z1765,Z1765⟩,⟨Z3071,Z7064,Z3071,Z3071⟩,(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5333 u48 48) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2159,Z6330,Z2159,Z2159⟩,⟨Z3512,Z7366,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4692 u114 114) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5474 u48 48) u91 91) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6674,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3727,Z7701,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5037 u48 48) u115 115),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1562,(R (R Z5637 u48 48) u127 127),Z1562,Z1562⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6921,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5166 u84 84) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1854 100),Z5978,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z3206 126),Z7091,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4291 u90 90) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,(R Z5206 u90 90),Z772,Z772⟩,⟨(R Z1897 u53 53),Z6094,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3355,Z7223,Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4571 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R (R Z5382 u90 90) u107 107),Z980,Z980⟩,⟨Z2204,(R Z6411 u28 28),Z2204,Z2204⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),(R Z4931 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5511,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6793,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3783,Z7769,Z3783,Z3783⟩⟩,⟨⟨Z635,(R (R Z5075 u84 84) u90 90),Z635,Z635⟩,⟨Z1644,(R Z5777 u114 114),Z1644,Z1644⟩,⟨(R u121 Z2951 121),Z6950,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4336 u91 91) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R (R Z5278 u48 48) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1981 7),Z6170,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z304 7),(R Z4616 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),(R (R Z5406 u90 90) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z2285 100),Z6522,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3615,Z7558,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4959 u48 48) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,(R (R Z5566 u48 48) u114 114),Z1447,Z1447⟩,⟨(R u57 Z2516 57),(R Z6846 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3860,Z7834,Z3860,Z3860⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5097 u84 84) u91 91) u115 115),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7022,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,(R (R Z5314 u90 90) u91 91),Z866,Z866⟩,⟨(R u57 Z2097 57),Z6250,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3469,Z7308,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4655 u48 48) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,(R (R Z5436 u48 48) u91 91),Z1105,Z1105⟩,⟨Z2334,Z6610,Z2334,Z2334⟩,⟨Z3675,Z7598,Z3675,Z3675⟩⟩,⟨⟨(R u76 Z579 76),Z5019,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1499 u125 125),(R Z5616 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2634 u55 55),Z6896,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3882⟩,⟨⟨Z693,(R (R Z5148 u84 84) u107 107),Z693,Z693⟩,⟨(R Z1788 u36 36),(R (R Z5852 u48 48) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7072 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4443 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5339 u90 90) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨Z3521,Z7399,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z368 71),(R Z4731 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u126 Z2380 126),Z6694,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3735,Z7715,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z595 76),(R Z5045 u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1582,(R Z5645 u115 115),Z1582,Z1582⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6925,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,Z4068⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5173 u48 48) u84 84) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1858 100),Z6002,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7143,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,(R Z4235 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4307 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),Z5227,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u38 Z1928 38),Z6118,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨(R u38 Z266 38),(R Z4587 u127 127),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z989,(R (R Z5388 u90 90) u107 107),Z989,Z989⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨Z3574,(R Z7523 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z446,(R Z4939 u90 90),Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z5515 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2485,Z6797,Z2485,Z2485⟩,⟨Z3789,Z7780,Z3789,Z3789⟩⟩,⟨⟨Z646,(R (R (R Z5081 u48 48) u84 84) u90 90),Z646,Z646⟩,⟨(R Z1655 u128 128),(R Z5788 u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2956 121),Z6957,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4343 u48 48) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z5286 u114 114),Z811,Z811⟩,⟨(R u7 Z1992 7),Z6186,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,Z7288,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z309 7),(R Z4624 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R (R Z5417 u90 90) u127 127),Z1077,Z1077⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,⟨Z3620,Z7569,Z3620,Z3620⟩⟩,⟨⟨(R Z514 u12 12),Z4966,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5572 u114 114) u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6884,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3864⟩,⟨⟨Z680,(R Z5105 u84 84),Z680,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5822 u48 48) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3021 57),Z7051,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4399 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z877,(R (R (R Z5320 u48 48) u90 90) u91 91),Z877,Z877⟩,⟨(R u121 Z2126 121),Z6282,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3475,Z7318,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4670 u48 48) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,(R (R Z5464 u91 91) u107 107),Z1116,Z1116⟩,⟨(R Z2344 u125 125),Z6622,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3692,Z7605,Z3692,Z3692⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5024 u107 107) u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1541 126),(R (R Z5620 u107 107) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,Z6901,Z2668,Z2668⟩,(R Z3903 u84 84)⟩,⟨⟨Z700,(R (R Z5152 u84 84) u115 115),Z700,Z700⟩,⟨(R u100 Z1846 100),(R (R Z5868 u115 115) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7078,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4450 u115 115),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z935,(R (R Z5345 u48 48) u90 90),Z935,Z935⟩,⟨Z2185,(R Z6363 u28 28),Z2185,Z2185⟩,⟨Z3530,Z7459,Z3530,Z3530⟩⟩,⟨⟨Z387,(R (R Z4906 u84 84) u91 91),Z387,Z387⟩,⟨(R Z1205 u56 56),(R Z5486 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2393 126),Z6716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3741,(R Z7737 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z599,(R Z5056 u127 127),Z599,Z599⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5755 u107 107) u114 114),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2938 57),Z6932,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5181 u84 84) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1862 100),Z6022,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3321,Z7158,Z3321,Z3321⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4315 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R Z5241 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u38 Z1937 38),Z6134,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3385,(R Z7252 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z287,(R (R Z4596 u48 48) u107 107),Z287,Z287⟩,⟨Z1023,(R (R Z5392 u90 90) u115 115),Z1023,Z1023⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6474,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3589,(R Z7528 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z459,(R (R Z4945 u48 48) u90 90),Z459,Z459⟩,⟨(R Z1312 u28 28),(R Z5545 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2498,Z6807,Z2498,Z2498⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩,⟨⟨Z652,(R (R (R Z5087 u84 84) u90 90) u127 127),Z652,Z652⟩,⟨(R u1 Z1663 1),(R (R (R Z5797 u48 48) u107 107) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2963 121),Z6983,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4348 u91 91) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z5296 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6202,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),Z4644,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5423 u91 91),Z1088,Z1088⟩,⟨Z2318,(R Z6555 u28 28),Z2318,Z2318⟩,⟨Z3645,(R Z7588 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z520 76),Z4981,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1476,(R (R Z5580 u115 115) u127 127),Z1476,Z1476⟩,⟨Z2582,Z6888,Z2582,Z2582⟩,Z3874⟩,⟨⟨Z684,(R Z5117 u84 84),Z684,Z684⟩,⟨(R Z1736 u36 36),(R Z5830 u115 115),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z3031 57),(R Z7058 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R (R (R Z5326 u90 90) u91 91) u127 127),Z884,Z884⟩,⟨Z2143,Z6314,Z2143,Z2143⟩,⟨Z3501,Z7332,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4676 u114 114) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u118 118),(R (R Z5468 u91 91) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2348,Z6645,Z2348,Z2348⟩,⟨Z3713,Z7628,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z587 76),(R Z5031 u115 115),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1554,(R Z5627 u115 115),Z1554,Z1554⟩,⟨(R (R Z2692 u36 36) u56 56),Z6917,(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩,(R Z4051 u84 84)⟩,⟨⟨Z704,(R (R (R Z5159 u84 84) u107 107) u114 114),Z704,Z704⟩,⟨(R u100 Z1850 100),Z5958,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u62 Z3188 62),Z7087,(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4216⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4554 u107 107),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5351 u90 90) u127 127),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2191,Z6378,Z2191,Z2191⟩,⟨Z3545,Z7490,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4912 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R (R Z5492 u48 48) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2418,Z6735,Z2418,Z2418⟩,⟨Z3756,(R Z7746 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z620,(R (R Z5064 u84 84) u107 107),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5762 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2942 57),Z6937,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4093 u48 48)⟩,⟨⟨(R u71 Z742 71),(R (R Z5192 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1866 100),Z6046,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z3325,Z7176,Z3325,Z3325⟩,(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4284 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5200 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4564 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R (R Z5377 u90 90) u115 115),Z974,Z974⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z3563,(R Z7502 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5501 u91 91) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6764,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3778,(R Z7759 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z629,(R Z5071 u84 84),Z629,Z629⟩,⟨Z1637,(R Z5772 u48 48),Z1637,Z1637⟩,⟨(R u57 Z2947 57),Z6946,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4103 u115 115)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4332 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z799,(R Z5272 u115 115),Z799,Z799⟩,⟨(R u38 Z1948 38),Z6155,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z3413,Z7262,Z3413,Z3413⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4603 u107 107) u115 115),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1047 u53 53),(R (R Z5401 u48 48) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z2282 100),Z6510,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3596,Z7550,Z3596,Z3596⟩⟩,⟨⟨Z473,(R Z4953 u91 91),Z473,Z473⟩,⟨(R Z1365 u28 28),(R (R Z5558 u107 107) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2506 u128 128),Z6830,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3854,Z7827,Z3854,Z3854⟩⟩,⟨⟨Z665,(R (R Z5094 u84 84) u91 91),Z665,Z665⟩,⟨(R u65 Z1689 65),(R (R (R Z5806 u107 107) u114 114) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7001,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4368 u91 91) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z5306 u115 115) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),Z6222,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3455,Z7302,Z3455,Z3455⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4651 u48 48) u114 114),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1101 u30 30),(R Z5433 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2325,Z6586,Z2325,Z2325⟩,⟨Z3670,(R Z7593 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z576 76),(R Z5012 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1496 u125 125),(R Z5611 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2623,Z6893,Z2623,Z2623⟩,Z3879⟩,⟨⟨Z690,(R (R Z5122 u84 84) u115 115),Z690,Z690⟩,⟨Z1779,(R (R (R Z5842 u48 48) u114 114) u127 127),Z1779,Z1779⟩,⟨(R Z3092 u64 64),Z7068,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5334 u90 90) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2161,Z6334,Z2161,Z2161⟩,⟨Z3515,Z7367,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z365 71),(R Z4703 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2367 62),Z6678,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3729,Z7703,Z3729,Z3729⟩⟩,⟨⟨(R u76 Z592 76),(R Z5040 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1563,(R (R Z5638 u114 114) u115 115),Z1563,Z1563⟩,⟨(R u62 Z2790 62),(R Z6922 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5170 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1855 100),Z5986,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z3209 126),Z7096,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4292 u90 90) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R (R Z5207 u90 90) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u117 Z1914 117),Z6102,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R (R Z5383 u48 48) u90 90) u107 107),Z982,Z982⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨Z3569,Z7513,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R Z5512 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2481,Z6794,Z2481,Z2481⟩,⟨Z3784,Z7774,Z3784,Z3784⟩⟩,⟨⟨Z637,(R (R Z5078 u84 84) u90 90),Z637,Z637⟩,⟨Z1646,(R (R Z5778 u114 114) u127 127),Z1646,Z1646⟩,⟨(R u121 Z2952 121),Z6953,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4339 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R (R Z5279 u107 107) u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1984 7),Z6174,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3425,Z7275,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4618 u107 107) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z5407 u90 90) u114 114) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6526,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3616,Z7562,Z3616,Z3616⟩⟩,⟨⟨Z484,(R (R Z4960 u91 91) u114 114),Z484,Z484⟩,⟨Z1459,(R (R Z5567 u48 48) u115 115),Z1459,Z1459⟩,⟨(R u57 Z2521 57),Z6854,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3861,Z7843,Z3861,Z3861⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5100 u84 84) u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5817 u48 48) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3018,Z7032,Z3018,Z3018⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4391,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z871,(R (R Z5317 u90 90) u91 91),Z871,Z871⟩,⟨(R u121 Z2115 121),(R Z6254 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3470,Z7309,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z337 7),(R Z4666 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R (R Z5437 u91 91) u114 114),Z1108,Z1108⟩,⟨Z2336,Z6614,Z2336,Z2336⟩,⟨Z3677,Z7601,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z580 76),(R Z5020 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1530 126),(R Z5617 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2635 u55 55),Z6897,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3883⟩,⟨⟨Z695,(R Z5149 u84 84),Z695,Z695⟩,⟨(R Z1789 u36 36),(R (R Z5855 u114 114) u115 115),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3118 u128 128),Z7073,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4446 u114 114),Z141,Z141⟩,⟨Z921,(R Z5342 u90 90),Z921,Z921⟩,⟨Z2177,Z6354,Z2177,Z2177⟩,⟨Z3522,(R Z7413 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z369 71),(R Z4732 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1187,(R (R Z5481 u48 48) u91 91),Z1187,Z1187⟩,⟨(R u126 Z2384 126),Z6702,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3737,Z7727,Z3737,Z3737⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5046 u114 114) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5646 u115 115) u127 127),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6926,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,Z4071⟩,⟨⟨(R u7 Z722 7),(R (R Z5176 u48 48) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1859 100),Z6010,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z3234 u64 64),Z7154,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4236 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4308 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,(R Z5229 u114 114),Z787,Z787⟩,⟨(R u38 Z1930 38),Z6122,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3376,(R Z7248 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u38 Z267 38),(R Z4588 u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z992 u28 28),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2245,Z6434,Z2245,Z2245⟩,⟨Z3575,(R Z7524 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z447,(R Z4942 u90 90),Z447,Z447⟩,⟨Z1296,(R Z5516 u115 115),Z1296,Z1296⟩,⟨Z2487,Z6799,Z2487,Z2487⟩,⟨Z3800,Z7788,Z3800,Z3800⟩⟩,⟨⟨Z647,(R (R (R Z5082 u84 84) u90 90) u114 114),Z647,Z647⟩,⟨(R Z1656 u128 128),(R (R Z5789 u48 48) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2957 121),Z6959,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4344 u48 48) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5290,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),Z6190,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3441,Z7290,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z310 7),(R Z4627 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5418 u91 91),Z1079,Z1079⟩,⟨Z2308,(R Z6546 u28 28),Z2308,Z2308⟩,⟨Z3633,(R Z7578 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z515 u12 12),(R Z4973 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5575 u114 114),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2573,Z6885,Z2573,Z2573⟩,Z3866⟩,⟨⟨Z681,(R (R Z5108 u48 48) u84 84),Z681,Z681⟩,⟨Z1712,(R (R Z5823 u114 114) u115 115),Z1712,Z1712⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4400 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z879,(R (R (R Z5321 u90 90) u91 91) u114 114),Z879,Z879⟩,⟨(R u121 Z2128 121),Z6294,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,Z7320,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4671 u48 48) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u118 118),(R Z5465 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2345 u125 125),Z6634,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3696,Z7614,Z3696,Z3696⟩⟩,⟨⟨(R u76 Z584 76),(R Z5027 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1542 126),(R (R Z5624 u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2670,Z6903,Z2670,Z2670⟩,(R Z3914 u91 91)⟩,⟨⟨Z701,(R Z5155 u84 84),Z701,Z701⟩,⟨(R u100 Z1847 100),Z5891,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7082,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4200⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4451 u115 115),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z938,(R (R Z5346 u90 90) u114 114),Z938,Z938⟩,⟨Z2186,Z6366,Z2186,Z2186⟩,⟨Z3531,Z7470,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z389 1),(R Z4907 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R (R Z5487 u91 91) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2396 u102 102),Z6732,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3750,(R Z7738 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z609,(R (R Z5058 u84 84) u91 91),Z609,Z609⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5759 u107 107),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2939 57),Z6933,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4089⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1863 100),Z6030,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z3322,Z7168,Z3322,Z3322⟩,(R (R Z4254 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z5245,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u38 Z1939 38),Z6138,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z3386,(R Z7253 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z290,(R (R Z4598 u107 107) u114 114),Z290,Z290⟩,⟨Z1025,(R Z5395 u90 90),Z1025,Z1025⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6494 u28 28),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3591,(R Z7529 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4946 u90 90) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5549,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2501 u128 128),(R Z6808 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3835,Z7801,Z3835,Z3835⟩⟩,⟨⟨Z653,(R (R Z5088 u84 84) u91 91),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5800 u48 48) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6993 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4351 u91 91) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z5298 u114 114) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z2074 100),Z6206,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3449,(R Z7297 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z318 71),(R Z4647 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1089,(R (R Z5424 u48 48) u91 91),Z1089,Z1089⟩,⟨Z2319,(R Z6558 u28 28),Z2319,Z2319⟩,⟨Z3647,(R Z7589 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4985 u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1481,(R Z5586 u127 127),Z1481,Z1481⟩,⟨Z2584,Z6889,Z2584,Z2584⟩,Z3875⟩,⟨⟨Z685,(R (R Z5118 u84 84) u107 107),Z685,Z685⟩,⟨(R u100 Z1740 100),(R (R Z5831 u115 115) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4416,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z885,(R Z5327 u90 90),Z885,Z885⟩,⟨Z2145,Z6318,Z2145,Z2145⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z361 71),(R Z4687 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u118 118),(R Z5471 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u62 Z2354 62),Z6646,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3715,Z7634,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z588 76),Z5034,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1555,(R (R Z5632 u48 48) u114 114),Z1555,Z1555⟩,⟨(R u120 (R u100 Z2709 100) 120),Z6918,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,(R Z4052 u84 84)⟩,⟨⟨Z705,(R (R Z5163 u84 84) u107 107),Z705,Z705⟩,⟨(R u100 Z1851 100),Z5962,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z3191 62),Z7088,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4556 u107 107),Z194,Z194⟩,⟨(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115),(R (R Z5373 u90 90) u107 107),(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115),(R (R (R (R Z968 u84 84) u87 87) u91 91) u115 115)⟩,⟨Z2193,Z6382,Z2193,Z2193⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z402 1),(R Z4913 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z5493 u48 48) u91 91) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2423 u48 48),Z6737,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3757,(R Z7749 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z621,(R Z5065 u84 84),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2943 57),Z6938,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4095 u48 48)⟩,⟨⟨(R u71 Z745 71),(R (R Z5193 u90 90) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1867 100),Z6054,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z3326,(R Z7178 u28 28),Z3326,Z3326⟩,(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4286 u48 48) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,(R (R Z5201 u48 48) u90 90),Z754,Z754⟩,⟨(R u38 Z1873 38),Z6082,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3352,Z7218,Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4567 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5380 u90 90),Z976,Z976⟩,⟨Z2200,(R Z6409 u28 28),Z2200,Z2200⟩,⟨Z3564,Z7503,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4920 u84 84) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z5502 u91 91) u115 115) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6766,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3780,(R Z7761 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z631,(R (R Z5072 u84 84) u127 127),Z631,Z631⟩,⟨Z1638,(R (R Z5773 u48 48) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2948 57),Z6947,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4334 u91 91) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z5275,Z800,Z800⟩,⟨(R u38 Z1949 38),Z6158,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z3415,Z7263,Z3415,Z3415⟩⟩,⟨⟨(R Z298 u102 102),(R Z4614 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1049 u53 53),(R (R (R Z5402 u48 48) u90 90) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6514,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3613,Z7554,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z477 76),(R Z4956 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R Z5560 u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,Z6837,Z2507,Z2507⟩,⟨Z3858,Z7828,Z3858,Z3858⟩⟩,⟨⟨Z667,(R (R (R Z5095 u48 48) u84 84) u91 91),Z667,Z667⟩,⟨(R u65 Z1692 65),(R (R Z5809 u107 107) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7007,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4371,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5312 u127 127),Z859,Z859⟩,⟨(R u57 Z2089 57),Z6226,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3456,Z7303,Z3456,Z3456⟩⟩,⟨⟨Z334,(R (R Z4652 u48 48) u114 114),Z334,Z334⟩,⟨(R Z1102 u30 30),(R (R Z5434 u91 91) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨Z3672,(R Z7594 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z577 76),(R Z5014 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1497 u125 125),(R Z5612 u115 115),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2629,Z6894,Z2629,Z2629⟩,Z3880⟩,⟨⟨Z691,(R Z5125 u84 84),Z691,Z691⟩,⟨Z1782,(R (R Z5845 u48 48) u115 115),Z1782,Z1782⟩,⟨(R (R Z3093 u28 28) u64 64),Z7069,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5335 u90 90) u115 115),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2162,Z6338,Z2162,Z2162⟩,⟨Z3517,Z7379,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z366 71),(R Z4704 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5476 u91 91) u107 107) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6682,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3732,Z7705,Z3732,Z3732⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5041 u48 48) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1564,(R Z5641 u114 114),Z1564,Z1564⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6923,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u7 Z716 7),(R (R Z5171 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1856 100),(R Z5990 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7097 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4295 u90 90) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5212 u91 91),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6110,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨Z247,Z4583,Z247,Z247⟩,⟨Z983,(R (R (R Z5384 u90 90) u107 107) u114 114),Z983,Z983⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩,⟨⟨Z436,(R (R Z4937 u90 90) u91 91),Z436,Z436⟩,⟨(R u57 Z1254 57),Z5513,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2482,Z6795,Z2482,Z2482⟩,⟨Z3786,Z7778,Z3786,Z3786⟩⟩,⟨⟨Z641,(R (R (R Z5079 u84 84) u90 90) u107 107),Z641,Z641⟩,⟨Z1649,(R Z5781 u115 115),Z1649,Z1649⟩,⟨(R u121 Z2953 121),Z6955,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4340 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,(R Z5283 u107 107),Z804,Z804⟩,⟨(R u7 Z1986 7),Z6178,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3427,Z7276,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4619 u107 107) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u87 87),(R (R Z5410 u90 90) u115 115),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u76 Z2287 76),(R Z6534 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3617,Z7564,Z3617,Z3617⟩⟩,⟨⟨(R Z491 u90 90),(R Z4964 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R Z5570 u48 48),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6866,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3862,Z7849,Z3862,Z3862⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z5818 u48 48) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3019 57),Z7037,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,(R (R (R Z5318 u90 90) u91 91) u107 107),Z873,Z873⟩,⟨(R u121 Z2117 121),Z6262,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3471,(R Z7310 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z338 7),(R Z4667 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1113,(R (R Z5438 u91 91) u115 115),Z1113,Z1113⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,⟨Z3689,Z7602,Z3689,Z3689⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5022 u48 48) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1535 126),(R (R Z5618 u48 48) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2637,Z6898,Z2637,Z2637⟩,Z3885⟩,⟨⟨Z696,(R (R Z5150 u48 48) u84 84),Z696,Z696⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z5856 u114 114) u115 115) u127 127),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R Z3120 u128 128),Z7074,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4447 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z924,(R (R Z5343 u90 90) u107 107),Z924,Z924⟩,⟨Z2180,Z6358,Z2180,Z2180⟩,⟨Z3527,Z7425,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1193,(R (R Z5482 u91 91) u114 114),Z1193,Z1193⟩,⟨(R u126 Z2386 126),Z6713,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3738,Z7728,Z3738,Z3738⟩⟩,⟨⟨(R u76 Z597 76),(R Z5049 u115 115),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5652 u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u120 Z2923 120),Z6927,(R u120 Z2923 120),(R u120 Z2923 120)⟩,Z4084⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5177 u48 48) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1860 100),Z6014,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3318,Z7155,Z3318,Z3318⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4310 u90 90) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,Z5233,Z788,Z788⟩,⟨(R u38 Z1931 38),Z6126,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3382,(R Z7250 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z268,(R (R Z4594 u48 48) u107 107),Z268,Z268⟩,⟨(R Z994 u28 28),(R (R Z5390 u48 48) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6438,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3577,(R Z7525 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z450,(R (R Z4943 u90 90) u107 107),Z450,Z450⟩,⟨(R (R Z1310 u28 28) u30 30),Z5519,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2489,Z6803,Z2489,Z2489⟩,⟨Z3823,Z7791,Z3823,Z3823⟩⟩,⟨⟨Z649,(R (R (R Z5083 u84 84) u90 90) u115 115),Z649,Z649⟩,⟨(R Z1658 u128 128),(R (R Z5795 u107 107) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4346 u91 91) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z5292 u48 48) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z6194 u28 28),Z2030,Z2030⟩,⟨Z3443,Z7293,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z315 7),(R Z4631 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5421 u91 91),Z1082,Z1082⟩,⟨Z2310,(R Z6550 u28 28),Z2310,Z2310⟩,⟨Z3642,Z7579,Z3642,Z3642⟩⟩,⟨⟨(R Z518 u12 12),Z4977,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5576 u114 114) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,Z6886,Z2576,Z2576⟩,Z3868⟩,⟨⟨Z682,(R Z5113 u84 84),Z682,Z682⟩,⟨(R u38 Z1729 38),(R Z5826 u114 114),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4403 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R (R (R Z5322 u90 90) u91 91) u115 115),Z882,Z882⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨Z3495,Z7321,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4672 u48 48) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R (R Z5466 u48 48) u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2346 u125 125),Z6638,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3708,Z7615,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5028 u107 107) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1546 126),(R Z5625 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2675,Z6905,Z2675,Z2675⟩,Z3966⟩,⟨⟨Z702,(R (R Z5156 u84 84) u127 127),Z702,Z702⟩,⟨(R u100 Z1848 100),(R Z5915 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7084,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4203⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4462,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z940,(R (R Z5347 u90 90) u115 115),Z940,Z940⟩,⟨Z2187,Z6370,Z2187,Z2187⟩,⟨Z3533,Z7471,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R (R Z5488 u48 48) u91 91) u114 114),Z1222,Z1222⟩,⟨Z2401,Z6733,Z2401,Z2401⟩,⟨Z3752,(R Z7742 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z615,(R Z5060 u84 84),Z615,Z615⟩,⟨Z1606,(R (R Z5760 u107 107) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2940 57),Z6934,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4091⟩,⟨⟨(R u71 Z739 71),(R (R Z5185 u84 84) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1864 100),Z6038,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z3323,Z7173,Z3323,Z3323⟩,(R (R Z4255 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4318 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R Z5268 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1940 38),Z6142,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z294,(R (R Z4599 u107 107) u114 114),Z294,Z294⟩,⟨Z1028,(R (R Z5396 u90 90) u127 127),Z1028,Z1028⟩,⟨(R u100 Z2279 100),Z6498,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3593,Z7537,Z3593,Z3593⟩⟩,⟨⟨(R Z464 u12 12),(R Z4950 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R Z5550 u127 127),Z1358,Z1358⟩,⟨(R Z2503 u128 128),Z6809,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3837,Z7818,Z3837,Z3837⟩⟩,⟨⟨Z654,(R (R Z5089 u84 84) u91 91),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2965,(R Z6995 u28 28),Z2965,Z2965⟩,(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4362 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5301 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6210,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3451,Z7298,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z320 71),(R Z4648 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1097 u30 30),(R (R Z5425 u91 91) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2320,(R Z6562 u28 28),Z2320,Z2320⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z573 76),(R Z4986 u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1485,(R Z5608 u107 107),Z1485,Z1485⟩,⟨Z2585,Z6890,Z2585,Z2585⟩,Z3876⟩,⟨⟨Z686,(R Z5119 u84 84),Z686,Z686⟩,⟨(R u100 Z1753 100),(R Z5837 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z3033 57),Z7060,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4419 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z887,(R Z5330 u90 90),Z887,Z887⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨Z3505,Z7334,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z362 71),(R Z4688 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5472 u91 91) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6654,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3716,(R Z7695 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z589 76),(R Z5035 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1557,(R (R Z5633 u48 48) u115 115),Z1557,Z1557⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6919,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z4055⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1852 100),Z5970,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7089,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4559,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R Z5374 u90 90),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,⟨Z2194,Z6386,Z2194,Z2194⟩,⟨Z3547,Z7492,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4914 u48 48) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5494 u91 91) u114 114) u115 115),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2425 u48 48),Z6748,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3763,(R Z7750 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z623,(R (R Z5066 u48 48) u84 84),Z623,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5767 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2944 57),Z6939,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4096 u48 48)⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1868 100),(R Z6062 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z3333,Z7203,Z3333,Z3333⟩,(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4288 u48 48) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R (R Z5202 u90 90) u114 114),Z758,Z758⟩,⟨(R u38 Z1876 38),Z6090,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3353,Z7220,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4568 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R (R Z5381 u90 90) u127 127),Z977,Z977⟩,⟨Z2202,(R Z6410 u28 28),Z2202,Z2202⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),(R Z4921 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5508 u91 91) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6767,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3782,(R Z7763 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z632,(R (R (R Z5073 u84 84) u90 90) u91 91),Z632,Z632⟩,⟨Z1643,(R (R Z5774 u114 114) u115 115),Z1643,Z1643⟩,⟨(R u121 Z2949 121),(R Z6949 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4335 u91 91) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),(R Z5276 u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1950 38),Z6162,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z3422,Z7270,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z302 7),(R Z4615 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u76 Z2284 76),Z6518,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3614,Z7555,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z479 76),(R Z4958 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5564,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3859,Z7830,Z3859,Z3859⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1694 65),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7020,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R (R Z5313 u90 90) u91 91),Z864,Z864⟩,⟨(R u57 Z2095 57),Z6238,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3458,Z7307,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4654 u48 48) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5435 u91 91),Z1103,Z1103⟩,⟨Z2332,Z6594,Z2332,Z2332⟩,⟨Z3674,(R Z7595 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u76 Z578 76),(R Z5015 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1498 u125 125),Z5615,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2633,Z6895,Z2633,Z2633⟩,Z3881⟩,⟨⟨Z692,(R (R Z5126 u84 84) u127 127),Z692,Z692⟩,⟨(R Z1787 u36 36),(R (R (R Z5846 u48 48) u115 115) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7070,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4442 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5338 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2164,Z6342,Z2164,Z2164⟩,⟨Z3519,Z7380,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4707 u115 115) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R (R Z5479 u91 91) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),Z6690,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3733,Z7714,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5042 u114 114) u115 115),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1566,(R (R Z5642 u114 114) u127 127),Z1566,Z1566⟩,⟨(R u120 (R u119 Z2910 119) 120),Z6924,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5172 u48 48) u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1857 100),Z5998,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7138,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4306 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R Z5216 u91 91) u114 114),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u38 Z1925 38),Z6114,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3373,Z7241,Z3373,Z3373⟩⟩,⟨⟨(R u38 Z263 38),Z4584,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z986,(R (R (R Z5385 u90 90) u107 107) u115 115),Z986,Z986⟩,⟨Z2215,Z6422,Z2215,Z2215⟩,⟨Z3572,Z7520,Z3572,Z3572⟩⟩,⟨⟨Z440,(R Z4938 u90 90),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5514 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2484,(R Z6796 u28 28),Z2484,Z2484⟩,⟨Z3787,Z7779,Z3787,Z3787⟩⟩,⟨⟨Z644,(R (R Z5080 u84 84) u90 90),Z644,Z644⟩,⟨(R Z1654 u128 128),(R (R Z5782 u115 115) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2955 121),Z6956,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4342 u48 48) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R (R Z5284 u107 107) u127 127),Z808,Z808⟩,⟨(R u7 Z1990 7),Z6182,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,Z7287,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z308 7),(R Z4623 u48 48),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R (R (R Z5411 u90 90) u115 115) u127 127),Z1076,Z1076⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6538 u28 28),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z493,(R (R Z4965 u91 91) u127 127),Z493,Z493⟩,⟨(R Z1469 u30 30),(R (R Z5571 u48 48) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6878,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3863⟩,⟨⟨Z679,(R Z5102 u84 84),Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z5821 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3020 57),Z7039,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z875,(R (R Z5319 u90 90) u91 91),Z875,Z875⟩,⟨(R u121 Z2119 121),Z6266,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,Z7311,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),(R Z4668 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z5441 u91 91),Z1114,Z1114⟩,⟨(R Z2342 u125 125),Z6618,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3691,Z7603,Z3691,Z3691⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5023 u107 107) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1536 126),(R (R Z5619 u107 107) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩,Z3886⟩,⟨⟨Z699,(R (R Z5151 u84 84) u114 114),Z699,Z699⟩,⟨(R u100 Z1845 100),(R (R Z5862 u114 114) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z3123 u128 128),Z7077,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4448 u114 114),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z926,(R Z5344 u90 90),Z926,Z926⟩,⟨Z2183,(R Z6362 u28 28),Z2183,Z2183⟩,⟨Z3528,Z7458,Z3528,Z3528⟩⟩,⟨⟨Z386,(R (R Z4905 u84 84) u90 90),Z386,Z386⟩,⟨Z1203,(R (R Z5483 u91 91) u115 115),Z1203,Z1203⟩,⟨(R u126 Z2390 126),Z6715,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3739,(R Z7734 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5050 u115 115) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5754 u48 48) u107 107),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6928,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5178 u84 84) u114 114) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1861 100),Z6018,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z3319,Z7156,Z3319,Z3319⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4311 u90 90) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),Z5237,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1936 38),(R Z6130 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3384,(R Z7251 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z285,(R (R Z4595 u48 48) u107 107),Z285,Z285⟩,⟨(R Z996 u28 28),(R (R Z5391 u90 90) u114 114),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6454 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3579,(R Z7527 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z458,(R Z4944 u90 90),Z458,Z458⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5544 u48 48),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2495,Z6804,Z2495,Z2495⟩,⟨Z3830,Z7792,Z3830,Z3830⟩⟩,⟨⟨Z651,(R (R Z5086 u84 84) u90 90),Z651,Z651⟩,⟨Z1659,(R (R (R Z5796 u48 48) u107 107) u114 114),Z1659,Z1659⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4347 u91 91) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5293 u48 48) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),(R Z6195 u28 28),(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,⟨Z3445,Z7294,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z316 7),Z4643,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1086,(R (R Z5422 u91 91) u107 107),Z1086,Z1086⟩,⟨Z2316,(R Z6554 u28 28),Z2316,Z2316⟩,⟨Z3644,Z7586,Z3644,Z3644⟩⟩,⟨⟨Z519,(R Z4978 u127 127),Z519,Z519⟩,⟨Z1475,(R Z5579 u115 115),Z1475,Z1475⟩,⟨Z2581,Z6887,Z2581,Z2581⟩,Z3873⟩,⟨⟨Z683,(R (R Z5114 u84 84) u127 127),Z683,Z683⟩,⟨Z1732,(R (R Z5827 u114 114) u127 127),Z1732,Z1732⟩,⟨(R u57 Z3030 57),Z7056,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4165 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,(R (R Z5325 u90 90) u91 91),Z883,Z883⟩,⟨Z2140,(R Z6310 u28 28),Z2140,Z2140⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4675 u114 114) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u118 118),(R (R Z5467 u91 91) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2347 u125 125),Z6642,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z586 76),(R Z5030 u114 114),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,(R Z5626 u114 114),Z1553,Z1553⟩,⟨Z2681,Z6915,Z2681,Z2681⟩,(R Z4050 u84 84)⟩,⟨⟨Z703,(R (R (R Z5158 u48 48) u84 84) u107 107),Z703,Z703⟩,⟨(R u100 Z1849 100),Z5954,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z3181 62),(R Z7085 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4215⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4463,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z943,(R Z5350 u90 90),Z943,Z943⟩,⟨Z2188,Z6374,Z2188,Z2188⟩,⟨Z3534,Z7489,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z396 1),(R Z4911 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R (R (R Z5489 u48 48) u91 91) u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2413,Z6734,Z2413,Z2413⟩,⟨Z3753,(R Z7743 u28 28),Z3753,Z3753⟩⟩,⟨⟨Z618,(R Z5063 u84 84),Z618,Z618⟩,⟨Z1614,(R Z5761 u48 48),Z1614,Z1614⟩,⟨(R u57 Z2941 57),(R Z6936 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4092⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5186 u84 84) u115 115) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1865 100),Z6042,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z3324,Z7174,Z3324,Z3324⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4319 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),(R Z5270 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u38 Z1943 38),Z6150,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4600 u107 107) u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1044,(R (R (R Z5397 u48 48) u90 90) u114 114),Z1044,Z1044⟩,⟨Z2280,Z6502,Z2280,Z2280⟩,⟨Z3594,Z7547,Z3594,Z3594⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4951 u90 90) u127 127),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5553 u107 107) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2504 u128 128),Z6816,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3839,Z7820,Z3839,Z3839⟩⟩,⟨⟨Z657,(R (R Z5092 u84 84) u91 91),Z657,Z657⟩,⟨(R u1 Z1674 1),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4364 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z5302 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2076 120),Z6214,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3452,Z7299,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4649 u48 48) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R (R Z5426 u91 91) u115 115),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z574 76),Z4989,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,Z5609,Z1487,Z1487⟩,⟨Z2586,(R Z6891 u28 28),Z2586,Z2586⟩,Z3877⟩,⟨⟨Z687,(R (R Z5120 u48 48) u84 84),Z687,Z687⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5838 u48 48) u114 114) u115 115),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u57 Z3034 57),Z7063,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4171 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4431,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5332 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2157,Z6326,Z2157,Z2157⟩,⟨Z3509,(R Z7359 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4691 u114 114) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5473 u91 91) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2358 62),Z6658,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3725,Z7698,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5036 u48 48) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1560,(R Z5636 u48 48),Z1560,Z1560⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4056⟩,⟨⟨(R u7 Z710 7),(R (R Z5165 u48 48) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1853 100),Z5974,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z3205 126),Z7090,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4560,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R (R Z5375 u48 48) u90 90),Z971,Z971⟩,⟨Z2195,Z6390,Z2195,Z2195⟩,⟨Z3548,Z7499,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4915 u84 84) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5497 u91 91) u114 114),Z1235,Z1235⟩,⟨Z2431,(R Z6754 u28 28),Z2431,Z2431⟩,⟨Z3775,(R Z7751 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z625,(R (R Z5067 u84 84) u114 114),Z625,Z625⟩,⟨Z1633,(R (R Z5768 u48 48) u114 114),Z1633,Z1633⟩,⟨(R u57 Z2945 57),Z6941,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4099 u114 114)⟩,⟨⟨(R u71 Z748 71),(R Z5198 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1869 100),Z6070,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z3339,Z7208,Z3339,Z3339⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27831 ok27831)
