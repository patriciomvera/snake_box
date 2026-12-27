import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s41829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 7010555471708161441828) (lf 57349)) (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8265096210403906191418) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 1130525565549002822) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 221195) (lf 10470121500) (lf 1071957878195994672) (lf 221195)) (node (lf 7449600047) (lf 954868679756480552) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 123158993305676) (lf 5436416017) (lf 5436416017)) (node (lf 958549) (lf 891813890416492552) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 918834388870463542) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 8265096202707324796972) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 1130488178260787212) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 909804095509184524) (lf 3260681) (lf 3260681))) (node (node (lf 156132597514252) (lf 15033171979) (lf 156132597514252) (lf 156132597514252)) (node (lf 1663171) (lf 1117021358502264884) (lf 1663171) (lf 1663171)) (node (lf 17248821457) (lf 1130507971080994852) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 999883785980035094) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335429) (lf 3506545) (lf 8191327236412815376420) (lf 1335429)) (node (lf 26940786663461) (lf 8634085118581622439964) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 5460866824533992112136) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835717) (lf 128652189450280) (lf 936853188446388286) (lf 112711552835717)) (node (lf 106114751766673) (lf 1053962166686400552) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 128657088397396) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144792) (lf 1044943974328483848) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10182981046450943836164) (lf 981886982408585274) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 136350985551916) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 954848888546983964) (lf 6375596059) (lf 6375596059)) (node (lf 13758963845) (lf 7527172402059630149686) (lf 13758963845) (lf 13758963845)) (node (lf 1908963) (lf 127554489901094) (lf 1908963) (lf 1908963)) (node (lf 3440961) (lf 122058139484182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 127555698212902) (lf 1409392645)) (node (lf 59926403964965) (lf 1053936877918584872) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738445) (lf 119859653066816) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 972852292208476168) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 954857688331354156) (lf 130857454469230) (lf 1187975)) (node (lf 12550824083) (lf 1116987273641361452) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 128657893703776) (lf 14564368533) (lf 14564368533)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 14564139157) (lf 13422878792) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372703) (lf 12482723892) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 137999849668630) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 7674584206371291693076) (lf 3440925) (lf 3440925))) (node (node (lf 1581213) (lf 954848888547082268) (lf 1581213) (lf 1581213)) (node (lf 15503777987) (lf 9150539923744552026166) (lf 15503777987) (lf 15503777987)) (node (lf 135805726957799) (lf 1130507971886301232) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 747682203357724698) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 819740903416971292) (lf 972874282441244714) (lf 319495)) (node (lf 846773498580074636) (lf 918834384642424872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 119860189937736) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 123154362794036) (lf 1044957172628963398) (lf 3288473613)) (node (lf 105015777091763) (lf 8265006130714777223212) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1130500272620437512) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 828747003226963980) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 1053958870366240852) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744825) (lf 1008918473160097844) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1044939577087213588) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 7379535384781250838556) (lf 6644129827) (lf 6644129827)) (node (lf 128106595147913) (lf 8265006138411358617658) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870067985174806694) (lf 114361558327376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 1044943975536443418) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548869) (lf 3359083) (lf 1044931881579446308) (lf 548869)) (node (lf 88858040197222780681601030) (lf 112160655638556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 116560715481146) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126029664987136202) (lf 1130522267282505802) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 1269899) (lf 100064886702120) (lf 7674737344151785357360) (lf 1269899)) (node (lf 12819226791) (lf 12885426216) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 128656551526476) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1053942375476805643) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8265123224305089069100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 792710508485935116) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 15436177510) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 7379535399074901999670) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 137999849701414) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 972867685371379734) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3424627) (lf 855775192826593318) (lf 1597575)) (node (lf 1333091880732508196) (lf 9150620974244193681436) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12249124497688531386380) (lf 7822338327135587500096) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449960551) (lf 7453115184498247565320) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 1138728) (lf 972886383511928902) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 15033172008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 1044949471886704648) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295474325) (lf 12483354682) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 918834384642424884) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 792714906532446228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 1044949472155140108) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 1116978477548240924) (lf 1302683) (lf 1302683)) (node (lf 1679493) (lf 9150485880549023481910) (lf 1679493) (lf 1679493)) (node (lf 1908901) (lf 16845832234) (lf 1908901) (lf 1908901)) (node (lf 3547567) (lf 127556100014102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 7674737338654227218470) (lf 10000343173)) (node (lf 59926403915789) (lf 102258474123304) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 7315529777) (lf 7674539163777948139528) (lf 7315529777) (lf 7315529777))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 7969903271426765963326) (lf 1302667)) (node (lf 1387172460461703188) (lf 7527091331768779194412) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967054535) (lf 136355146301546) (lf 14967054535) (lf 14967054535)) (node (lf 2056429) (lf 7969660049559096819724) (lf 2056429) (lf 2056429))) (node (node (lf 14564139145) (lf 981896874993221643) (lf 14564139145) (lf 14564139145)) (node (lf 864796144299327646) (lf 981890277923356724) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 138001460477974) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7674593213570546450452) (lf 3227941) (lf 3227941))) (node (node (lf 15101075613) (lf 10469408796) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852103) (lf 9150566945342316298294) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 1130517867491098672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 855768595756826650) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 900805696709787676) (lf 127556636950570) (lf 1630343)) (node (lf 1062952877763625100) (lf 1035927976698888232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040714443) (lf 126457259802696) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 792708304429465608) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 136348502523956) (lf 8781623067663315697738) (lf 5436219409)) (node (lf 105015642841255) (lf 7527172396562072010796) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297288) (lf 1130512367248523272) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3227907) (lf 7969687071156861091852) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 14227767307) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 1008922871206674484) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556818512) (lf 1130517866014703642) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391789) (lf 1044943975133790228) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 8633913981795782049820) (lf 12013854883) (lf 12013854883)) (node (lf 15638143177) (lf 105565599039546) (lf 15638143177) (lf 15638143177)) (node (lf 16712016073) (lf 15570763899) (lf 16712016073) (lf 16712016073)) (node (lf 3473755) (lf 747687700915863588) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 972878685588357156) (lf 548875)) (node (lf 100617059360931) (lf 9150539909450900865052) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 972891876976427088) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 112159514787880) (lf 1044946176036126768) (lf 42334217805837)) (node (lf 1450033) (lf 1053954470104891432) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8634058127770183745620) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 7674701293364533772296) (lf 16712130743) (lf 16712130743))) (node (node (lf 945853788618653843) (lf 12214951990) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1126004373065261234) (lf 119858310889516) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 855785093665898508) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 16644104312) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758963907) (lf 8264979114614571089974) (lf 13758963907) (lf 13758963907)) (node (lf 1925347) (lf 138001058676774) (lf 1925347) (lf 1925347)) (node (lf 3506491) (lf 118753161723926) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3424633) (lf 7969786164642314584102) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 136349911810076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 112163071557696) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 7305577260705321746440) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 819749699509993516) (lf 972888582535184458) (lf 647185)) (node (lf 3691421747) (lf 16643981352) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 1121531562716496056) (lf 1071984263790706696) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1252017190627065862) (lf 954868683179196480) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35738356211743) (lf 1035927976698888244) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956382669815962) (lf 1130507970007253012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 1071984264059142156) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 8265060179407863906358) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 65428391780423) (lf 138002668585002) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 972888576092618774) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 7969930279830390702118) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 116553870114856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 136352327729216) (lf 5302214727) (lf 5302214727)) (node (lf 202317522141232) (lf 828752500516749320) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1433735) (lf 100064886702132) (lf 8781587032269226901566) (lf 1433735)) (node (lf 34638307680295) (lf 100067101294636) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621060294) (lf 138004682154094) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105565) (lf 76968632696844) (lf 2105565) (lf 2105565))) (node (node (lf 50029725442067) (lf 1053954472319729740) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581121) (lf 12885426228) (lf 1581121) (lf 1581121)) (node (lf 1576312102422429726) (lf 138003205521430) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227943) (lf 127553281277972) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880251736208) (lf 7822239228152575868956) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1477229061658451976) (lf 9150593966940080570422) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 135805726941351) (lf 127555160989744) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 855785094605422618) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637963) (lf 999917870841004074) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 8486457149184428113996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056419) (lf 972852292208640008) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 425995) (lf 1071984268622544976) (lf 14026940557)) (node (lf 1107989974287311026) (lf 9150485875051465343020) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1777877) (lf 1130522262853320712) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 1044925282898968588) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 14630838362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 1035947767908483124) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 138004279803930) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 1044953870738587668) (lf 3522861) (lf 3522861))) (node (node (lf 29139809902627) (lf 8043645193033766928412) (lf 29139809902627) (lf 29139809902627)) (node (lf 128107132035209) (lf 109963645616186) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564976683) (lf 1130514569895690302) (lf 59930564976683) (lf 59930564976683)) (node (lf 3244383) (lf 7969741127546529169444) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 7969885242734605287460) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 8634058096983858167836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 126456320278586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 1071975466825269336) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136196747268) (lf 119856096297000) (lf 1044953872617635888) (lf 81000834017453136196747268)) (node (lf 35737416572945) (lf 1008922871206674472) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7453376393276635529224) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 918836587893719098) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126004372998078618) (lf 8634112148975479734316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765696389844702937114) (lf 936825696562053132) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 127555697999884) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 819740897712603164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1679555) (lf 7527136373262611120182) (lf 1679555) (lf 1679555)) (node (lf 15504007363) (lf 936839990213214246) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 127555160375318) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3539321) (lf 909828290939273254) (lf 1089541)) (node (lf 1417261) (lf 954857684640038952) (lf 1417261) (lf 1417261)) (node (lf 14832771277) (lf 116561118134336) (lf 14832771277) (lf 14832771277)) (node (lf 131407344877774) (lf 1044916486537379848) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 647199) (lf 918828887084204043) (lf 127557308973136) (lf 647199)) (node (lf 12550856883) (lf 918828887084269612) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650685304852) (lf 8634112177562782056544) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007707) (lf 6124985642184786214924) (lf 1007707) (lf 1007707))) (node (node (lf 1220745) (lf 1116998269764829248) (lf 1220745) (lf 1220745)) (node (lf 11732412989545260630046) (lf 900822184887795764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853149) (lf 1130525562193559572) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 7969687075554907602964) (lf 3277083) (lf 3277083))) (node (node (lf 15100797085) (lf 9150359765465805717532) (lf 15100797085) (lf 15100797085)) (node (lf 13490512067) (lf 8043735279319965663286) (lf 13490512067) (lf 13490512067)) (node (lf 13208400238163494748198) (lf 138004682096682) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 999917870841004054) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1351813) (lf 774704900767711243) (lf 1071984265803972646) (lf 1351813)) (node (lf 103915728511117) (lf 426024) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 8634031099575349706824) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1044925282630533128) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 116557292929076) (lf 1044946177512521798) (lf 1695919)) (node (lf 65425170161687) (lf 9150422824656682041388) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830153926) (lf 1130488177992351752) (lf 135254830153926) (lf 135254830153926)) (node (lf 1810621) (lf 127552744243212) (lf 1810621) (lf 1810621))) (node (node (lf 85232590831888008332066826) (lf 1008922873824018516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 21475369008) (lf 1008916274136809524) (lf 21475369008) (lf 21475369008)) (node (lf 15101321375) (lf 1130493676758532122) (lf 15101321375) (lf 15101321375)) (node (lf 3408169) (lf 891813891221798932) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 136351656640566) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266394278) (lf 104465953677374) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 999900282681540634) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13490069641) (lf 1053928084040663068) (lf 909828291610361904) (lf 13490069641)) (node (lf 4228243499) (lf 1035930175722176552) (lf 4228243499) (lf 4228243499)) (node (lf 44535388905489) (lf 8634058123372137234508) (lf 44535388905489) (lf 44535388905489)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 837769595577647158) (lf 1450129) (lf 1450129)) (node (lf 12953526455) (lf 8486421102795223040044) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 666609718516678668) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7969741114352389636108) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 1053965467436007520) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 792723702625468452) (lf 15101305049) (lf 15101305049)) (node (lf 3391797) (lf 84665214124054) (lf 3391797) (lf 3391797))) (node (node (lf 10773096719422698307588) (lf 105563585773596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979623499) (lf 8633995063081749282874) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 138004280098878) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408225) (lf 855774093314965540) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3359079) (lf 7305703376888051138596) (lf 90117)) (node (lf 56628540153895) (lf 109961632350236) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 8486457139288823463994) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224444023324234498250) (lf 138004280164422) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 352267) (lf 94567328481320) (lf 7305766433879904206896) (lf 352267)) (node (lf 11879702695) (lf 981890277923356712) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 8634112166567665778764) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 909828288926007304) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1130493675819008012) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 972854491231895564) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1728707) (lf 15704342580) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191888) (lf 936838890701586468) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359031) (lf 127553683800086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3539313) (lf 1071984265669754916) (lf 1597573)) (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8633977051981774651456) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 828739306377019400) (lf 1941677) (lf 1941677))) (node (node (lf 112711552966797) (lf 136348502523944) (lf 972881985465417790) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1117012562409111592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 136353669906516) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 7969903241739952013320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312403) (lf 981886979388424203) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 837769590141796404) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 137998641578004) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 8191246158425383026700) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 981870486713860124) (lf 4228112407) (lf 4228112407)) (node (lf 1745097) (lf 7822320307239519846454) (lf 1745097) (lf 1745097)) (node (lf 1941731) (lf 138004279902246) (lf 1941731) (lf 1941731)) (node (lf 3473729) (lf 15570763798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1071957877524906022) (lf 2483134469)) (node (lf 26941055082509) (lf 1116987273641295912) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 8634085138372831739968) (lf 15906480269) (lf 15906480269)) (node (lf 1076488969238724782) (lf 127552475807752) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 981879282806915083) (lf 7674737351848366751806) (lf 1302673)) (node (lf 837769598262853778) (lf 11543150636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803989) (lf 136354475212896) (lf 14832803989) (lf 14832803989)) (node (lf 1007725) (lf 7305577262904345001996) (lf 1007725) (lf 1007725))) (node (node (lf 1515657) (lf 13422362635) (lf 1515657) (lf 1515657)) (node (lf 105015911309487) (lf 900825483422728244) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 16844668950) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077))) (node (node (lf 1843357) (lf 1008892084880834588) (lf 1843357) (lf 1843357)) (node (lf 15503843527) (lf 116560447045686) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 1130512369932877872) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 837755296490422283) (lf 127555160375338) (lf 581639)) (node (lf 1062952877965025444) (lf 954863182198259752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040730831) (lf 8634085142770878251080) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 7674593206973476683784) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 123154631229492) (lf 1071984267951456326) (lf 5435957261)) (node (lf 101717107957927) (lf 8633941012189639344172) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 101164197568520) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 7010456379322219577356) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120407194837147) (lf 1117009264881107028) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575601) (lf 1053954470104891444) (lf 12953575601) (lf 12953575601)) (node (lf 53332690018385) (lf 1130507970409906202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 7674737328758622568468) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 7822257242551085383708) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 8486367067296275890234) (lf 14564335817) (lf 14564335817)) (node (lf 16712016103) (lf 138002669437008) (lf 16712016103) (lf 16712016103)) (node (lf 3359067) (lf 7969903251635556663322) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 855785095276511268) (lf 286727)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8265123232001670463546) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126030764498763978) (lf 1130525565817438282) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1663115) (lf 102263909990440) (lf 7969885249331675054128) (lf 1663115)) (node (lf 16040452263) (lf 13422362664) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 136353133035596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 127555697967112) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1053942377691824182) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 1130500272888872972) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 12684861595) (lf 1117021359777448042) (lf 12684861595) (lf 12684861595)) (node (lf 15235342531) (lf 7527109351664846848054) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 792724802137096230) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 792724797103849494) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3252619) (lf 972868784883056678) (lf 1204363)) (node (lf 1333091880732508168) (lf 126454307012636) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1495254455082893324) (lf 8265060184905422045248) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7449960527) (lf 7969624018563054534664) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980976582794) (lf 94561490010123) (lf 999907981276201030) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 15435874344) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 123159932829786) (lf 1728659) (lf 1728659)) (node (lf 1153058410315186392) (lf 8781587002582412951560) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408773) (lf 12482723851) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 954863182198259764) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 1130500273425743892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 8191327223218675843084) (lf 3227927) (lf 3227927))) (node (node (lf 1564831) (lf 10469310492) (lf 1564831) (lf 1564831)) (node (lf 1745029) (lf 109963377180726) (lf 1745029) (lf 1745029)) (node (lf 1941669) (lf 138001460477994) (lf 1941669) (lf 1941669)) (node (lf 3162439) (lf 936857579513495574) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 7969885243834116915238) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 105557411659816) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 202317522370640) (lf 7969687068957837836296) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1044946176975650878) (lf 1433739)) (node (lf 11363716796102272647188) (lf 7822239236948668891180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577667271) (lf 137999045009434) (lf 16577667271) (lf 16577667271)) (node (lf 2056413) (lf 8191020978444014092300) (lf 2056413) (lf 2056413))) (node (node (lf 118759605043336) (lf 981896878281670732) (lf 118759605043336) (lf 118759605043336)) (node (lf 864796144299262110) (lf 1008911876090232884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 138001997414422) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309861) (lf 1044926382947483668) (lf 3309861) (lf 3309861))) (node (node (lf 1581201) (lf 7084369465202851627036) (lf 1581201) (lf 1581201)) (node (lf 44535120453641) (lf 119858981978166) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 972874284387729456) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 936833390257455130) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 972888576092618794) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1053942375476805672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 9150639012831959007304) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 101164196904968) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 136348770959412) (lf 1071984268219891786) (lf 9731940489)) (node (lf 135802505322663) (lf 7822320301741961707564) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1130514566271811592) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1044919785340747788) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 14228217940) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559225) (lf 1117009263874179124) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 1130522264061280282) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 7969930269934786052116) (lf 3440941) (lf 3440941))) (node (node (lf 15235080355) (lf 9150422815860589019164) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 7822320309438543102010) (lf 14564270217) (lf 14564270217)) (node (lf 136355080093896) (lf 16846225592) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490139) (lf 828753601907441700) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 127555698196516) (lf 286739)) (node (lf 127005875298467) (lf 116558702215196) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 119859250413626) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 1130525566220091472) (lf 7315742765) (lf 7315742765))) (node (node (lf 80999653353768227677749252) (lf 116557292929064) (lf 7969930285327948841008) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1117004865827602472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 119860995244116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023655) (lf 7969849198544423469064) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 864793392096739386) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 8634085127377715462188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 1130512367516958732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 891813890684928012) (lf 3162383) (lf 3162383))) (node (node (lf 10537312397) (lf 16643981323) (lf 10537312397) (lf 10537312397)) (node (lf 14295834819) (lf 8633913996089433210934) (lf 14295834819) (lf 14295834819)) (node (lf 1859779) (lf 1130507971215212582) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 15569600534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1044931881713664038) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 94561490010152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738507) (lf 8265096213702441074752) (lf 14832738507) (lf 14832738507)) (node (lf 13503516619794991923246) (lf 7674512142180183867400) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 837764092583575563) (lf 127556906319946) (lf 253963)) (node (lf 3959857203) (lf 819749693805723692) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 9150639022727563657306) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058409375531192) (lf 666609712141336588) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1252030384766599174) (lf 981890281211904064) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 96111964126363120197550110) (lf 1053942375476805684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305051) (lf 1130514567077117972) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 972858889278242836) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8633995060882726027318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 138003205521450) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 127556905418774) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155205) (lf 112159246352395) (lf 1044949473899970598) (lf 1155205)) (node (lf 11068532859376786243596) (lf 119852807651368) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 8633995070778330677320) (lf 6375989323) (lf 6375989323)) (node (lf 202317387923504) (lf 7305649318299359805448) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1695879) (lf 102263909990452) (lf 8191327250706466537534) (lf 1695879)) (node (lf 34638307680279) (lf 7527109346167288709164) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060287918278) (lf 1130480481410842632) (lf 122060287918278) (lf 122060287918278)) (node (lf 2105533) (lf 855760899175268364) (lf 2105533) (lf 2105533))) (node (node (lf 50031738724379) (lf 13690830859) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 918844280247222324) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 138003608223766) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 7969786154746709934100) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 8043600157037493141532) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 123157516910646) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 138004279984176) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 891813891624452122) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892087766876188) (lf 127557845057578) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 918836583665713192) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8634031101774372962380) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 828759097586614280) (lf 2056403) (lf 2056403))) (node (node (lf 1187977) (lf 1138740) (lf 8781650096957661364312) (lf 1187977)) (node (lf 1107986675685277862) (lf 109962706092076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272265) (lf 1130525561388253192) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 747674506776330252) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539944263818) (lf 14630469643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559289) (lf 1053962166686400564) (lf 17248559289) (lf 17248559289)) (node (lf 15101321433) (lf 1130534358689366042) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 8781623037976501747732) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906121) (lf 7822338323837052616762) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076801067) (lf 1130517868430622782) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277151) (lf 1044926384021225508) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 7969903257133114802212) (lf 1106053)) (node (lf 1035927981061849222) (lf 9150566931048665137180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 128655343566906) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941739) (lf 1130534362850115672) (lf 1941739) (lf 1941739))) (node (node (lf 95118293082253) (lf 123154362794024) (lf 8781623053369664536624) (lf 95118293082253)) (node (lf 4362477609) (lf 1053958868151468072) (lf 4362477609) (lf 4362477609)) (node (lf 5704933443) (lf 123159530176596) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 7674737322161552801800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190509573) (lf 954865384644313146) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559227) (lf 126455380754476) (lf 12953559227) (lf 12953559227)) (node (lf 12765696388194831515674) (lf 1130517865075179532) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 7969849200743446724620) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 837755296490520604) (lf 1302559) (lf 1302559)) (node (lf 1745091) (lf 8265006136212335362102) (lf 1745091) (lf 1745091)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 108863999754262) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3187075) (lf 936849888703545382) (lf 872488965)) (node (lf 26941055131685) (lf 981879282806915112) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513101) (lf 8265123235300205346880) (lf 15906513101) (lf 15906513101)) (node (lf 131407344877742) (lf 101164196741128) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 647215) (lf 918828891312324652) (lf 1071971072872398928) (lf 647215)) (node (lf 12282388643) (lf 954857684640104492) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650886656020) (lf 9150621011627589025888) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 1007675) (lf 666609713483513868) (lf 1007675) (lf 1007675))) (node (node (lf 1515669) (lf 12886007872) (lf 1515669) (lf 1515669)) (node (lf 106115691405495) (lf 954865381221548084) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 138004279754772) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 1044919785877618708) (lf 3293467) (lf 3293467))) (node (node (lf 1581215) (lf 94568469331996) (lf 1581215) (lf 1581215)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777123) (lf 101166881873968) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195211) (lf 127557845057558) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 774704907143184412) (lf 101166881308714) (lf 1105927)) (node (lf 130304007577741) (lf 837769590141796392) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 116561655005256) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 747672307753074696) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 116553870114827) (lf 7969930297422576746566) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 102266124582956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 1130493675550572552) (lf 135254830104774) (lf 135254830104774)) (node (lf 1153058959399813308) (lf 6051225687487578062860) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 85232590957989897477251082) (lf 1008922874092453972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575613) (lf 1117002666804314164) (lf 12953575613) (lf 12953575613)) (node (lf 14967070927) (lf 1130494776270176282) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 936849887495585812) (lf 3457321) (lf 3457321))) (node (node (lf 3422871587) (lf 9150404801462079504412) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 7379562422871689527354) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 138001461477438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178841) (lf 127555698114586) (lf 3178841) (lf 3178841)))) (node (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 936849889374634032) (lf 900799099506311300)) (node (lf 7449468971) (lf 1053944574500093992) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 119860458373196) (lf 6510223437) (lf 6510223437)) (node (lf 1728691) (lf 7969786148149640167432) (lf 1728691) (lf 1728691))) (node (node (lf 1712273) (lf 864791188308672523) (lf 1712273) (lf 1712273)) (node (lf 136902151184567) (lf 8633995055385167888428) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777865) (lf 666609718919331852) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 1044926382410612748) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 1130500274499485732) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 101165404733462) (lf 3424565) (lf 3424565))) (node (node (lf 11611185315) (lf 7822320292945868685340) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 9150503897146556252218) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 1130534361105285182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440993) (lf 891802890870800420) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 7674638258362913259556) (lf 155653)) (node (lf 56628540137507) (lf 8633995046589074866204) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 8634031091878768312378) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764565946594) (lf 1130534361642156102) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 614411) (lf 9060122664) (lf 7969849220534656024624) (lf 614411)) (node (lf 12819243183) (lf 1053947873035026472) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 126457528238156) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 936849886690279432) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 1130494775330652172) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 127552744407052) (lf 3326217) (lf 3326217))) (node (node (lf 156132597465100) (lf 15436144742) (lf 156132597465100) (lf 156132597465100)) (node (lf 1859779) (lf 16643981364) (lf 1859779) (lf 1859779)) (node (lf 1859683) (lf 1130517866685792292) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 90162772344854) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3359091) (lf 792724797103882278) (lf 1204359)) (node (lf 26940786663433) (lf 123155772080156) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 9150485886046581620800) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 7010393326728413020168) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 1105960) (lf 127556101013566) (lf 6346382602072256233604)) (node (lf 105564995961004) (lf 14630469672) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185305) (lf 1044946173351772168) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14295408787) (lf 981886982677020730) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 864791188308672564) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1130488178797658132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 1044943974596919308) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 1008892084880736284) (lf 6375596055) (lf 6375596055)) (node (lf 1646725) (lf 8043681236124437119030) (lf 1646725) (lf 1646725)) (node (lf 1859749) (lf 1130534359494672422) (lf 1859749) (lf 1859749)) (node (lf 3506497) (lf 972881979022753814) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 7969849215037097885734) (lf 2483200005)) (node (lf 59926672416805) (lf 11543085096) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 9150593972437638709312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 693629112224530440) (lf 7449976913) (lf 7449976913))) (node (node (lf 1433745) (lf 1008900883859898412) (lf 7969885257028256448574) (lf 1433745)) (node (lf 29140480991253) (lf 7084369473998944649260) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679573217428) (lf 128658296356966) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 208915397509228) (lf 7453151215494289850380) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1777801) (lf 13422911560) (lf 1777801) (lf 1777801)) (node (lf 7084410014100092207262) (lf 918839882200645684) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 138000520839190) (lf 14832738461) (lf 14832738461)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 12953297041) (lf 1035913683047710748) (lf 12953297041) (lf 12953297041)) (node (lf 8486430125394151096454) (lf 8265123229802647207990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1130514568956166192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 7969741122048971030554) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 864776899690758172) (lf 114361557975082) (lf 1122439)) (node (lf 1062946280693858444) (lf 981884780365135912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 9150593976835685220424) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7969741112153366380552) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 126452897726516) (lf 1044949476315889738) (lf 3288473609)) (node (lf 105015777091751) (lf 9150449846254446313516) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 138001058430984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 14227767303) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 1117004865827602484) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 1130512368456482842) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 7969885233938512265236) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 8043618171436002656284) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 8633941019886220738618) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 118759604838488) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 8191327230915257237530) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 891813892295540772) (lf 155659)) (node (lf 88859811120685952419553286) (lf 8486457122796149047324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 8486484160886587736122) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941613) (lf 138004280197194) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 105557411561483) (lf 1044943977012838448) (lf 1155085)) (node (lf 16040583343) (lf 954875276826345512) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 8265123246295321624660) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 1071957875511640072) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 8634058105779951190060) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 101164466003980) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7674638245168773726220) (lf 3260685) (lf 3260685))) (node (node (lf 14832345243) (lf 15704342539) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 7822257256844736544822) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130500274633703462) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 101166210138134) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3375481) (lf 828759099599880230) (lf 1335435)) (node (lf 1333091880732491784) (lf 9150638988642703196188) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495254455284244492) (lf 8633995066380284166208) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 7449960495) (lf 1044912088490803208) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980775231620) (lf 94567328546860) (lf 127556637884486) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 1117021358502264872) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186360) (lf 8191327221019652587528) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 12483387450) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 981884780365135924) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029609626) (lf 101165002874900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 1044953870201716748) (lf 3277079) (lf 3277079))) (node (node (lf 1826975) (lf 6715389547731715719196) (lf 1826975) (lf 1826975)) (node (lf 954875284611940484) (lf 7822338321638029361206) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 129757943185572) (lf 138001997414442) (lf 129757943185572) (lf 129757943185572)) (node (lf 3211591) (lf 972886377069330454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1044943976341749798) (lf 1122437)) (node (lf 11068532859376786292772) (lf 109955995041832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6376005711) (lf 9150639008433912496192) (lf 6376005711) (lf 6376005711)) (node (lf 202317522370608) (lf 1044919785072312328) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1695883) (lf 11543085067) (lf 7969930293024530235454) (lf 1695883)) (node (lf 1387172460461588500) (lf 8264961094718503436332) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 137999850315814) (lf 14967005383) (lf 14967005383)) (node (lf 2056381) (lf 1044916486805815308) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 1008918475777507404) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1035933474257109044) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 138002265882646) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 855765297221943316) (lf 3162407) (lf 3162407))) (node (node (lf 1843345) (lf 7379517370382741323804) (lf 1843345) (lf 1843345)) (node (lf 48933166964745) (lf 8486511180285328752694) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 972874284790382640) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 972862187813290010) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926016521) (lf 954848892238331932) (lf 127556905418794) (lf 40134926016521)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 128656283091016) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 855758700152176648) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 425991) (lf 1044953874765119568) (lf 1187981)) (node (lf 855785096552530086) (lf 8265042159511796252716) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564368585) (lf 936823497538797576) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 7010501415318493364236) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 1008926172627337306) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559217) (lf 14227767348) (lf 12953559217) (lf 12953559217)) (node (lf 193520556769360) (lf 1130525562596212762) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457325) (lf 1044949472692011028) (lf 3457325) (lf 3457325))) (node (node (lf 1017911383462019235) (lf 102265050841116) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15638012041) (lf 8043681238323460374586) (lf 15638012041) (lf 15638012041)) (node (lf 1925227) (lf 138004682702958) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 7305658340891777351716) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 1071957877390688292) (lf 548883)) (node (lf 127005875364007) (lf 8265123215508996046876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 123157785346106) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 893005) (lf 138004280246352) (lf 893005) (lf 893005))) (node (node (lf 81000833945388945089052676) (lf 116553870016523) (lf 1044949474571059248) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 13690830888) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229187940496) (lf 8486511196778003169364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577781943) (lf 1044939576281907208) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 864793392365174842) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004373065261210) (lf 9150593961442522431532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844703002698) (lf 1130514566540247052) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 936849886958714892) (lf 3211535) (lf 3211535))) (node (node (lf 12684861581) (lf 16644137080) (lf 12684861581) (lf 12684861581)) (node (lf 1646787) (lf 102266795671606) (lf 1646787) (lf 1646787)) (node (lf 1859747) (lf 1130512369261789222) (lf 1859747) (lf 1859747)) (node (lf 3244351) (lf 101166881308694) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3473785) (lf 855785095410728998) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 819749693805658152) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480331) (lf 8634031095177303195712) (lf 15906480331) (lf 15906480331)) (node (lf 131407411994831) (lf 7969660047360073564168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253959) (lf 837764098019508268) (lf 972891881070067792) (lf 253959)) (node (lf 3557187603) (lf 864785690750517292) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650886656082) (lf 128657491050586) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2056315) (lf 5682263784414951669772) (lf 2056315) (lf 2056315))) (node (node (lf 1252030385236402182) (lf 1008911878707740736) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11732417495893935505438) (lf 12214255668) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853205) (lf 936830094608564244) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 127553281114132) (lf 3195163) (lf 3195163))) (node (node (lf 1302685) (lf 7822194192156302082076) (lf 1302685) (lf 1302685)) (node (lf 12027736546106405347334) (lf 9150503894947532996662) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400242012121219142) (lf 138003608223786) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 972891874627551254) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 85770966990876) (lf 8191327237512327004198) (lf 11074183301)) (node (lf 103915728511141) (lf 123151745187880) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 9150503904843137646664) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 7674584199774221926408) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 112155286732811) (lf 1044953873557159998) (lf 1433759)) (node (lf 34638307581975) (lf 8043618180232095678508) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830153938) (lf 1130484879457419272) (lf 135254830153938) (lf 135254830153938)) (node (lf 1941725) (lf 891789696731103244) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 981901276059746388) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369022) (lf 954873077803057204) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195727) (lf 16846225430) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 1044931880505704468) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 126456051843126) (lf 14564270279) (lf 14564270279)) (node (lf 135805189808295) (lf 1071953476190060592) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 936849887898239002) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152083120300038) (lf 1035913685262712860) (lf 855785096081817648) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 954865381221548072) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 9150539935839179931724) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 7010555456314998652936) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 837769590141796359) (lf 1071984269159415896) (lf 11879456905)) (node (lf 1107989974287311014) (lf 7822338316140471222316) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711950553) (lf 138004279656456) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 8043618171440365453450) (lf 14630871130) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559281) (lf 1117012562409111604) (lf 17248559281) (lf 17248559281)) (node (lf 15101321425) (lf 1130494776941264932) (lf 15101321425) (lf 15101321425)) (node (lf 3244337) (lf 1044957169273520148) (lf 3244337) (lf 3244337))) (node (node (lf 29139809902597) (lf 8633941003393546321948) (lf 29139809902597) (lf 29139809902597)) (node (lf 8560262142083443769480) (lf 8043699252721969889338) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 792723697592254500) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1044946175230820388) (lf 1138821)) (node (lf 1035927981531652230) (lf 119857237147676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 136351925076026) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 1130534363252768862) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 123154631229480) (lf 1071984266475061296) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 14227767336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 8634112170965712289876) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 7969885227341442498568) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801187861) (lf 954865381221548043) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 9150638997438796218412) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 1130525561656688652) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 864776894657396764) (lf 2080595991) (lf 2080595991)) (node (lf 14295867593) (lf 8486367065097252634678) (lf 14295867593) (lf 14295867593)) (node (lf 15772442819) (lf 1130522264866586662) (lf 15772442819) (lf 15772442819)) (node (lf 3375425) (lf 114361557975062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 972878685722574886) (lf 1409359877)) (node (lf 26941055131661) (lf 1008900880973791272) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 8634058116775067467840) (lf 14027432077) (lf 14027432077)) (node (lf 1076488969238724782) (lf 891787497707847688) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 954857688062918700) (lf 999917876880851032) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1008900880973856812) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 126458870415456) (lf 14295916693) (lf 14295916693)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427))) (node (node (lf 1777813) (lf 12885426187) (lf 1777813) (lf 1777813)) (node (lf 106115691405487) (lf 981886979388424244) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 1130534358286712852) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8781343814799604269076) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 819740897712701468) (lf 1843359) (lf 1843359)) (node (lf 127007486189767) (lf 8486457137089800208438) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643271) (lf 101166881923120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244363) (lf 738675004102967322) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 85765396856843) (lf 855780690384781354) (lf 73735)) (node (lf 103915460010125) (lf 864791188308672552) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 6494001586253917896712) (lf 1007699) (lf 1007699))) (node (node (lf 1187857) (lf 119852807651339) (lf 1044949476047454278) (lf 1187857)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1130494775062216712) (lf 1777753) (lf 1777753)) (node (lf 17249018081) (lf 693631311247785996) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 13422362676) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 137999044395034) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 972878684514615316) (lf 3522857) (lf 3522857))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 7822284280641524072506) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 138001998348358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227993) (lf 7969849208440028119066) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138699) (lf 1116978478823964700) (lf 972878686393663536) (lf 1138699)) (node (lf 4228243495) (lf 1116994970222805032) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 8634085144969901506636) (lf 6510223433) (lf 6510223433)) (node (lf 1126035161941164210) (lf 1044931879700398088) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14027202705) (lf 918834384642424839) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 2040025) (lf 1130484879725854732) (lf 2040025) (lf 2040025)) (node (lf 3211529) (lf 101164465340428) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 15033171975) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570617411) (lf 15033172020) (lf 5570617411) (lf 5570617411)) (node (lf 15101272273) (lf 101166076616740) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 855768595756695574) (lf 3473717) (lf 3473717))) (node (node (lf 11611185285) (lf 8265042150715703230492) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 112162668904506) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1130514570432561222) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490145) (lf 127554355019812) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 7969786163542802956324) (lf 286725)) (node (lf 56628540203047) (lf 9150503880653881835548) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 9150539925943575281722) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764565946570) (lf 1130517869235929162) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1155211) (lf 9328558120) (lf 1044939578966261808) (lf 1155211)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 9150639015030982262860) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 972878683709308936) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1008906381149601846) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 116559775957036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 137998104870924) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 10537361557) (lf 15435874315) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 7084387493895012302902) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1130534359360454692) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 891802890870751254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3391859) (lf 101166210170918) (lf 1335431)) (node (lf 26940786647049) (lf 8634112140179386712092) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495254455284244554) (lf 109964048269376) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 327691) (lf 936857586492899398) (lf 7526974222789667537028)) (node (lf 97318457409680) (lf 1053965465221333032) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 8634085152666482901082) (lf 1794259) (lf 1794259)) (node (lf 141303956185273) (lf 7969930263337716285448) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 1053944576715079738) (lf 10537312389) (lf 10537312389)) (node (lf 864795044787617948) (lf 900819985864507444) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 120410684874907) (lf 137998641741844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 7969903243938975268876) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 1053928081825529884) (lf 6375858207) (lf 6375858207)) (node (lf 1745101) (lf 8265042165009354391606) (lf 1745101) (lf 1745101)) (node (lf 1941737) (lf 138000520839210) (lf 1941737) (lf 1941737)) (node (lf 3522881) (lf 999903577189629974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 1044939578295173158) (lf 9463472261)) (node (lf 59926672416781) (lf 100059182432296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 7305604282303086018568) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695889) (lf 1053936877918584843) (lf 1044943977952362558) (lf 1695889)) (node (lf 1387172460461703204) (lf 7379517379178834346028) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564352199) (lf 136354877866086) (lf 14564352199) (lf 14564352199)) (node (lf 2105595) (lf 7674512144379207122956) (lf 2105595) (lf 2105595))) (node (node (lf 1777849) (lf 954875276826345483) (lf 1777849) (lf 1777849)) (node (lf 864796144299327662) (lf 954868679756480564) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8265136760400524181660) (lf 16845832214) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195173) (lf 7305658332095684329492) (lf 3195173) (lf 3195173))) (node (node (lf 15100780689) (lf 1116978477548339228) (lf 15100780689) (lf 15100780689)) (node (lf 1646665) (lf 8634058111277509328950) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 936845487771353136) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 792718200034115610) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 15570763818) (lf 1368199)) (node (lf 1062952877965025420) (lf 1008906378532012072) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972619) (lf 123158724870216) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 1044926382142177288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957257) (lf 128652189450292) (lf 8191327257303536304202) (lf 5435957257)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346960968) (lf 1130507969201946632) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3195139) (lf 7674539165976971395084) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 14228185172) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248559295) (lf 13690830900) (lf 17248559295) (lf 17248559295)) (node (lf 193520556818520) (lf 1130514567479771162) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309867) (lf 8191246162823429537812) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 8264979100320919928860) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 9150449853951027707962) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440987) (lf 1044953871141240858) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 936849888569327652) (lf 286731)) (node (lf 88859811120685952352403462) (lf 8634031075386093895708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 893035) (lf 1130534361910591562) (lf 893035) (lf 893035))) (node (node (lf 24740152582149) (lf 109960491499560) (lf 7969903263730184568880) (lf 24740152582149)) (node (lf 1071961176731410598) (lf 1008918473160097832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 941365585509941392) (lf 8486484175180238897236) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 7305766411889671651336) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 12214255627) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 138001058463756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 1044931879968833548) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 15704612970) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8043618185729653817398) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 101166210834470) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 891803990382395414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7305703377987562766374) (lf 1597579)) (node (lf 58827831877675) (lf 128653330300956) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432139) (lf 9150503900445091135552) (lf 14027432139) (lf 14027432139)) (node (lf 7449927759) (lf 828743704423596040) (lf 7449927759) (lf 7449927759))) (node (node (lf 253969) (lf 819749693805658123) (lf 936859785516154954) (lf 253969)) (node (lf 1466419) (lf 15704342568) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315055288) (lf 1044953869933281288) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256632915856606773254) (lf 918839886428602432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244511) (lf 1008906378532012084) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224362949183415074970) (lf 138001058529300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 8781623033578455236620) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8043699250522946633782) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 138002265882666) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 127556636950550) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 9060024331) (lf 7969903258232626429990) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 112155286732840) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449747535) (lf 128655746220096) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260282928) (lf 738665108498317320) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302663) (lf 11543863340) (lf 1044949475510583358) (lf 1302663)) (node (lf 1499191) (lf 8633895976193365557292) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 138002266234954) (lf 16577716423) (lf 16577716423)) (node (lf 2105581) (lf 8781316788803793485836) (lf 2105581) (lf 2105581))) (node (node (lf 50029859676187) (lf 1053954470104891403) (lf 50029859676187) (lf 50029859676187)) (node (lf 860289795624386718) (lf 1116998268757737524) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1576312652513787934) (lf 138002668584982) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211559) (lf 972858889278406676) (lf 3211559) (lf 3211559))) (node (node (lf 1843393) (lf 7527091322972686172188) (lf 1843393) (lf 1843393)) (node (lf 48933703852041) (lf 8634085132875273601078) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941383) (lf 1130525564072607792) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 7969786158045244817434) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740061023700435124228) (lf 1008892084880637959) (lf 972891874627551274) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 12214255656) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 136352864600136) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 891787497708011528) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1105972) (lf 8781623070961850581072) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8633977040986658373676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1130517864806744072) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7674584201973245181964) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 1053962168901124186) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526449) (lf 1008926169741606964) (lf 12953526449) (lf 12953526449)) (node (lf 15101321437) (lf 127553684594714) (lf 15101321437) (lf 15101321437)) (node (lf 3506477) (lf 8191327227616722354196) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 7379562406379015110684) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 8265042167208377647162) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030211084331) (lf 1130512370872401982) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162463) (lf 7674593222366639472676) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 7674737337554715590692) (lf 548899)) (node (lf 819750800901554310) (lf 8486484144393913319452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8634112156672061128762) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 1130534362313244752) (lf 892973) (lf 892973))) (node (node (lf 81000834017446539126980612) (lf 116557561364520) (lf 8191327243009885143088) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 981901273039798312) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 8781505937789120135176) (lf 2023607) (lf 2023607))) (node (node (lf 46732801122323) (lf 918836583665713163) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126003273486450842) (lf 123156845821996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696389844703002650) (lf 936825696159399948) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 972878683977744396) (lf 3244303) (lf 3244303))) (node (node (lf 14832345229) (lf 85765396955164) (lf 14832345229) (lf 14832345229)) (node (lf 14295867587) (lf 7379562420672666271798) (lf 14295867587) (lf 14295867587)) (node (lf 15772475619) (lf 1130514568285077542) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 972874282441244694) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 837764092583575592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 9150539929242110165056) (lf 13758980237) (lf 13758980237)) (node (lf 131407411994799) (lf 8191020976244990836744) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 864785695783780396) (lf 999913478834339920) (lf 385055)) (node (lf 3959873587) (lf 900814488306352172) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 136354072559706) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723))) (node (node (lf 10256632915856606773254) (lf 1053947875249963072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893667069982) (lf 864793387331960884) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 1130517865612050452) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 7674539170375017906196) (lf 3244315) (lf 3244315))) (node (node (lf 12953313437) (lf 8633850931400998748188) (lf 12953313437) (lf 12953313437)) (node (lf 12027736546106338197510) (lf 112162400469046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 16846225450) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 127557308121110) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1220741) (lf 85771235426332) (lf 1044953871946547238) (lf 1220741)) (node (lf 97318390243469) (lf 126450682724392) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 112163608428616) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 7969732104954111623176) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 112159514787892) (lf 8781623061066245931070) (lf 1695903)) (node (lf 65425170161703) (lf 8633913990591875072044) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254427451590) (lf 137997836271624) (lf 135254427451590) (lf 135254427451590)) (node (lf 1941693) (lf 972854491231731724) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 981901276328181844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 981894675969933364) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 138004682096662) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 855785094202769428) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 8486322014807327686684) (lf 2885984291) (lf 2885984291)) (node (lf 15638012103) (lf 128655075131446) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 1130534360165761072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490133) (lf 972878684917268506) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 1053928081825431563) (lf 891813893100847152) (lf 13490004101)) (node (lf 3154468903) (lf 981886979388424232) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 116561923440716) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 7305703361494888349704) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 837769590141796363) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 8265060173910305767468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843417) (lf 1130534357481406472) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 1053965465221333003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545776) (lf 14630469684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 137999715483684) (lf 17248821471) (lf 17248821471)) (node (lf 3375413) (lf 1071984264596013076) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 9150449837458353291292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 8265060181606887161914) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342687) (lf 101166075953188) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7969930278730879074340) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8486511165991677591580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 7822320312737077985344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 138004683096174) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 126452897726504) (lf 891817192172601406) (lf 95118293049477)) (node (lf 106114751783085) (lf 1008926169741606952) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 126458065109076) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 8191246156226359771144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122309) (lf 954865384912748602) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685107357) (lf 128654404042796) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350171) (lf 127552745070604) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 7674737324360576057356) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 900805692213231644) (lf 4228112411) (lf 4228112411)) (node (lf 1679561) (lf 105565330604086) (lf 1679561) (lf 1679561)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3408193) (lf 118759604551702) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 999900283486847014) (lf 2483101701)) (node (lf 24741897609229) (lf 1035922479140667432) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 9150566950839874437184) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344681134) (lf 936823494652641288) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1187979) (lf 954857684640038923) (lf 127557845844056) (lf 1187979)) (node (lf 12550824099) (lf 1053936877918650412) (lf 12550824099) (lf 12550824099)) (node (lf 14832836821) (lf 9150639026026098540640) (lf 14832836821) (lf 14832836821)) (node (lf 2056411) (lf 828743704692031500) (lf 2056411) (lf 2056411))) (node (node (lf 12416360585) (lf 12886040640) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405471) (lf 1008908577555300404) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304989) (lf 137999044263958) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 7305649324896429572116) (lf 3391773) (lf 3391773))) (node (node (lf 1286289) (lf 837755296490618908) (lf 1286289) (lf 1286289)) (node (lf 15503794375) (lf 8634031089679745056822) (lf 15503794375) (lf 15503794375)) (node (lf 128108608643239) (lf 138001058758704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 6493992588950267789338) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 85771235524636) (lf 891809487940616234) (lf 188423)) (node (lf 130303739076749) (lf 900819985864507432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 8634058121173113978952) (lf 14027448519) (lf 14027448519)) (node (lf 1007667) (lf 828753600028393480) (lf 1007667) (lf 1007667))) (node (node (lf 1140957193) (lf 119856096297012) (lf 1044953874094030918) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 7822284272944942678060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 137997836435464) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 6493947545257412608012) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 1053958868151468043) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575609) (lf 954875276826345524) (lf 12953575609) (lf 12953575609)) (node (lf 1008928926708908190) (lf 1130500273828397082) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 7969849205141493235732) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 7084387479601361141788) (lf 3422904355) (lf 3422904355)) (node (lf 128107668906183) (lf 8043645209526441345082) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 138002266783818) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 8191210137324945391642) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106507) (lf 10469212171) (lf 127555698294832) (lf 106507)) (node (lf 7449468967) (lf 12482723880) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 9150593979034708475980) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 855785093397463048) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 918834384642424843) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 112161729380396) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 137998104707084) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 855760899175432204) (lf 3227913) (lf 3227913))) (node (node (lf 156132597514260) (lf 15033491552) (lf 156132597514260) (lf 156132597514260)) (node (lf 1630403) (lf 15435874356) (lf 1630403) (lf 1630403)) (node (lf 17248821465) (lf 138001058660388) (lf 17248821465) (lf 17248821465)) (node (lf 3506485) (lf 972862187813158934) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 8486403079600620503068) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 8043735281518988918842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245347) (lf 1130517868967493702) (lf 131407546245347) (lf 131407546245347)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p41829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354a8fcc00907651dce2f2807a801709d435f86bd053a46943b9800b00be018c3728d431a961d7c8af82330bea35328fac081010635728f1c289010e019c1a486cd0d921b0413181ab06960d3c1a882e501da036c8f291e323ea36a46a38dbf1ac209ec0ce8081088e021c02f91a501d203946f18ce5008e10f405451f79abe06746a251f59b7e47d46bf51a1810e064c8d051f5847636a28f5c83b0e4d478e14486c1069e0b948f5804723c5471602f91c4a3e701bc8f8c0bd2347468c37d51ef8512019c8f6c2e5042d1ce64098738a3d71b343648289010e098c360834b01da070405251e39afe36fc1138ce4a3bf1af455751b58d8208bc53f4d3d8d820d74172834686930d248e88dd6869334f41a486cd0d9246c61488262a33309c403086c1017a469438b83510dd60d1c3a882cf041134f60d58d3ca32346d43a64d3da3be0d2412b8dd723c633dc8d88d3d044a46446d24d3da3be47946b991b1059e478c67b805d1a7a1b943938d57233247a60ce812e9a7b46c48ef834904ae375c8f18cf701ca01746dc826f04721b0433a86690df61dcc037829d007a0d4469e834b0276479e14482f2a3cb06248e651b18d8246c41a351e3828637b28f0c83b0e99477e1a491d123b5477641e8734a3b71b343648266a3b320ec3d551d7817a1c5c8eac6eb0f5e0ec28e9c83d0e2947460d586c1050a473e1b1834a86930d246f651cd8d821afc8e5c08902e5233e33a866900ce0bcc46743498692472636081ab238f0d7c1a551c5820a470e05e871723831bac3958130a37706bc8cb43498d820d246c3c35f068d0d266dc8349050a375c11d8d87047a34841448da503b209b406a82cf1aae01440ff8031232e35cc0ce81052376470409f8cf6a383018411291bf825e08248dec72d10261d4a8ddcd73020a06740308d3d028633dc01e822501ca46e6097806f236f1c9c8dac83b0df51c8641e8720a36710841ff51b186be37b28d7c4310835466607f81052331451e0459146a35b1bbc3aa51aba2be136a8d4c14319ed202e421880aa34f1d5405e86ef0e3502d605b80b50b6b076410443498692233c2da51a5853a02f43b991a390761c4a8d0c04f0149467e35f86bd08ae114c587ce0522be383a467c6c1019e03441a745b58692233c8cf8289050a36946eb8a45044a387c67b8ded009a01ec0a485b5161d467e1a486c103560d3a467c6c1103b030c40dc0c5069d1be6033828907e7078c10b434987e61b1c334834905fa1ab21a4c3f306921aa46f643f39c3e0fcc59046f58c9a1bce37a881c87e70d241f986bd163e183c57984f7162e11f4325881b0de620c488343f38d7a2c7c26e83f30bca33dc58d8a450c1e1a1c2c3869b105a20c437c86f31006206c2db82250c990d261a488cea33b008c01a81fea337013489048cf919e2c828ccd1971ae52c3e58785e9164120fe41f86c4961f1b1c35f86bd0cd21aac1cf8395163a2c3c4658afd083a0fe470751978d821afc668c08902ed233e70f85b599a21af43398669163e233c57985e51636161c343869d105a1be440185b5232b0ebc26b48cf8d7e2c443608adb119e386c365867309c62c1c2629173024a05d44dd81531ae5464e2358582a3230b946f643498d8e19a417e86ae868f0d2406a8346a31f035c1a5518d8d2e0be415d82f0a3170c243c486f9105a1a728b8d1710f1146260f481eb0cf91bde37b8836a30f1a1c34d518582a605fa8c1c82f0ef3210c3bc518190621bcc3d08352a2eb1b142b49175108145fe0f38036a2fb1be43ce8354a2f71e743c1c84d0f0545e61019050a2ef1f448bac8430ff145ce24f84f10a8604a4262477b8ef60d5437987a0a2e321343bb516f8592452636291490ef545b6158820305b520a641486668fa720cc3e947e3909a1f8a18ac6c1062945ae3a0916990661dea8b3c3230db545962b28495906220cc3fd448b8916031c24a5163803e00cc1d6516183ca4572894c3872251457e0458465070e107a18bc6c1063a0c5a8aec6c1062d456e06180c70abd456634786b0a2af0c8436d4ea187923a828aac0690d260f12000c009000a000422583c9076204c48a9c7b122a3204c396514f878a171e2de85c70cf945360d6855ea29703340698036a29320cc42241e783ca079c33e44d38d26134c03484650789451e233841ea28b1a3c355514388de036a8a0c53d088944fe335867709a91fbe41d87eea27b030406781d097cf2b9418e8be687e301941f8807aa27715d489cc461092544de155913581aa0742899c6bd0d82306a898c06507da01ea897c0f906de0aaa896c4830f5620ec3e3512b850e1902894c08b08ca105a2c0c66909a9136626c866d09a515ee2c0857b0db5449e675851119e5449626a84d30d26448a88ec08b07024472891c45f00d20f4c1bf83c4a243019407b83e700f5447e0d6857508c2157a88ec42f08ba105a88dc6c506a62104421879ea233151436d51178d720fe430891158a2a444e36287e32223213441f510f8d721864126910d8d8a1db440f8846a21714f436d44898d720fe428d4485890a122406d5109821e05c2883c67f09ca1a8234fc67f0d121a7a882c4a3094a00da881c67f0d3e196c16351018c2e0a5c32950ff8d760adc1958306a1fb185421350fb852e185c12650f9840608a234dc67f0d3543de23b847d18fd) (q (ReplayFast.packedGroup 6 0x1ad4364924f06520bdc13380f9252f0dbc95b4d7b8352465c00f803123ca19d4334823903fe340c6bd91d101f20bc417b82f905060a8a8efcd2523be1af40f781a923ca4a545c181f3163d4a5636686c904d11e2e421878aa48b0a241a54d25a3be491469292951abe4a5c66c82271ab216a46b85297827e358294ad297252a4a5c0b986750cd24a9295cc0f905551c463e6879b0e214a5e94b92451a4a05046b05297a52e19a43608673050a0d2c0d984d4a52f03e495b92968e1f1d9c3fa870ea56b356494ec0ef04ae0a8a922c173059e477c0898d6105f2050c0a38d3f19b235ac02f803d253a358c94b81a3248a1c9c41d86fb256a357c07c92b785060aaa95ac0e51ae201c41e783cd1ad235942e49122a53b0b948e8929ca567021c077825724594ac68e88d5ea55f20c43d0529d9ab608946af529b8506085a697c69d19971b14417884310811e263be875b903e1d6a0b9cccb0f124a7c94e86cd0d9205cc69281a923ca33f4697836f1a564a6c69341738d7a1e244c7929f253a1afc3608173255d4a6e133823d25354abe3c48ccb253e4a746b086cb0d7a19cc0e08a2f028e2e0c26292ad823a3282955c6690ce6051c26a52438cd219cc26d51a3817a468c0384ccb8d7e1b046658089020e061c0ba4ccb8f124a7c94e8d3f0226358417f86bd17ae332c89987890d7a0adc16c8b831992490c16452a98c7e355a37bc6f70fad0fce14183f2892b12542b34789a2661af43c48bd6a37706ac8e891bb23ca00c400f91db03fd462e2f185d88dd71bac6c647e590861f923c4c2b70d6a1af43c48cc90cfe1a248c54789856e1af45c186830d7a4aa462791df0d6a1b041848789109a1ddc17f8ddb1ac206bc1a78289050a2e0c6c88dbf04420b1a954d1df0d6a4aac15b92a8a5571af48ef86b516660acc954c3090f3b1e24426879d254f0a6c1a9517da2fa1e220b9c1a9038205ca952c2f905e120c64198830a5471c6c05e47d190861f42950c68305660b2294fc351247f48fc899529d8d7a1b0491f8be4a5371af458f529980c216d46ae52979ab6358c33a86690d7a1b0469f82f705aa48fc5c9529586ba358291fc6bd247e0cac6275293846e1d8c41587512523486c947c5af0c714a3615982c6a51737c422a8dfaa51306bc1a7528783524792942c0890d7e1b0401d803d1a2234c4083818f02e9468607691a0a5071af4146928188c618fa6bbcd77148949fe33f82b3231535fe6ae85f51acd35de148927f0ee60d246bb8d91044208946bf8ce51bd603cc1f89216a4ff35dc33a86690d820a340d5834f24fe0bca893d12719b149fe14686bd0c7619a433985d324fb136c93dc6bd08de18fa93cc46301b549de13782711b1149d6237855ea4e7115c2299256a4d70a348e3c6bd0c7d35de6bb82910dd60a3435e926b238d49c60f181fea38f1b048e3524f8d06493a937c6c105fe0bf41a3526d8d7a18ea935c0d70c7d49a6223863ea49f0acc9275245825e04140808d248ebf20ec3af4d778d82291456d82211aee2b441a382b705fe2c84561867f0d1249126bbc2f905362b9a681cd771a06341a933c57109ad499635f86bd1b5e457c6d651998d7a07648cc91b5155d498e0ec85b3041d498690085b4a4bf20ac3a85253825e350a925c0e501c2334a6bbc243047a35da37fc82b0dfd48f6030822524791bae3b9924b24a60d2435f8d410dd606946cf911f0c8e366a925c0831b111bae3b98d4100be0d2492c8275017a1c5c375872b2496497602f8130a4b717d46cb52598d7e1af422a845924af365c8af8d94a4ab017c904525381ca050c66e524b81fe0414925525181d202f2927c2c722e20c22926c84d0f11492e8dd8d5aa4931afc35e808b22be106c68984311bfd491e3419245858e490e8c1869ca483050c66f4d038476340a91fc6bd17ad48f601e806ea4771b0433a866903564724179834ea473365c2d98dfca46f20f43845235859e16d2919c6bf0d7a356c6b385b322be3592888c6670d8a444441252318c5232d2917c0f1245b0144052522b907a1d82900d2010ea148a6030921aa44f1c4c41d8706a44b021c02380a4a3f31b0460c51af8d9a1b2c023804903311d3622e91ae8de3115422c8dfc8ddf1ed405e86f10e391b963a687550dca1bbc37d87b323f1488e38b80bca443191c6d851f9a3f201ca90fc82b0f5d487613a86471b3637fc90d84590eaa1bbc3d983b4a437076410551af810e1afc35e91aea4330dec1db52138d820b3c1a3835f1b7d483e35f86bd08aa11648f1cdc522be370a005c083047a03840054d0fa2be38023b9d1e31b52483c1a4877323c6476c14486c103560d2c1a782cf2426343a90ac06f000a04ba1f8c04b07e1484e6a3806724260674082805f01c208f413d8083242a486406d84472411486607d92178c8e378a90ac6bd011623242fa8ddea4273584908c1c12399483e8f18dbea3db022c22e80daa3c70a248e447738512019c8f181e323da06ac3b9520da40a02f2905c82b0e554816395920190561c5a3b9c28901da478c0f18051010e019c1a486c1069e036c16791e523ea08649008d611b7e37ac13a844700ce17243b98d4700be041490280e5241302f438b92078dd61cac09b52058ce619a4901846109b5480e3238ceea403351c0ce8d60a3ff191c6a751fd8c8e35a28fdc19d0342) (ReplayFast.packedGroup 6 0x2c0d68db51a8604142c080b1033601742a891c10fe116060d686690ce6135496e80d70016037c07392490b02381c1ed8dfc8b034b740d686730a2238042c0800b01ce06b470980d707b7030c1ed52ff8afa124a974cd1d0e9a384a6b6d31b1c15002e00581a901ae035435f86bd25ba35b46b2915f25fa4c8a6b6d2dd0352002c8fa819b01ae035402e92e9035606b499c92ff017a1c5438c883d10261cd43b087bb0fe64d2c97e86bd0d7e4d2c8af8d6d26924d14082815d060a4d3647d8df0a693355c9a48dfa9adb35b4932534b9a9636b46f79349820a4d1e182815ca68b35246a692f9263d4d0e35f86c126570c14609471d8e3a02f2974d2dd0352002c8fa819b01ae035406780c900ba1afc35e81ab035a4ccc99c933125fe02f438c88130f2e4c2c974915f267e4d0418286b5260e382c667850f22664cac19c5307860a1af43609306a683354c2888d4ca67f38742888b0ea5d34cc418286bf0d7a38042888dfd0672107c16792e8a67b355c22a8d4ca67736b497e9334a6734ce413c827b1bde4bf46fd53399b5636b497e92faa66f20ac3959328a66b499422a8db8a65f4bec99752ff81ae035435f86bd238e467c70092ff25692c3e35f86bd161d4cce35f86bd1bde37dc8af85111be14cc693285111b694cbe6d5827b1bf54cb6210841aa65717bc2f982d2a65301740985327818603541535325843a0a8c167835106654c8e0d493219af635fc6b9531f8bea10126b6cd6d1b694bee13c92faa63b10bc20d531b8a924c661d79242a62f0b3c10b53159a7a379a983c5f518354bf635e92fca5f309e41828015002e05741fe8236a5d300d410b52dd875e4b5e3348673035a136a16cc6ef07690b4e16c82d322214ad68af8e0aa5570a5414b8a888de31bc470284511c1d4aa638980bca5334c041398daaa37f47d46ae81d91ab146ae6e985c31b85469e8d3827f0502364a8d3cda504fa37ea687cd0f1c1535b6288855085af1afc35a86bd0d820c1460983391836144428785f30bde365c66782d185ae0b448884c3d8bea303a005c00b187a350a6acd1a7041530f600580d701aa1af4954800b035a354c0d48d3f0d7e1af497c8d4d0a2223ee2fa8cb4801719d433491ab2556002c19482f71ada0b5447d8c3d1ab135b68d592ab00160b5433a866906520bdc47d8d591ada06b43608db5060a296a6b6c05d04fa0b5447d80e52616356404081a903364c54968845b25d1356613e81a903364a643a8882b0f2a0cda47dc2d504fa06a40cd80d700ba089411191bf1ada35846af8d5906de4b7447d92d71ab948b61828b94a37f089416a8c3da62a0c146d38da906de2e7a005d1ab2632002c1128ddb1b820dbc95a400b83524c646b191ab01aa06b498b92ab237e376c0058c3d261637ea6c0c0d50c7d30f60d48d63260e017435f86bd04fe360410587550fea1ecc98d8df10a2230f48d2c5f51b55360635f86bd0b6637bc8af8df10a222a0a005c1a91ac602040cd80c3019201740db836f25be0394138930b1bf6116c8d282391b56002c11d8d11245a3602955c1ad25554ad606180d505563702955d2b526324aac6ed531b81ae032435f86bd22be107c6f7837908ae0eda413c843104e199a8dfd307020a066c02e91bf01ae035435e827f0c7e37ea98cc0d524754c5e91d8df6a56b0d448d586750cd20ca416a82f7256a06b453780c301aa08941558dcea5db07641828239046135b60d68d6ca56b4a7c16a92ed04fa0d4498b890f0a9206a40cd805d0d961afc33486c90d7a19cc26a84db22be359c22983f9176e4c6405e92550e2e004c41587510412083c95a85af2246111298cc1a901ae030c0738d6907b715f41ed8492a62f4bb498a8153036a277298ac6c117294c4e35f86c125da0cac60953118d7e31028d5c1ad1b3e035491d8d930cd206a46ad86bf0d7a1b043398d89060a304c28891ab1b2d4c3e0828130a61b0174111803f00dd2f1e3158bc6a617035c06a91c68eeb1bfc3ba5309860a36228f8d1f100e94c1e0ec8daaa56b06a406a822504464ad46af5305886e106a981c6bf0cd21af43398083010a46ac6d7530184f209bc6e052ff81ae035435e845108aa380470e92fd8ba6190a939c6bf0d7a49ca97dc2811b714be606b80c925ef1afc97ac6bd25e70e0420f52f18b5e0862977c19b0186035419b921586a20aaa8dcc05d24021fd43aa82090026001c8dc520180ba1c0c3979214a33f116c8cf420da4020832976c6bf17954bae02e8134a5d302f419b871925cf204c3cb52e58186035415552e384720a8a970c2771b554b7e6e082d51a894b7606e80df1a020dbc12b82aca5131b041429288a5b74a7c5f251d3803202f48e986e6a5b31fd43b352d783b20cdc35e87950f3220ac3fa87510e36083c05e85af08b6467c96ac2870c854b469688d72a5a7036424952d1860a36e23dac79b0f694b3e143863ea59b1e643fa873aa44f489c05e52cb8e2a02f2964cda7060a3702963d2af06b14b1607782a2a3df078c8f752c380ba037c049807125831bfc38552bf820a04ba95ec3050461493e07c924ea5771b0494a52a580ce0fca94ac1af050a0d2a927c6750cd2474495b82f6a3bf020c11851bb85260d626bdc6bd170634940d491e50d7a1b0460d91df02e619d43348d7b163e4a5492791bb05e1493e36686750cd2))) (q (ReplayFast.packedGroup 6 0x37141128a7ea6ff4cd413c8081033e017405e871710561ebc38a883d0ec21cd419482d10d7a4be49bf9383270e0a3c94783b6a7134cd413c8081033e017405e871710561ebc38a883d0ec21cd416892f926fe4e1a967c2d10d7a4e24707846f259d4e2699a82790102067c02e80bd0e2e20ac3d78715107a1d8439a82d100161afc97c937f27064e1c2af82871c2e0ec42b883cd1c354e1e005805d0d7e1af49c1855f07620edc1e685af0c864e1670b85711c354e0e230846f1c2d4dfe02e937ea6eb022c35f86bd08ce4bca99ac2d126e24dd49c1845926694e0e9ba8281033e020402e80bd0e2e20ac3959381a61e350a6d9c05d06f64e04005805d0d7e157c1d883cd079636ca9c0c4611b624dfe1e583b0a6fb01749878d409b3b36742b88d9aa6f711ac9bcc0f901b54dde1409352a6eb0b446dc93718d7a11bc9b89373851618fa9b8c19f265a4da46c48da71a864dbe112936d85aa46e29b5c4511b5d4da6139827d1b194d4e0cf80811b1247ec6a14db39b6215c46d9532d88de4ba635e92cea3f704142c0c2d524a90b4635f86bd0b020b44996915f1c024db497483351bee47ec98ace1d262a09ec22c808100ba07649a985b326d6356219ad2e90102067c1828334a5d3037c07392e8866b387413d86bd0d7e457c70084590116017405e871310761c1c19a8dcf0c8e384c3a6845d257e347219ac6bd0d7e457c9b48e1d1c02116413d805d017a1c5c41587af26de019c38c88130f2e002c14189291c260cd49b385af043a0b3c19c43358506022c35f86bd06f2107c0638334a6df3874700845900ba367c2d983b4a6db0b446da536b844a373a9b4c6bd0d7e457c70083cb223a384a9b2c5e10b66305a996c58105a23874705932d1bee36d42fa9365262b367c98a8772a6cb0b4435e93531b9e0894557535380161b04142936506954cb62c082d11c3a4c1c6da52bf847a4afa991c62926ad4afe99682d28dd71bac6c852159bde0d2c1ae8ddc9bf7002c36085f39b2617cc1a54d6d859e0d3a494c08b0d7e1af422e80fd26a6107a168c6bd0d7e0b448af92428be70d746c8450f869237ea19ad2fb242a0cd2169c03b012d0b462888581233e068404082d11b5e0b4c6f88289050a4d6499142d38a2236bc168826d0b02383c667850f233e0684040805d0d6a1af43608305183617bc2f989290506371407280bd0e32204c3cb833905a64d02494c5111b5e0c146cb8929065219d433486c105ee2e52494c2d526810b4616885810a22383c8cf81a10102002c02e86c11b5e09ec6b689291be20d3c1679359017a1c5c415872b257d4d660729358925336bc3608305125a24a407d80da9adb1444168845f1ada37f216bc0c705550b462c08511233e0684040805d1c0e039c168826d017a1c6440987971b5e0b5c6f88289050a4c8e6cb8dc50f2b08948cc42d78a22381c70782d705064c7216bc51105ae383a168c5111c0e039c2c08e0f0a1e467c0d080810016017436087951b5e09ec05e87150e2e1c6441e882b10261d8439587510f2e0b4403393231be20d3c16792bea647381c70786c1060a24b406d80f9263b191c6e242d184f6002c3608d9705a237c41a7834b059e4a4a168cd9703b209ec66781a101021ad41828231046e0ce430985f305a11e562888e0701ce1604707919f03420204005805d0d82031c23883af1b5e09ec05e87170e3220ac40987510f2e1e54999834f06960b3c9498d9705ca377a949c05d0b6a08946ef835d1b891e562888e0f04f6381c0d08305066a0d4432382ab1b890b5e0d0827b05ad160635f86bd0b021e54991808100ba1af4705931d08c64da4136828705160a346e78d9f1bee36d407281d9044a067c9b583fb25254dae231805d0d7a4d7a9b4d355263b1e54705808100ba1af470980e708924c7406c826d050e0a2c1468dcf1b3e37dc6da822503b2067c9af531d8d7a4c7431f535d889201741bd935ca6cf01749aec3cb07654c763ca8e0b1c2611b4700935d1bee47ec98e53638b6a4704372531d8d82002c1a783cb0f2a382c1bd844900ba1af49b1931ca6cb0d746f35363859e01743d888130e5a4afe95f9340a6bb1e542368e0107960dec22480e70102017435e819f1b6a09e405e871710561ebc98ec3b3238316bc31d47958d7e1af4288935d0196036414691c10f2a4c746f84795a3824d7406c80cb0a22068499180810d7e1af498e8794a6c3039406f8d0a8f2b0a2c143826d01b201746d78dc51b2e08940ec86bd0c7216bc105875110561d8c3ca8231052e0cd28e0d35d05160a1c13680d9019614440d080810d7e1af48e092f326c10f6e1ed80bca6c3017435e8e071b8a365c073844d03b208949afd28f1ab14d7635e863f26b719a4339846d09b54d668e88dc4a6af01741e583b4a69f00541d852f180ba074c00b81d907664bc46cb5323a6464d5c146934f1bed4d5e9a78df72392379a9aac463238d4d4e01480daa6471afc35e858126454d4611d8d76a6474c8c2888df1051a47246ef534f860a36d29a5c4690c7d4d26146863ea6470c148e052dd84da18fa8e0c5110d7e1af46d78581811611a497943db8e2e1bfc039400b8d7a035406b81a90016037c07383db1a0235a43a6863f26450f6e2c086bf0d82304c0d686690ce613540d580d70016039c96e91c1060a37cc1ed8deea383) (q (ReplayFast.packedGroup 6 0x37c23d5c41505a2077c040805d1b2637bc6e08225099235246fa819d079e47c220ac2d10be6077c3d584151b3a44543b98d3ca71702f43898717107620ac37d87af249301c48fcc0090761367620a87ab0be6077c168808100ba1afc924850f08b2367497887af10561c5c05e8155223e19a41d786710bc2366c2d991f89a7b1afc69e53058d7a4b72924c4150be6077c16886bf238e0a3469ed11f1be510563d585f303be105488a92490a1d10561e5844b0f561afc168800b0be6157c2b081df010201749bf850f25e24c140aa80bd1a7a1052982c669075e19c42f09304a6ff0f2c225805d238e09b41468dab1b2637040ec82251bf60ec41bc837b263a37c26fdc6bd0f661fd43aa928f04151eae16881df0f564e124c7c6bf0abe19a433992671b611eae2f985b103be4dfc0ef805d0be60b4435f800b0abe15846fd82830796471c287844b01021af4360837b07621eac3d7883b10561f1c38b848308460fe44c780bd02aa249c9c4c0f92669263e35e827b1a0e263c07793349bf7077c1688dfb270b1afc88f91d11be5367622c83af0d7e002c2af805d1b3a0de41bd931d2472144c1da531d8d7e1af4899c08b083d233e46780da9b3b116435f800b0abe01741d883b7079a16cc6ce4dfb83be17cc974850f1bf616cc8e88d929bf701742f982d10d7e002c2af856103be0ebc974850f079644cc20a84590cd219c42f080811bf647e290ac5b31b11105622c83af0d7e1af43898717107620ac3e387af09060ec41da842106f2105491c51338796077c2f992e90a1e116435f82d10016157c2b0808100ba0dec1d887ab0f5e20ec41587c70e2e120c1fc91331bf7055405e826d04fe37ea2f9c1df05a211ac237850f0be64bd490a921d8c8e370a90ac00b01b21b040ef82d108d648542f9c1df05a211bc287846b08c219c433485f31be648746e487731b3617842d982251555487600580d90d82077c16884610be637cc1a5835d1bc517ce0ef82d108de143c2f9921d24931dcc3238dc0a43b0b4423784610be6077c287924904f60f2c233846b088e020402e86bd0d8247542fa8d3d017a055460d51d580ba37146cb9239044a487269ec71710561ebc60bc3cb00ba305a2f9c1df05a2119c2f991d51be234f46ef51d5a63a17cc0ef82d108de143c924827b0796111c06380d901a6020402e837b0bea4e1410c81d3046e47543b153858b5e4d743d682a7107a08e43b08234a63b0b4423381df263a4dfe8e88df0a63b111c04081df05a211bc287924904f601740aa8d6d817a1c5c41587af0796305e1bd83b08be7077c168924908ce036400586c11ada17cc6f8834b06ba377a2f9c2d108de19a423586710bc2077c28780d900161af436085f5182e16cc2f94d6d83be0b44237850f249209ec233844701b20204005805d0d82055405e871710561ebc3a88dfb03b216cc9ae820f1ada37c2924c2d108de118492481df2442143a982d1f90b66191c6c652f184ea09fc6c65221a442369a924c1df01b2002c3608dab06960d746d441df85a2002c35f81df01ba039406f80e7261e4bdc182931d010e4bc497a93352492447c982536585aa17d45c95305a5ea0ca433a86690d7a1b047038d4f1b360bdc16a92e9172617d470b52f588c211ac6ff52f185a2077c06f80e7263a021c072930f25ee0c1406e800b0d7e1af497a9335260a4bc299ac0670506036a97ac2d108ce4bd298ec6bf223e346a978c6bf25d2447c7038e170bea4bc2987c6bf223e372297bc6bf223e36c297ac1df01ce0b4423093831c0e4c1c6d852f1875e19c433486bd0d824d946cd4be58d7a113c9b98b0e83bf1afc16881df08ce022c97a45b181164bda0efd335060a0b4435f81df088e47ec5f28dfd25e24bf4707844f0b614bf614592fca5e3353419486750cd21b046cb82f7259f0b545ca4be585a24cd40ef86bf088e0c1422a844907f62f9488a929fa23e385a5f2c6bf0016111c2af83290cea19a435e86c105ee4a7c0e78be4a3f71afc228844b0b63447c70341dfa66a09e40cf808100ba02f438b882b0e56077c983930f1a99077e0ef933504f202040cf805d017a1c5c415872b05a20df470485b1222b1af49b94e0980ba4c3c6ab45b185a20df499a82790102067c02e80bd0e2e20ac39583050d7a4df40ec85ef1aae16c4667c639199b01742d78d59044a46aa2d8c2870b6117be0cf808123f516c61be8329001619d433486c1238e3814034937b05ee355c16a88f886fb11ac2378e0483bf4cd413c8081033e017405e871710561ebc38a883d060a0b442a4800b0d7e1ad49679307199e077c2af851306fa0ec2289c3cd079638242b88e0686fb1d84040801706fa08dc2f7911483bf4cd413c8081033e017405e8715107a1d84967930703be019c38b882b0f5e0c1416880d908c2381c1e592f1046208e498e81e1818e036415341dfa59e189c1d7933504f202040cf805d017a1c5441e87bb0ec21cd418286710cd217840ef923923f1077e3138669075e19c42f0830504f2067c04086b50d7a1b0428992f90bea100411b8c17046a18640ec81e103be16c46669110a59f0b4435e92cf26fe383c2379372a6ff4cd413c8081033e017405e871710561ebc38a883d0ec21cd4168800b0d7e4be49c480d90516157c1d883cd07964e12967d2cf266a0c14360937f1b2e) (ReplayFast.packedGroup 6 0x17419a85b1076236cc00a9346866b077c0408e1d1b6a0cd497a8e0aa5e7022c97947978f2e0b64141806703be002c35f80f9262b25d406d494b8846252a3cbd1d10f2d37762368ddca5eb0dec98f52eda62a36d28d2c6730cd20ebc23784da8f2f1e5c8d2819f249211ac6f751a58f2e46940ef86bf0d7a4bb46d58def0a1e457c9a652eda34a4cbc040805d017a1c6440987f30f2e077c35f86c10aa24cac6da846b1b591e5e3cb92e1833e06746a44797a34a4cbc0ef808100ba02f494b8715107a1eec3cb8df70a1e119c6f8837b25d91e5e16c91a5265e020402e80bd0e32204c3cb871710561ebc38a883d0ec21cd494b80c70506019c0ef92dd060a057400a801326ce08c42d7823926494b766da84671b671c5c41587af1b6636ba94bc08100ba1eae05e871910261fcc3d551a583be1afc360846f08da49248d29239a47237ba924c19f034237da8d2c08100ba492405e91a5252e09e46ed5297a34a36a2924d1a508d20f2c20a8ddaa34b031c94b82d8978f470438b882b0f5e1c5441e873526ba4d9c1688df085b3002c33a86690d824b7416c420d841a02f21bcc2770b690b661bc81df0d7e1af416c92e90a1e2f1c6f7915f271e37c28ccc6bf0d7a46944b74bc78a1e4d146c942d985b20de46f98d9303be1afc338866908be118c6f785e11b3a143a1bcc2d903be1afc33a86690d7a0de4223919925d2492495a915f05ee4cf4970925905aa2f1a970c6bf253d4ad635f86f1223a37fa924c6bf075e1164378911d1c2d466635f86bd2332467c70e845908aa4ad49185199888e4ba21bcc19f05b2020402e837923324ba48d380bd0e2e20ac395937d06f20b648cc92e9234e1afc2f7911f1a9d46660ef86bf0ce219a4230846b08de4e0c97a91991b350de60cf808100ba0de497491a7017a1c6440987f303be1afc360932b1b6a067c3d5c1df0aa10de616c81df0d7e1b041bc91a70f56492422f8e0998260c146d847ab833e020402e80bd0e32204c3f981df0ce219a41d785e125c2077c35f87ab1b3b16cc65847ab83be1afc360932b1b710de606c819f05b2020402e846908c611b47038d9b1bfe0dec13e80bd0e2e20ac3d783b70d7a470216cc7ab06f2364c16c808100ba382497491a71b394d1635f86710cd20ebc8ccc5b30bc232c2704c1df010211ac23784671bde143c6f885b306f64d749768d138f5a305e41e87ba86f30de43d5c4470896113c22492e9161d0de60cf81df0102017435f86bd0f564ba48d380bd0e2a1c5c41e882b0e6a1d843dd872b06f238249be915f0bde4d149bb4379a5d202040cf805d017a1c5c41587af06f236542f78d4a8837022c20d437980ba0f2c1bc47ab833e0b64040805d08d611bc23391a7017a1c5c41587af0f56365460b8d968f5702040cf805d017a1c5441e87bb0ec2119c23581df0f560f2c1be8dfd1a26100c2fa8dac8f5702040cf805d017a1c5441e87bb0ec21cd4237846b08ce077c3d58dfd1a2646641ff47ab8102067c02e80bd0e2e20ac3d78715107a1cd40ef87ab060a4c269a7815c8f574ddc6dc42d983be020402e86bf0d7a0b643d59339261237dc6f781a122be37c497491a70a1e02f438a8717107a20ac3dd872b25da00540988d48a6731afc35e844d0892343a984c7ab03be1afc36092e9234e4ce49848c12a67302040cf805d017a1c6440987f303be4ce2918c6bf0ce219a435e8e050bc248c4658539180ba02f4389883b0df601cc0038d588f570b640ef86bf0d7a1eac6f7915f08da37c4287938f91f636aa976d31f1b551eae16c805d03be1eac2238081033e469c05e871910261fcc976819f088e4ce62f785511aa54bb60cf844725c315446cf524983be1afc360923998260c146d647ab833e111c040846908da37f46ca827d017a1c5441e87350ec21eec68987ab07fd344e13e80c7019a020421084231a26014c6d692ed015146660cf80810f574be46d642d98102017422583cb05b24ba48d391991bee06843d5519985b24ba48d383cb0896020402e819f0f5702f438b882b0f5e0de61d783b1076a0de41bd931d2472383a16cc3cb0896020402e87ab1bee364c0d091990a1e469c2d982d8a3330364225808100ba1af42348df1233247049ae51998f5e20ac38b92e101791eae225808100ba067c3d591a7017a1c5c41587af0e2620ec37d83cb089637d602e92488f5711a40cf83cb0896020402e8415017a09e42f9c27d1b11105602e87150e2e20f441587350f5e0ec4168c19f03be020400a837b02ba0c146d741df85a2077c20a80e501ce34f48e8930e882b0b4420a85f31bea0a2493d87728be71eac16881df270910563d584150d7e0b442f99339271e447c04086bf0d7a366c6e48dff1a9e08948af819d1c0e11548cc8db0a71f4ce49c6c00b27194ce62f98627082a077c35f86bd1bde4e3c8af928a8be717cc0ef850f24d637d2909d26b0a1d37d616881df1a7a1eae2f981df0f564454287844f24261dcc6e082751be9484e3d5828323a2077c2f984150f564454287844f267237d23d5c00b03be1eac287844f271e4e349788647010205348fb8d45020a484c92a538fa34e37d29c6c6750cd21b0496ec28506960d3c8f8c35d05e537d60ef808100ba36766a48105033a470a3d5c5f30d7a4b740ef85f325d2105435f86bd24d637bc3d5915f0892)))) (q (q (ReplayFast.packedGroup 6 0xb6420a930105a2144c35e87971b3510566d58b0f066a0ffc168851311f609cc9328d8924420f1c040805d017a1c5441e87bb066a144c16c81df0d7a18fc31c80c5199a123c00b91b287ff067c69e924885a30b441ff82d9260223ec0ef808100ba1afc36080bd0e2a20f439a8761082a364c182892502ba056c0098179046208e411e823b181b34149178d74882b1c5c415875108c6017435e822525210ffe47d833503be1afc3608d9b082a37ca168c8fb03be020402e86bf0d7a2c3c23193051b56067c05e92210e2a0f1c41e87350f764474168863f1b5e03141ff8421091d2c3e19a8db091f70cd416c81df0d7e1af46e48d6d161e375c5858bc711f6369a585c7731b1a375c36686bf0ce219a436486bd0d820ebc2d985e1195a30346d385f5045e3714585874d04cd2c3e6b68329066a0b646e4862708c6484a19ac1df0d7e19d433486bd0d820cd4223844b089e112499c8b0f17ca49ac700915f1be2365c6ee93709c03112c224933926ea37f26eec2f71a9a367618282d5171d10561128414978f1afc35e91e2866b36746ee83490c8e0cd2375c2250dd50cd619a82d91b3a37743b98349243a2f1c040814d00ba38048fb80bc9c031c5441e87bb1b4e1af435f915f1b8a077c04085f5080611dc6e983d718bd37766b686471b3a4cbc040805d03be0cd46b691d5033e02f438a883d0f761d8439a871310761bec0a68b0f1b724b4497c91c708ee0ffa6b6c2d903be35b26cec33500161b046ce828d069e380488a82e51bb9380616c91a524d6002c360828d069e0b3c040805d08de11b46ca8e01044a09c40d080bd24c236b28d2cdc308da49aa6cec33503be1afc3608d9d222a11b491c4d9da5c20cd46ce91a505b2020435e91c11b2609c43cb8daaa383020402e83351b3a09cc05e8715107a1eec3b087350e2620ec37d91a505b2077c35f86bd0c72470418291c702ba00540098477199a0ffc92b51c1866a36748d286bd0c7236b42e18db6a34b020402e86bd01b211bc23692491b2a37bc13e8225017a1c5c41587512382365402e921b1b59367616c80810d7a37046e1819f08da4bf46d38d8d26d21e5e0ec8cce866b0b640ef86bf0ce219a41d783350f2e1dcc1a485e10c8e36746c6479785b20cd40ef8d6d24c60cd40ef82d90f2d0cd619a86bd26920b6419a9115234a067c9bf51a587960b64040805d234a4c0405e87130e2a1c5c41d883d10561bec39a87610f5e49dc8e383051b2608948fc8072a4ef020402e82d9260202f438b882b0f5e1c5441e873503be4b2498451a585b2469493b936904e2364a93bd1a5066a0f2c910c0810d7a3624112928f2721469616c8da6866b0b640ef8335234a1dcc6b6922124c7067c8ea522183be0b6419a91a50ee61e5e6b6932f0796020402e80bd0e261c5441d883d0df61cd43b08797238e0c148eac6470a1d471e0ef808100ba0574002801300e60a541184d6d8d7e1b049648c128f2f369c3238db8866b0f2c1d7847305b2077c35f86710cd21af419a85e10f2e067c0d0850f0c8e36346e78da70b66119c65685f523a91e5e16c8335178e0364040800b00ba1b0405e87970e2e20ac3a88d6d069e0d2416792630dd535b619a879707960b645e381df187a35b49a18d929adb020402e80bd0e2a20f439a871310761bec0ef814d044a4e4403985b3000a143c968815c987b4d0c6e04bc7a34e4bc41a4479785b211cc19a92211b710cd606c83cb05b2002c02e86bd0d8211bc19a80b7034249246cf8dcf069e089416793631b690cd616c8797066a49dc13b8d8c866b1e5c00580d90d820cd41a782cf069611a4040805d017a1c5c4158751178e4a4c6cb4bc7810201746b6479781b20f2c16c80810d7a369c6c48271044a47049c84415860a29da19ac3cb066a11a406c82d90102017435e9301178e02f219ac46905b2020402e8da71b5609cc20a80bc85b3077c00586bf05b2019c1418335088e1e5c98d933b238e30f4287845525ba4a5a61ed19f03be002c35f86c1187a0c1495a892526f54c6e3cb844705060ebc228929712524ba437852978b62381a3cbc4470896113c2248b0f25fa16c46fe43358f2e0cd40cf91d1270a492219ad1d1066a1e5c16c828300ce077c0059297238e4c549a192eca62b37cc28780fd12524d1c06d52ed8d7e36c496ec0fd26294a5e3d593431b6737cc22f8dee931f144c70b845f1c091eae6d8845f1b59144e231846d1bfd0cd63cb82d90506020400586c1075e0cd41a782cf0a264ba41a487ab020a4c6c976898f04f64952289c3350f2e077c040805d234a0d2498d92ed08c2119c6d88e0704f6144a3d5c2d900160a0c3cb81df010201746a78d43125209ec6a68513817a4bd460b8714866b1e5c16c828303be0204005805d0d7e4a5c8e3932f017a1c5438b883d10561eec3d7934f0f564c9419a855f0b6236cc289837b25ea4e1a3d5c08100ba0b641419297238e4cbc3d552978f2e020402e9297269a4cbc05e92dd1be611846fb52dd8e2a20f43dd8797269a077c04092dd066a1184233938325ea381a9a6c46f08c6384a94bc79703be4d349979296a69f36ac6f9850f12524bd46f8534d8d7e1b042318e099c1237ca9a3d1991be14cf602e9380987b1afc35e86c11c0236d470e915f060a30f470553258e2e20ac3d78715107a1eec39a81df0102) (q (ReplayFast.packedGroup 6 0x3648974513817635ec0058d691ae624a46bf447181760df423882d901b203345858d7b00161afc35e86c1234e4c644c7851302ee03fc3d585f50f5e457c4948dfe8f5f34143cb845f1bf9144e6b4845f1ac911c605d8d7b08c24e0c2338e070bea36c21bec44701b2034c0668b0b0016017435f86bd0d82039c289837d05b234cc97d87af02ee00c407f821908e20fdc8af92651a96020c05e929b0e2e0b3c9034471817611cc6bd84710b9236dc70f85f51c1934ce289837d05b22c2c8d38d3286fb036406980cd017635ec005837d26f6119c6d685f51bf934ce0738447019a002c02e86bf0d7a1b043d7817701fe34141fb915f24ca36546a5808305aa4822682c447017635ec02e8d05010602f438b882b0e56343c2fa8d97195b32b46a64d0f80ba355c6568da49a0b111c02e8daf1b12350c04282d5017a481492947af817635ec35f86bd1aca35cc8af8d7e8a27036406980cd161602ec6bd800b0d7e1b043d781770062041c97d8513043216bc98c84671a020f2c073844700ba077c6d78d33010600f48d145138d82033435f800b02ee03fc05d8d7b0cea19a417b931908ce144c680c1a31aae353461ec5f51a85144e97d80e7088e02ec6bd805d187a317c04180bd0e2e20ac395851300ba16cc6ab8cad85aa04ba61ec3af0cd219c42f080e7088e077c6cb8c3d1a99317e90a8db8987b0b545ea47af81ce111c05d8d7b00ba35cc14091f51afe119c16c80bd0e2e20ac3d7932297db02ec6b98d5b0b660ebc33486710bc20a04073844700ba0b644c38b0f817a1c5c41587af26ad2c2e35e82871243056c31f48cf8d961afc3648089010e022c68084451296359a3ddc08902ee00949bc47978176002c06f80e71a3647946b44415a3b21bea19ac46325d10b660d181a71aa5077e02e80850dde4d7205dc00b0d7e1af40ef80bb01ba039407382d9066a4d846e480870e9a4d643cb83491616370c6d385f5154201b420a8c5e8f2f0a3423191c9119d0cd68e882d9817603940ef87bb187a1eec00581df0176039c16c83350d7e1af4490828312521e5c2878df10bea2a8404081df017602c43dd82d90f2e143c073800b12420a0c03393151b660cd44948df125ea1ef441587af06f6017403683b092431eec0ef80bb01be039c16c83350d7e1af43cb8d110a1e1d346f885f512422a843dd82d90a1e077c05d80df01ce0cd4688874d1be217d435f86bd00da317c1ee8df89243364c28786bf0ce219a435e85e11bde16cc6564823904623ee3d487a706b11e5e3cb87bb817603946d3800b03be02ec073833525ee1eec033828325da117c92147bb8176362407382d91b72077c19a86bf268a48c455280bb03be1afc0368c6107ba36da19ac6bf0d82382216cc0bb01ca077c35f86c105b2118c9748da71b820c1419a8dc314ee02ec07281df0d7e1b040368bed082b0f746e9433585b2118c974833487ff47743d64335875e02ec07280e7261e490a16cc0bb01ce037c07280dd03be002c35f86c11b9237cc68d8db1050e0c14043892101b6056e237935a8177077c16c815b01760cd41a4877307fe105492c43358176056c223926a85a337142298dce8177077c35f86c105a24cac0ad80bb066a1afc35e928b0a1e457c22c92b48177056c05d828b0d7a49a205dc7bb1ada0b440ad80b90176017447d8b0f1b2637bc1128d49020a4ca439688130ea6486c667c5af22452c3e3dd86bf223e2c3a606c2f70dd52c3e58786c10d7e077c16883051ada367c1128a76961f056c6b69273044a0b4418286c103be1afc53b48fb8f7635b4168815b0d7e114447d911d1be123ee0ad845708a20b640ef830511f64dd48fd48fb8d9a1afc36486c11c161d341338d1d047a2b523ddc2d102b6111c19a81df0d7e19d433486c11be644541828d9b1a9e0b5417b8b8e8dd74c4c98842d182b61afc168919f0dd636e422c8455223e1afc35e8d0e8dd7056c19a86bf0d7a385c22c8455256a457c70343ffa41e375a168c15b1b560b44932845326e236d2168c45726d64dd46da415b85b2077c47d815b05a21dcc37586bf15490b4635e815b051a0cd400586c1069e23ec168826f25020b3c0408d4f020a067492a42d1866a056c9418db082b723ec19a82d903be020402e86bf0d7a0ffc94c80bd0e2a20f439a87610f76056c1688b0f268637cc2878def22be37c48cc85f5263e100c00a8017084205641198179047208f468880f101552c3e168815b066a0ffc040805d11f60b6494c80bd0e2a20f43dd871310761c1c0ef86bf0d7a2c3c6f9850f25ea37c4045874d08ba4afc6884b0f85a21e5e0ef934285a30cd41ff808100ba23ec16c9299017a1c5c415872b2679056e19a83ff0102017447d82d905a24a6405e8715107a1d8439a86bd05161e5c0ad8df308c6190c2e28df882b70a2c19a81df01021afc3608305124a05740ad8013020605e41188239047a08ec9aa8d371a36361488a8055018e02923cbc28b0d7a36c423186430b8a36da289d25b1b490b4619a83ff0102017416891a7017a1c5c415872b26fa23ec0ef84158d7e089455242d1866a0ffc16c80810d7a0b44289841526022c3c60687971b253036040805d017a1c5441e87610e6a0cd428988fb05b2077c35f86c1060a24940ae815b002605e41188239047a08ec60686bd199d2c3e19a83ff0102) (ReplayFast.packedGroup 6 0x83605982d106fa083438989290ee50df6059850f23a2343a106c2d10116002c35f86bd0d8208340bb8033083e03641be420d85a204c435e86bf22be02cc05d805d1ab635946af822504e208341a484590b6646fa168c0b305a218ae00586c105120d2c908862a8e274744059462b8d7a248423842d1816619d433482d10a1e343c95d91f12511143e07280b301764ac2168c0b305a209b491d42d185a202cc05d8d7b0a1e18ac1a4450f85a2111c93580b285a30b4404180851b5d0b4605d8d7b026202cc168837d051a056c1a4805d017a1c4c41d86fb161617d43ca8d9686fb48ec05942d1826202cc19480bb1abe359c6ad82d1088e115490942d1844a02ec6b380850166002c02e86c1017a1c5c2388d5d10560a343a89235069d04c69c680b38176002c02e86bf0d7a1b041be80b31ac637046a4808902ee343c01980ff05a237c420f844708d211742338dab265e143c6fb8083034a04c405e42d1817602cc6a48d630d7e1b04044800b02ee03fc012803106fa343c6bd808505a2364c6d587970bea143c14587270b6a06946fb846f222916d602e85b501791c9e223845125fa37ba2dac05d0e2e20ac3959317025d0b4604280bb016635246b186bf0d8202240058177020e34c48e6817906fa343c9428dc1247a1bf441e870905a206946fb8d3d23ca3444211809485a30df40598dc1017635246b186bf0d8202240058177020e34c4687923d0df620ec39380ff265102ce1be80b305a216c649486bd0d7e457c045800b0cd21b0433985b50b6104c602e871710561cac32381311a9d16c62d880bb1ae6357c22e91fc925311a488a42d181660b449ba82d885a30df49b486bd0d7e02cc8af83f705a22f1c6ca80e5044a352a168c0b30d7a1afc8af808b001619a4360867305a216d60bb8033083e119c26d42d1841a16c405d845d08ce2fb46b4420d88d216c2059c0bb1af602cc68080b3041a11c435f86c10112002c0bb80ff06fa343c97d82d100ba16d46a68daf010624a405e844717ca467c703911f1c1516d605984710d7e1b04044800b02ee03fc1be8d0f25f6017404285b5017a114c22a8449253e38722dac0bb0b6a35ea494d3370e2d0836059837d0d7e08340d182d91a8a355c88f91fe841b0df405982d1234e083468789291a562f1a494c0b3234e0df4168820d0112343c35f86c1001605dc07f8d050d7e1b04044800b02ee03fc01980251252263a106c0bb1ae6357c6b38d5b010a115410681a31a7d083611280e5017635ec02e8d3f05aa18a410646f186fe00da168c0b306fa02ec6bd84711a1e340497d84710d7e1b04044800b02ee03fc1d786f1017635ec02e82d1010a02f42dac71710561cac9948513987a355a168c05d1b5e353404191c282b737146d385f51bad02ce0ad911502b60df400586bf0d8234cc04491cd02ee05e408382d10166068c16c8d271a8a348c6a184c9007a479488f8d5119fe353c11e83cf25850b461be8d330112002c68786bf0d8205dc08380ff26d2017416885b51b1235046cb808302621c9c396883b10261bec38c8513017916d60ad86bd0c721afc00582d106fa16d469980891a1e1b040bb810701fe4da402e85af1aa6089469b921b010607643aa8ccd0fea1c0c3978cad0a270df435f8449223e144a6a9c37d23550b460ad85b505a236546b585c31b450b461be815b0b6a34cc044800b1a1e1afc360817701fe4da416882251a6e35ac6a9936d1a9935ae35e86389a974db46a54d5383b2020c02e85af199a486c22987551aa61fd416a920085a30df46e292df1a8a0b4404292549a6f4db46a14d33a6d202ec6af8d5b01ca089469f87bb83464db22dac15b222a056c1d787bb1a4e0df468793690b6a3714695cd9726de3532693c00b0d7e19a433982d90abe15cc26b4d0f801647949b045b586f6114404293690d7e1b04044800b02ee03fc02e80bd0e261c5438b883b107a20ac37d86e70e561d4458585b5026235022dac6bf0d8202240058177020e03fc02e81d9003200f46958d23044a0b542da4b0b8d7e1b04044800b02ee041c6d38d27247a36223ddc15b0176359c88a837b08a20df405d8d5f04e6002c35f8d5b044a35740ec87bb0abe2c2c2b98d6a961701741e68dfb07611eee05d8d5b044a35740ec8451010a09cc072805d0d7a0b649af4797a6024a646d345138f2e366c69b923d1b910df605d8d7b0016017435f86bd0d822c2c1be8d631a92143c0448177250a00cc289808304f617d46f8915f083e37bc223845d08ce1e5c6f98df7079606948d145139b560df6585800b0d7e1af41be87bb0506144c97984708f770df405d800b0d7e1af436087bb1a1e022c8af841f1aca00cc0bb4d0f8f762c2c8d3837d017635ec005805d0d7e1b04238808902ee009401980ff131e343c2fa8d971bfa35340ec82d502661cb44098753041e16bc1e283d71c19343e6d78d43034624a24c7c05d1aae36e46d28e0503460b540ec8d0f0e5a204c3a9820f0b5e0f141eb8e1e92531afc3608089001605dc07f80bb1af6017404284550bea36246a182d5025e1cb44098719017a037c8f28d068f770df435f800b2632157c1d786690ce61eae27b84d68a271afc36087ba88e302ec990437d86fa11c406c80d31616144c35f86c1019a002c0bb80310cea19a494d87ab05e11ebe04192548f57))) (q (ReplayFast.packedGroup 6 0x34540418348841b0834375415b82b6351a238c00b19c90fce1b781430dd6002c36586c919ba33ac66b8cdf05aa0fe42fa8bb719ee0cd422243bd9b5217d46f642d18dd6144c1fc8bb705aa36242fa8da4841b0fe45db415b85aa364205ac05f00c2350201cc039016a4c84145926d0b8a35c205ac0b51bb6056c05ac719007219d4334820d05a2050c17880b507e637b205ac28b0cea19a417886eb24f602d2168c20d077a1c4a106c3bd00720b440058ce10d7e33dc10685b085a30b4414586690ce649f21dec0390cea19a438d87190e4e050c1788ded077a0fce2388dde877b00e403387270cea19a436683f30d921d34134804701f2050c1788283043a01ec04381bb266a0ef4395474d81f21cb614182a68e4f03e4141872705550fce0a183f28e3700e4168871b0e5719a4339814509ad0fce03386750cd20bc41f9471b80161c6c67a472780160dbc672471b85061af42e2863a8e33002c66f81431b511c5e1df84d68c57002c67a450f817a1c6440987f30a990b4623692fc807300e46b0800b0286336201cc0390a1d056e005814319cd023e032804b00f500e604780390d7e056c88f862b0e2e485c01c808f0d7e056c88f82d0841b447c10647178e2e36fa238c6bd0d820c14238462b8c5637b2168c62b0e2e050c106c00b2405056e0ad800b05a1056e106800b02b61c6c67947178016050c670420d8d8e00e436683770cea19a417b8143041918ae00591a882b719d4334815a811f1af404780d71b01023e005808f05a333ac0a18dde811f00e4047862b05a21c5c35f911f0a221c6e0a18de68e271b34363814306ed0b4635f911f05a118ae35f911f1b6a1444389800b248108c638c80bc82b71444606408f8072023c0ad81431b21056e01c808f26d2067c04086bf00c2056c237855f0e4e18ac18281d90e5a08e4395823102861d9c3fa871b1bc61cd622492508e5b03cc0e192248e57050c6df462ba6d2369c6d880e90c551c9e35f93690d9a1b2c36486bd0d82099c2228727060a1cac6e48d1b047a2b5c56a83f915a51cae224872b1a1603a42f78cfe8e57112418286c101c6108c2f78ad3047a3512393d3691b4e341c6d880e10c5711249a9415b80c24da40cf815b0c560c140ec87271c26112407980811b9e03a405e8715107a1cd43b08231047248948d081791a72040c0ab462b8e4e36d20adc6cd0d961afc36486c104ce11140ad83050e5618ac6e48e13047a144456a472b9a3a1c9e288871782861c4e36686750cd21b1c17783770dd518ae35f86c108462b4c5fa823d0a22373a0adc6bf1a0e36d46d8851102b5023e9b4819f0102002c66e8cef19be338403080e908920c140ec80bd0e2a20f439a8761046208e411e823b19a6336c0438051234203b466a80a5020605e40ab40398072023c98593208be7051426a408f811e143e0058136811f19d4334808f1b2e0bdc6a682d51b5e1b04916408f807206b404744718bea4b6a047c6750cd20bdc2878471075e023a106c00b0d7e337466b912705aa2f2a047c20d060a023c2f9420d9b12350c16a820c8be71afc35e86c117262e3c2fa933e8b63002c893934319bd143e985803888e34b5c01c441f81fa117c06d43fd81fa0df623080da8693038c92a415b884631ea098d227012d00e601c813125c24c82098c1311ac64cb416c4131a65a492201cd1f5001604c4990815b007204de67381431bb500e633a866905ee1b0418280391b2e4b3c6a640398cea19a417b80bb060a0d2407a803906fa0b549838d56811f4d0c288934105aa367a01cc3050d7e1af436088f511f22e3c5c983fb0a2617d41fe81051b4a07642f781370e5a1cac409882b0dda1d9439b80190462055c01c808f047205e40528d2086fb4c1c6d2434980161af43608cdd19ae4d9467b415b82624c8433a866905ee02ec35f8dab1b5e36246a18db905aa11540ad83af041a17bc88f800b19be03d40328db101c6341c02383d900f5083635f93311795056e33886691b5a178462f8bd4826319d433482f700161b2c3648287066a08346928d631ace33646ad8d3f1ad2019407a82d5026211b406d808702b6233a106c2870d7a08340988069075e11b432185c306924dec6fc86c1060a24b21a4c335050e19d433482f70d961afc36482d101ea036c0438445069237c49998df3129634421a4c6bf0d7a1b0418288f9124a249c48c934107f20b546cb42d18cea19a417b800b0d7e1b0466e8cd719ce449c6ce420d866a0a1c33a866905ee002c36586bf0d921af466f8dab1b5e36246a1806501ea0b54098846d01b6021c485890502b711141fc8900826319a4339932d09b502ee05d827904ee364a05dc5f31b5502d66ef85111bcd02ce14382aa801702cc8e880b50b62002a05ac0b30c56002e059800b0d7e1af436080b5011602ec0bb8033083e036491d40bb8176357409880bb1abe356c11286bd0d7e02d48af8d6507ee083405c80af016e02cc6bd805d0ce219a40ad83490bc248cc8da8a3f2436476c372874d079635a20adc0b30d7a0a349a540b58d7e1b0405a8089001605dc00f8031026202cc05d8d7b05a2056c8f291db1aee07fc68142d181660a3491d40b5826202ec6ad8d5f044a02ec6b3820d0166002c35e86c108e23574146834f059e02d43aa863f0c761fd4231846d0b5e1ecc6b4935d1ac9) (q (ReplayFast.packedGroup 6 0x35160cb8d451a8f0dd41b686da9a8b06542bd82ab055a036405184909a87117c1e2443f84b610fa6a0c4990a2934fe0ea930d2322082269ec0fd055534e61eb83c486d30da436d4d37a5820252699c61d0c1134c68bd8352907b115c41e4d2b86960d3418f8d0e9a4f0a1c1534d2588420252691c2852571348613d92229a3b01640ff4d1b8aea074268ac5410db53446182819f02ad343e15c915c9a170d7414282aa9a0b0cfc06d43fd850a06cc1fe4cf3836633ca681c6410c7e34062cb860899ff187c1344cf780b20eb267ac46f199933ce146914299e316443044cefa1d2116c8734ceb8df647ac1324ce9858e1de43cf835299cf49748de820e99cb4974670d1510031337e22f848c866b03b419a4cdd859e1d9266dc37f075933663d4871d0df61ed403980090761335e2b8849299ab45840ff4cd382f204b2666c28d0c812136426871e995b07648f0875f041208dc167834586060d12467c8cf00e9317e2368c3d86fe0f1221fc43f0151303630f826284cb0674082925c84c3099436b826097eb0a341a54beda2a249725f2c61d0db52f1e3bb87e30a292e4e181835106892c2e0498ad58e161bfc0374a3fa5b208ca4c7c61f04cd252e905925c92531b143d38354924b14f40e84921870a24661c1867c920b01bc8db876484bf014412f844301512406353830091eb0a341a648cf8df621368f5925c90970b6c3c18776909303ec24648478f8a1dca422c49909690cd62498335091d210e34b82f69083482c09742f58ea645443b242ed85da19bc17a45b580ce16d241ec1a1238904c603f8130907701846ac48338d1249fa415c069229d077e22881de8dcb018c37244d389a61352414c083257920962a49302903f021497a455188b615422f7c27d0bdd20562299218902701fc961480f81f244da20fc069083d2026225936685a701fc1694807879e3a82039c05d00e501be02e806e80e30174038407580ba01d22fdc6b70bf517f635b85fc8bf31adc2fc45f78d6e17da28cc6b90a31145635c851482af02040ab420980c2082204bc07f012d026603f80988467020c1194159810205620aec08102b90ece03183b2812701fc0494401810a10021d8c06307610ede03183b6876b018c1da420f80c2083a105c061041504ce02f8132826b017c09a412f80be04ba201c0850805025603f8094900711ec87e42cb8d060b2a164c68305910b3634182cc89771a0425d44b98d0212e225bc681096d0b1e34182c6846f020c11b4405810a101234ec67f0d390c1e35d83068a371ae428d45178d72145a185c6bb06150c2635d83088d4319fc35044b58d0212d211ac08304691ffe41988288f0f20cc3c3476d90861db23e0c8430f811da642187688e7f210c39f46e990561ba23eec82b0fb91d2641587488e4720ac39147a990764aa23d3c7a90f4d1e4e3d487928f031ea43c047718f521dc23aec7a90eb91d163d487448ffb1ffc3fe47eb8ffe1faa3ebc7ff0fad1f163ff87c48e871ffc3a147f7903e203a3fac81f100d1f0e40f87c28f73207c3dc4667909a199a3f9c84d10111f8642688028f371e6c40a47df8f361fda3e6c79b0fc11e663cd87cc8e971fd43a5479790261fca3cac8130fbd1b9e41e86e68e8f20f43a346c590961b123b9c8490d891db642086c48ecf211c36246ed908a1b12333c8250ccd006637680188dd31ba400c46e78dce0062199c305033e09e4199437980c20de23b2c10500be47a23b0c06725351d56341928c8ea303ec89d44178116105a056c087015902a604380a8842f019c10b44198116106220ec08b0839181635e8604843f019c10f421b80ce086a10cc06704310876033821c86271b04189452b8d7e14aa304c6bd0c1114b635f852c8a5f1afc29745298d7e14a21e2c0690789029e04380a6814b021c05240ab810e02aa303c6bd0c0d182e35e860a8c071af4301407b80ca01ea18cc6c106310c4636083108e9b02248844171811205c20b7c08902dd05d604481748a631afc298473587ee02f21f8c0f707e11cce0058cf08e57002c6774727801633aa38dc00b19d11c660058ce08e2b002c66f471380163372384c00b19b51bae0058cd28be7167401b45b18dc61b6a289c77d07e7207c3b643bd81ca48f219ac43f0af50836312826282ef13e48a241738abe129c297415b8fea1e6205ed1d1007102d641d873280730cd46ef8039066a376a01cc039066a06a40a686750cd20bc40b980b50d7e1b040448177004a00c410b828b077902d601c814d0cea19a419a82f102e61b1c05a86cd06ee02f435f81a923ca1b2c364867302b60834222911f0be50d2603f80e10486010c0494335816a00e4005814319d6339c05ec085035247340c3817923ca002c35f8ce119ae492c6698cd504e6017c0d1804105b2024c384883d0e2a1cd405e8cef08a6447c67942d9801608f466f40b5816a019c01c80890d7e19d433486c1035205dc018929b05e20dbc92742d184d203bc155413785f20aaa05dc351066d02d601c86750cd20bdc00580bb026e1afc3608089035205dc07f801f239a03e48f2814d02e60fcc23881c102b60b6489080b50d961b2422282d11b5e383c6a68e071a2a020c0d1812f089e038c90642d98d7e1b04044817701fe00940a681730d961b24143833501b61114223846f05b208346d78d4d1c0e) (ReplayFast.packedGroup 6 0xdbc133488b85620b2242bc2ff132a215c44588f8913b1a2434e48998d261c5a445c88b0d12234c44bc1f311130ac492348618a7637f242fd1690ea9215e17f89950382217c43088d710ae032c016821706de0d7c0a1888902a6226429a85332476225c44e81471216138478148d7805a08e400e81ff11ce032c016821704723fa44bc88d71fe925e606582a291cf032c0168217047202fc0a188e71cb6089c153902491cf032c151897891af08940a18e4e90c3032c11c80bf054e08e4043801d005a0d7c430830511ce07fc776486184720074016886090bf0bfc4ca86bb24ee022c1b7835f0286217c444822f11ad2226065802d042e02247bc8fc11f8e3f2472282d51111217e0e081cf10bd25e611182211cd1222611288889217021c7a6905d20523bfc736817b044a215a46bcd5912161a2446b48e7847e08ec78448d786d60dcc468c6db0c1a3fe242fc36b06e60d7c1b780cb005a085c045885f11a2235c6ac88e691a31aec33f8889246a23440f9896fa2921d5246bc239003a00b40ff80871f0a1b6c31088d701223bcc76882d51dfd239e11788a112de07cc473496f921625bc344926912f21a6c473882f0ef21d52430c86103fe3b6a430c087011208fc11d8ede90bf08e400e802d03fe032c10b808710c2215c42f81f31db63e141828eed9dda08f480048d7912207cc46b527d8d123fe293dc8310d3949de06580c901160d3c01c4ff98cfe34ba4b7c96f10f1370e33f84e10ee61bb43eb8dc292a3022c30989509f0b3fe47c282d51fd149ce1fc8514a4db126425b52698116022429a9268a4d712dc7dfc2c91f7b1e043ec4edb810e022476d8fbd047a3efa934c4a10a5d499600e9263805a07fa930c5490a2d496e15582608b7716ec33e52598ece495e379864a8deb1bd43b3525385fe486a928c267249f032c05f82aaa497163c33e52498ece1bcc32749519ab225424b7c15312dd490e35d876c860f1aec1834f03810e0c14781817b1e9d3c6e7af817b1e35483e3c0920ea4831264270869f247b20bc3e884b4a47700ac00e812ca47320dc34f52358116184c6ac890aa467124c2225231856645ba917c08b011248b6253852ea44f00ec03892c105a525e64b084e112f1489624c92a124431dfc3eb84b8a43b1bdc25b521b8d1e1aba90cc0cb017e0a9a90bc6f30ecd37166e286eca42b380425a52138d721db2908c68f09fa1b7c357520f90721a72906c2831c15481e02980a8a40b127c26a84d708d634e2901c6830ef21db412482cc860f184c117883f249a0c1a705c1e30431344e7058325014d1016228837b076e344c20252018706127c2f283ac9a730dfc69c42a381f20dbc15151ff88aa0dec2d983b6a3fb021422987a8a3f7158c2a751f981f247de0d580daa3e303e48f4c1ad01b5479622f848ea3c741dc84f81ab1f01440e1aa879f0f421de44189102a3ab126428b51d181b64736044915ca393332c34f51c7852e446a8e1c64d23831bcc41a4d6b9ad60ec28dfc60b0c3a105a8dac06909b146ce07d80ed1d8d46ae01d842301291c3e11e80930e1e477a8d4c19d020a055a8d3c499222d46963fe87729a4b037c01d8d1b0aea12340bc8d24a347039c2249142a343457c894919f8c3a18128ccd11d1d8946462b084e6a2a704040828eb4a29f0a141a6514380be470a89dc10102f6252e0ce894b0e6e055a89bc059006d44c606380c50c7d449e15083210c4a0274133512184de075c11d8232a21303640638219004201ea709c4651c2543f61948310855b13ac27983ac854b0ab406282a4a1d345a43d04fdf86763e9e15c83109f030a141a74f7d88de44aa786c6df0db53a86083816e9c3b17a40bb4e1781e21242709c3870789383e34187669bb7376c2154e0d8ece1bcc3294e0b81e202a2704c053086e381e1c083ac9c0b0ac43c082c69c031f5c3b94dff8a6a12842624dfd893e13ac2624dfb8c2a1bb26cec6151b3917ee309883f0fe617ea6fcc69709b537de33b85ad00b20e0c1d64df3893e13126f8c40f1ab937be2a9852a9bdb1e348b492a09bcf1a5c1784ddf8a6e103c2944dd38a72374a6eec7430ee5376e3f987be9baf1a5c27884d49ba705a42954dcf8b2a00da6e4c7d7106e1a6a3f3c7e71b8b1f4c25b4dc3906212dc32c869a9b8311ec30a84289b7f16542c980369b73138425a4db7894214a26d9c1691b63129c2954dad863a1b6a6d5d2af06a906e60e381b901b536a614b824e9b4f04740c14da58d8a195434d47e98f861fa26d1c2b306153676042807f1b39367e665869a9b3b11ec2144d9b810201fc0c04d978932146a3d9c0610f66487c8d69223001e082a6cac08508aa1ea26c9c08701da036a6c6c01f03fd362629b852e9b0b014c0534d81860a0ce26bfcd81033a35fa6c0cd811efa06947ef4d818346067c0d38f809a3703ec68d4d7f8342067c7d34d7ba46e1eb26bac0e701be0394786441587661054039437d835a03ec1be4d7380be20548a9812e9ae347ac3834d6d8b2e180a6b5c41500e135a602380a69acf156c25385289acb165c31f4d6381ea358602691309abf068c16a812e9abb129c29985530a51356e08381a9030e05ba6acc61b19e1355e1538d5381b2123a2f9c59f0be5354612c86da87130e2c1c4867c9a9f15f42454d4d850a34f26a5c28506ba34f26a4c9210759))))) (q (q (q (ReplayFast.packedGroup 6 0x15f49494e2f828238bc09e8f5a9c5f3d640328141079604f47175323a4ba1cc43ef854e9eb30504034813d1eb14c8633d866f09b505060a0931f8a9246d28c1c69d23060b2298cc0e5044a09c43d491430df60014037529180d24a4498bd317079a0f2c85a5317a152436e1e790a69ec701940ee8f6307923aa20eec3cd03b93d8e0328eae83bb0f2c8764141a62e05041e683cb03ba3d8c86d813b216948a60ec883a828307747b1931700d2050491483cf0276429a914c069027642a2902c277245105060a081dd0aea4c627f6c0d30182123a7b3c0d301823d9a77bc697240924c614b893095ab4c6c072806900ce3fb477b803f04862b54169531b85220894970505f847e417a98cc069027642aa98bcf6303ba436c09d9290a5bb14f41d6529180d201947408e8707923a1286dc1411ec6412e2ba91b4a02f08849484f75a41e222a7b3c43b091d1c569a887149ec704f40ee4f478052006c31083ac9c6f38dc80f4f418cb60b220a0c14112fd3cfe4178779111538ce034806720964b748244e31a0320f3c80b4cd7a1ba0f3c86f41dd8282077466b806900ca38c47b480671e8e16a471b8f3e99af077403480651c62335c7b183cf1eca15cc7b34cd780d207747b38575260907761e380d3018207741e583cd1c663dc47b68cd71ee938ce0ee8141078e38cc9498f409e93089444d4f4187963d242d48f409e93019c7a48e378446226a719c1dd079a0f2c71984f71edd38ce2ba85731ed507760328e3703ba38bc1e392931c660f240a38e3483bb019486d41db83ba076c33350db8ae615d471a83c91c650506032856108fa436c0a093051c654c4e3d8921f22a2488c006925c8283158486d847d078e034c060806900ca05042498e9a8283436c1e380d30182124c0a053118b1e16b2960c6770cd6135a4c1d2c11ccd050623e92c901a6034403380651cc6050475384e52626260c2d986411d550506032847d02823a12987c0d10182188c15353038a4a157a86dd303261e050423e90db079a4c1c988531584fa4db2988d0db079a4c4423e83c72592034c0608067092641442d4901f0446228a86dd2c921b613944c850db88fa0f1c86d531389ca137c4b1869325ad436e06980c100d2436a988c47d26224c4a86dc49321b54c4e1e380d3018201a424990dca6230f34987930308fa0f1c06980c10282124c876530f88fa0f1c06980c1261e124c7b645df8ef20b322edc5df0cd6176a987c47d078e034c0608069261e124c7b145418a8237ca987c47d078e0f3494980671e924b242d48f410446228c983d1650d414c0e23e83c701a6030498184931eb54c0e09e847d078e034c060930700d211f41e380d301820f34981530ba17e4c261e690aca60f124c85a5305878e4a4a958d2a925614c0e24990a69aa311046a8484f909e1ea2980c40f0c051bbe37783b6a5fb06748e252fb905e1de4163485380ca01fc04288531c4610dc74152f988fa241a97bc0651d15105600b800708294bd637d91d9076135ee6bd8094a5e7188c36d4ce9856233a2978c77925db1e7c974c29b06b14b86034806700ca398496fcfed044e40ba96ec06900ce01941e483cf1cc14b6e11082231cf543be06780691f6a436c16a85b3219a23d487752cf81a6033c03492cea5af01a424f84d6a5a316cc110889ea59f135c253855e9acb17746b285dea59313f4961d1b501a6033c034855f0d1e129c26b52c1844239f295fc77905914af606880c105554aee29c86daa56b3ef495052b180ce019472f902d044e3faa954c22504463ffa94fc017076d4a6e03480672533163c2ee5297844a41da949c0d30182124a6fac7010f620f2c6fa529184e220ea372c6e504154a3e8bd8354a51b19dc33d81eca5170754944c27f04154a168a583c4a50711b41e2527f8b2e182a93bc5c91c1549ae21b923b8702105a91ac10302f60562291c52319a11c3e8c482168e1b0c1411e870d02ae0014009870e8e1b1cec39c92d90e1a20a40038092a2330c7c88c51578a220572387c26f0e1d4446076818901490e3e254838f0cf941d613b820ea0bb068c09744078a6e101c6b3502981d601ea812cdab0d4112162798583236a12127efc31b1fbd40060338219005a036a7fac6c106361b6a7f4c619084d3f2624f8fc78d2e19f27e0c6e122ad216e34b885b1f093e5632c865b24d53e1625385291c26136a7bcc65b0d39381e2d680591c0d3d362c886049e13186404887670f8610b2781c69709a1211e42388029dff18a42c385f69de70c9431280a304cd3bb61ca83a5006d3b7e27f8dfe9db7014c0564ed1811634024b7c68312dd39b681390390bea410a72dc2032081393e2c783bf0bb939167ca902d05aa41d26fec68b0b0e44424a8c08b0c0e0334065808b1a05242e016821691a746942b348d189ea486a462c5450889230630c8950916b185c3b648b18eda22b641786a090b713ec26a4857a4ee0bfc4ca8857116a234c45881c110b6242c1b582b70d121aec45688c50dc22342456c689019a02fc04580870ac249f430688c9117611144bc88c109c222b24bcc39d0925242e15b86890d76242c460854111763fe4464c08b1191242e42d88ad09c2073c46248ad915a047447cc2c90f0220e434d48c98c22356446448e7810e188c13348d7905e1a7245ac857116a234e19080870c46) (q (ReplayFast.packedGroup 6 0x3a141519290866b062c0328e991d0a4a440a08e3b02020654151ce890ae611f44bf418b8316039406f80990796019423883c7054641ec19a8f068547062c06f8099079a0f1c06980c10546123c249843d0afa3c5a151c0990796062c06f8f1500ca11c406880c100360aac15381c106ea0db412d80a708821b6a0c5c0990796019c0c582a3207642e498685a9201d0a8e0a0803d031601bc0328471078e0a8c21a85a9256110d67b380d301a2030469e848f09260a9c21c8fc0854701a4992930a831702641e58141007a0f1c06980c100d2019c02d86fd05464c2c8208fa3217215f4080848d085e42cc1bd818b20cd0a8e37d91eb0dfa02641e5814100ce3a649488f9d207604046af90a10af20a8c2b98195216d0a8e0a0809907963e740809291078e1c8491b803d019e00a4012801b086a0eb445e84b1097e169c78a8121266605e41514435819e00942108435086610dc78a809502f205ec151d13d1faa0d9c1514579828202641e58f9d0202019c81d86fd007a016c857837b031641921abc10124b906560d2925c813301a40ca809921590a8e7fa816e81330a8c03481950132019c81b83c71eb2429c07383570df64c342d4900c86af065404c814100d23e6c08083c705463d6485380e706ae15cc85581a5089a15ec194857f0af2019438d80c1003647ac05a812f059e213c83b91e306c60c0c72386db265e0c7c18e8fd3014a46a40bd8f12909f01a4033903700b60894138884e8af701a47cd8067206e016c176909f04fa0b54428920886af065403483c71f360a8c7ac90a709ba019c81b92c908fa25ec2bd835706520b54176890686af01a483b909f06c624d41ab8901a55e1a822bdc09900d206541e382a31eb2429c23e80671e9240da151c09900d206541e3931720964a4a0cac0990282044c1e380d3018201a4014801b1c4e051c0ca908b079e42248468ad500d2019438d83351e16037c033902f08420a8c37e930d0b52400a151c0df00d200f491b80970b52417c8014195828e0f1c0a08099007a01a4032871b0182006c0728e9f02020a8c2bd83351c66089413883bd0dfa1c843a385a91c62075469f82cf117a110422181f9047202940ca86db06e6240245ec0c10052006c05383ad02f222f22bdc06900ca1c6c1e380d30182006c4988cd71c7a1234689857a85473a7c08080e502260f1c06980cf018201a4033805b0546335c7928f21209a436413883bd0df61bf48f592371abe431c1af8d251daa4382790c02900363c7e217911d1bfe0eb2151ce9f1c4e00f41e38069054638cc11283bd0dfa1d1c2d48e311e463c7c1e78f209e47075412181f88547044c06980c10052006c1518ad5891a21841d642a395aa16a41514ad5885e1084072803d00de1bec37e92370b522b541388f870ea23c8a7c3c069012e4cac11e8ffa9e4701a402d8f231e3a3b560d291fc9d3f039401e806900ca1c6c1e380671f1e3eb411283cf1f5601bc7d786fd246e0cd476a8fed0842025c12185a91f0d0cd606980c100360cd421e8d129d3b06940974e9b852e0d6274cc3c71cdf3d64734d04b26091eee11282710f75391e06880c10c460aa271ec3c700d23d9c66b4e2786de4af24aac1a32629249606780c10a8a2492498c43d19ad22f6258812086d7150c1d64093a46e024a151d31b00d24b840cbc22320050266034806502820264740418b81060764373409980d2019404c81471d3902661e380cf018200a400d84dd032e12c426f84e3075a062c04c853d03a20bfc4bd40999e8e0194034871b01321b6c1b9913d04bf15dc8da409980ca01a471e810100ce3984067802506d64cc492e872f02b60264723816f265e0c0c747827d05aa0ce204cc06500d238f4080925d0e5248dc014801b075a10840338e610182020404c8e271c1210f40528e991d3609642248e771cd203a48e24099808244ec0bd8099060608e4193418b878e065c2588029003601a403283ad08423d1c27184df1c7a040408980d102f2151412f8e270082062c7238199033a0c9492e8729246e025407082a28317137403280690e36062c36d931f00d2019474f8577109b4b0c4bd425f878e00a400d83ad0a8a3d1c033806900ca398471e871b1c1210f40518e991d36021422483711cee09c40749143033a4444723419780ca01a408980cf004a4cdc4268e27032e391c0c48170832f01940348113266e213471384dd0e360f1c060801b032e029c052825f0882189403484d90a8225540a9891b063a1b6c1b985772279097e2a0886a832f01940348e3d0202067492e87290e42213471384dd022605e409080451ca6030412f806500d21c6c06880290036065c0ca86db06e64a7473b8df312620eb405188bc909b01940348e3d020239bc723819d109a4cca737c04100ca01a471e810101a2033c012817102f2048438f872323d61c2c92e80af012639bc11c823d05470a8c73b533789ba01a46ff84d90aa64b244acc95909ca258a999c04102f60482997c0cf004a4cba998c06500d238f40678025034606747478e47265f062c186816ea5bb00a400d853b25b939a613882771cd14cb634984daa657090c04b530f8a9a1f7c3984e2fa61e0dc695e836986e20da20a0ce2f028e050237bc6f70d414ca603486770cd6136a992c57d26093d6e3c082cc9c5f38bc1e381411eb3) (ReplayFast.packedGroup 6 0x474826c88b209743a41ac502f86b24abc34e50298d1a462a80bc2a104d5403e1588dfca01b368c8b88754a00718a464f4ffb8c920d627f6c47d18d93f4e06880369e7f3cfc34f4fb59b561a7a7d6d16905913eae33f868116d53e760d480da8617198c1854f9b89be13845004c6b89be13846354f8f853638327c3c68f0cf93d9e34985ea9ec745ac16648678016219a7accfbd05993d26083812c9e8f06a40e84f23896e3c8633282c89e371a7c59a4f1589be13845ad4f138d6e2e0a386c2730e1920ce35d88329beb039c6fa485b894e216a785c44d23f53bde2788ef69ae706946b94d8184f236020efc0e703bd25ee07c897a9dff010c9954ed58342455a755c0fd23c93a7e14291f8929704144a5482984f220a240fc451103d15460d38550902b018c40a48138076204a719c5391c6510a629a842895ab07a456a4579836215e20c6c1b103190cd643083349d33187c7a64e898c1e3bfa396c0f50e5939be0d988f49b6714e46d94d1b835a346a21fc0f1087d0b4e06f82d29cd31afc360817500661af48e580d7226606bc01c4e478c36181a291c1b10a45097e2df825e91a31b7446848c98c32232271fc04720510bfe17f92109c7b0e0420c4e3b81b2106271bc5b3082938ce0b4852c9c6314ac717c67b22b9389e04080831b45093e478861b049e2632711c7670f8610aa6b5c6b912e5231e311861b118d10a60b4884e849f18346b5824f085117ee0f182168853188c466424f8d6e1a0c04280830bf6021403f8083221a093c32387670f8610a26b5c62112a535a615c82ee9a7f44942c14d258f8a2082689c4fb09b1335e141821c96174e2c00180111ad52b56171821a92f70dbc0e8495983c6086a4a6c5910c3616b249cd1bf0c0924d632991c10d4124c60728414924b19ec17946e5a36e01c220ac4150dc9241e0d9855e91d3076483a48e180aa04b245ec6171605228e78d8fdc913714ec262485598d218a463648538d2a163c2eb480781ea0aaa0eec1dd1d52201c75741dd83ba335a2bfc03b0afd148e087852290a303ac6b4484f894214aa426c1b11d411d2633e89210c77166c01b4639869e0d3418d915c8b4f170c941457f81be2c2a2bdc10f0a4e33420cbd2df044a065a2bcc467260515ce30e859d081a180a2b5c6930bad150631c80d90c75097e33586710cee46240c5c2830431029602980a48283487c1d840998b664a22005c3c702820264005818b04be0f341e58e6f1f69097e03281131c820f2412f8e3e897f1bec03744798e161d240fc44438312029a21cc497096910d60ea901686e3044c430400b8016062e0a3818a86d746942b6418d8a4a05c202dc89310aa0474442400b82820264033805b079a0f2c005818d1ec641440e792bd212603941de822504e21bec8f085a9203e34fc0ea82cf21de082a0c6d04b00174c7c04c818d109a0f1c02d83cd02820f2c00581010316019c964856b10021e9c982905106e224e41b58e2f21260ef437d91eb1abe0d521b8c06720a20dbc849822511450dae06780c10052006c0e8892506d506361e380d30182124c02d809907960f340348f6309b21524983818c866b01a426c80d3019e0dc20c6c06720a216a471b405b8282044c02d8335078e034c06780690052006c26c818d075a0dc66ff855e866b026402d83c9066a3d8c0a0818b06e210d403380651cc6034c06885a91caa178c89786411cf24b4475544358226070c430887b12c60474474437180b6050408984e310c2259a19ac14100b6044c12fd04b078e034c060848d031b1504964895909be138c4bd405b831602640a083c700ca39a4753844b08f20cd412f805b03460634749405b8202019402d812f24121ca403f808500061c847158ea3086e22f212fc06501a203a4221418d878e01940c692dd0282044c0ce8e4b265e097a19ac0cf059e062c0a0810100ca39a47538099089610d406880671cca0b541a68e92831b033c03281410226062c08080991cd23a9c22583351d2610d4068818d059e0d320c6c18b013239a40328ea702820404225843506e2044c19a80cf0182074421c847900ce3994399805b2412067423e92c91c9624d44bd818d1c5e238444d8e7b0442440a23cc06700ca39940688271088744bc73d437180ca1ccc23f847901c603a44a68e2b1cf624942218370866b019406780c1086a074421c80671cca1ccc02d832904fa0b540d18335241211fc23c80e9129a39ec4928370887301fc0408e2b0312392a21ac06700ca399402d836f06be39ec749827101d20b540d1920905f221421b6c3590ada1ff43d24335878e019c36a8f47098a4be4151c66d0cf60bda12fc25f1be63d1a12fc0650e66097c36d418b828201940c592f7054601142d48e50854710e4210843500ca062c1e381411c76040474c92911d0a026422582a3034a0db473983350e5248dc97b80671cbe11c406880c100b613c47a385a91ca20754373837b1d0610cc21b8d471c46038c9718096887301940c583c7028238ec0808e9925223a1404c844b054606941b68e73066a1ca439092f708e200a400d83ad096212fc2d385a91a8e3944022812102f213fc89e4435866a1ca4390818b00ca050471d8101078e01fc00188531c46108445e436d80ca38ec0338e5f0052006c13880e9228613c4429842107590a8e0c580651d32))) (q (ReplayFast.packedGroup 6 0x197c32d8d9e9e373c6c308861315ed3c6e63e86191625396e2ca8593277d32fe18f93d30c4216b41cc9161277d324635c86b7192132ee30b937a99331a243438bbc86c3457c26842a9a7aa0aa49c9836727a10aa69ea81691fbe0e7c8b982a9170a2d5465d8b6c855318849ea816907524ca49e58fdf0b5a0c7c9f086f9067a340c1cf917305524e746598ca3193232dc24c93e524290aa631093d502d20ea499493cb1fbe16b418f93e10df20cf4681939306c20e7c65f82a89a071a4c2ee85d922be340a65fc683279232fc270869b105e1f4442284b5275e19746cf4cbfa7b6126465542a9a2e60aa465f86930bba1764681c3c31a0532fe5e18a9d1cb6327a65dcf1b105e1f444228b76993332cc3418bd1197632648078cbea7974f741cf85eb26520c7c04483990d2605949e5867b06214f9626f8c6ea7b34f6464d93e389ca316a45ec60f11794f860ff82bf06214f7e5e884df17514f769ea836727254f6e91e93d989c2138c633523da47a1a829ebc2b10d120b6a154c57905514ca60b2816102d202242ca859322964ca49df53d58dc64e4a9e9c67922b9307e60f8c32a7a30c7c18a4f158d0e2dfa654c29306a53266654849919312d565aa8b5b16f6137c5b54b55a7a23c542728b54a7a32d642718b68983f139460f53cf9776138c5d35233810e022c05f80cd24654f369de8310a7974ecc9cc914b00ce01a4068863f0bc14f26344868717a94f1e23d847d16a54f1633f876c8bf3161c31485f896e71ae435b8b72a78711ec3254f679ece19f2994c55f265122c633f88b096c718645b153c181120c527f4c7c51fd14efe18f93bd006e05948ae53bd857e0b0401b53bb8112021c0cc51a3810a468a9dcc59503d945be341916ea76f1adc8e34cb38d721adc6594da5907236929dac83f0fc612229d9c6c1057e165433e539b8c1e4e6a9d8c1131f593c867908516a75f183c30b8b0ca73b183c9ce4b1d963a18443098afc963b2c7430c8c86a747178c35853918c1e4e429cac617159d35a634b8d68a71b0abc16350bb8a8242ea9b9c2b1151e34960f982c68fef349432542a9a71a36cc58382a90c264e3435b868307ee457c9ca87670fee3a2464f868d26e54e56154938d0c261adc34183f71926328c3b386ed107e1fdc41887e31d12327c2c78693272a22745e153958d820fdc15c867d071e125c9d1851b2726053499986e2a727188488c53738b1e178c9b9538d88524e329b9d1a50bba11a49b94e01823a05fa69ac6b919690aa615483810d060fdc69a93911db6106422e8cc1145e2c7c644847b272534d6154939508660e7c21783a919824e6c6508683275e4c6c0968a2f18da3fb408e84df1a6a38029d7cc6d196a4eb626f9358a75707cc99d4c6b8d124c12154c381272a4e8c6d98cc12736188488c839f19420aa436f8c6b196a4d6635c935885530e0489980c701b20e7c1548c4f163e10bc34182971fda4ea66e38e0ca74f1db49d2c79f06b14e8e6d9841ca7434e140c2464f852e193a9cfd331145d4e7630b8b1ca737185c58f53998d8200dc15f8748a72f090c1665395a71a10a434183f7074e33049c883a31db6122c6448b1f145e3fb49c9c847012234629c8c6150c2e2bea9c7c68917ad4e361d3938b870210727d6cfad0caa197c47c5387a2061a829c2c6830e821d148b486c50cbe0b229b7c6c126dd4e0e1588bd8a7031a542cd867ca6ff1adc3764fad8cfe3eb29bec29323014dee33f8d9ea6ef0ca418a53758cf20c429b8c4950d354dbe15c8fc89f5b4c14376865b1f594dae982868714554da63498748a6cf1404262536589ba1312702c6831c094d8e36082b90d2219f29b0c6130ed946068c0869ca6bf0e349af4dc3823a370a9afc4fd09a14d4e3c09352a2331b0488c535b89be4d6624c9214a6ab45a49a9c65b058d10ae0bd842aa6a302440c24fbf9f7e12ea9a7c7e11059199e158868b0ccd4d363438b309b9f16b41d48dcea69707bc2d6534789fa4512781c4a71e05149e293867ca4971a5c92552158d02485296fd2df0d3d4d163a1817ea6871a5c26a53418d0e1a7299fc05101594cf62709304a6770ac41634f5b9eb61b1299cc6130c222ae2702ce050d894cde23480daa6670c6c15c833b0625388e0488e22a6631384997c11d1e454cae02880a69f2b1384791cf951e454c9633284b8a63f07bc163531b895e05b42955317811a09aa986c77f0f021f5c362865d09714c2e08e93079e4212e2982c6831b3d380670084baa6070e1c2328418a5f701341fa4519829a146297cc1a903560c5297bc31725c30c440d78170a5bf0ac497d52dd8b1e4b46349867c9b5b1b046d652c781ae0d32961c03322654af61908f0ca563002c4a052af835e0d2a94ec0f700f54a4e93d880ca52311f432552898dba1b6a918c29106b14846963869aa41306d406d4db9905e1f446dc51fd8d26134246bc6b70b0e1a1c41388d6a3f7138c63051f98d76478e3419230a38b12ac01b4c6389c2138c6314f238d3620bc3bc87d11e4546fe07d8492a3534bec3504487890e160a7a0c76d0dda20bc8b48f410d3946962f1858f22793d667ac84b6a317047416651719c0212e28abc47d06d544f634685d6a27745a41665111853626aa881c5df105d43be01b82c1215712ac33e50899eb212e283ac11d143141962558110a0bf) (q (ReplayFast.packedGroup 6 0x1dc472d464f98f632c45888c4108f618a432747718d221dc272dcd3527221db440c8e5b162247246204e5b9a6a4e443b987eb0eda20648ba91d527ba472457f4b63997e16345b1839f22e6183c69a86831cb631845888c4108fa0a5c7064e5b8d061db440c8e5b09324d6426f8bab201e31a272dcc3923922c1a5b1ccbf1fda0064307831f057247341d48d350d0645cc5b18c9312e2396c98f4b63a2ea4d643488b62a63f1a449b1849716c6485265fccbf0b19340e157931e99970064346929b0b1e0c7c310854507520e7c57085ad246605841cc93bf27c2078c47a85d886870064346929b0b1e45cc18f82b926c647341a18d0f02ca332c2c7936305721a348b9831f1bee1b3c35686ab098e1774172831086870c7c15c91cd2536163c31083a90b5a0e649df93e103c60d0c6814cbf9a6a1a0c65f93910eda20646278b1f19120a5c23d8652997f0e7c9cd8d35197d4d2e8ae867b0a5e4ce62338e3ca52331dc6498c9f24730fe474451d598624f746204fed80323fb42f185e90b1a183c35b86830eda206491c8af323aa2c6a91cc6b70d061db440c91c9184e312c8eac6292521472614b91010c9a11f442a5175960e1adc3b68819193e30e431490fb852e19327f6c019054a17a42c6868321f64e442458cbf1fda313c58f82971b8d43ee00c82a50bd21634341917327261a943538ca122ea43ec30b8ae315de290426f829b20f945d66278b1f18da0a5c26f8dcca1f717a465fc76d10322c7c7f69101189d163600c82ff0b19205e3f088168b1b1a0c2c68f1b188e330458b86b719671db43cf8e9a83b74f4c0ab81da8b1b1634341801919821adc307876d1032311c4bf8b1715c20a5c2f1864d0c5232f2570c5450c420e7c1d49233197d28f6570829b1479163600c82ff02d2329c0a6868322e6163478d87730fd633046598c9a9997332c6e4c6cf02ed332e2f1858f0b5a37dc77683bf03c61772659cc8127ba32aa3b8c4f9055116360b48ca70d0600642c68cc10c1e1db4362877310321dc43f58169075218840a68089188e25fc58b8cab052e396c6cb8cb30c5217d465e90fb0bc64d2a659c6170c992d8e26e82a985fa1ac200ccb1d170a2d8c8b9801905522c747d58db30a924e447898b6d16eb13844694b6396fa2c760e0868316c62dd415480191b662e042a48b1d191611ec8ba4b818d6e33225bdc31f02d2343a5bacb6319852dc6233841896c70c7c00c81690a720aa48b98b7116ea0ca45b193910d062c1c65093b718712dd618f816906292dc618f81690d063c6c6238cc1162e1adc14b937722352d8e2708f2302262d6e9f48b3380a60662596c6b70ed9076e7038df70a5d006600c8b770032076c5c2469f8b1e1a7a0edc01922e62df45b684e122e60aa400c8b7116d9055e8ae82bf05823bb200cc2a902ae00640ed8cb692fb15ac4a5c28b042d1ffe1df83f48a330ac48b741db996614643ff8cc909ba12643418b1d0ee61fac18f93e5029a252c6459117270615240ed8bd8929732cc58e87730fd64f940a68d0e8fff146458e935883b737f40ed8cc68a3345cc651401985520064655851909c24e443418d350ffe19646cf47ffa722138469a92148a3345cc64940198552146400c93911b911ce617c8de68d3f0efc2b541db877e1a4c71784d08033330478d86b90d3e1ce434186b90ee61fac24c848901021bb48b4883f0f0605e4181894b12fa2f4c158868905be0b1c8b781db008a006239cc6831e361bb48b48af726e62ec234fc2b90d721a0c78d87730fd6330424c831f0ffe320228cd17322261ae43418519160e2f0c15886ed22d20b1c0f98a9c8a331a7c8b991130d721a0c18f82b919420fe43b987eb0e7213745968497268645742a48518965b0c7c3ffc489029a457239cc6830d721dcc3f58d0f029a4754244469fa2e631da2c6d1731935006635c91170ffe12240d0858d020600620abc2a902ae2afc8b98b5516c61ce434f8b6516b62dac5ba8b8109320fe499c469f82ae0aa48b98b630e722afc5aa8b731f561a7c59991c916592cce55f8b731f562dec59991c9164d2cce24c9339108a0fe43eb923916652dee55f91c916511a7e0ab82a922e62d8c55f8b5516e63eac665869f16551ce65aa8b2f16f62da439c8b6e82af2d8c1548156a60b4c1425a533988ea12d421393058f861f528eac65926091ce6344873882af45cc8ea815726722c7465b93ad18dd4ce69c89338a7971f44422533989c234d46358bcb1b9313849ac4157a2e6475478d81568e7337244224157a796330a00cc1570e7200628eacc9b222647528b2d1650d35475665193e31a6a31ac5e15113a22618643088b02a22731cc3098af49fd3444c8ea4b63a2e63fa45aa82a927ce3eac55f8b7305721b043b6882f16e22d8c5ba4b71957e4d625b1d187242a4f545b84abfa6722d8c55f53eb9b2e2d9c1fc8b82a7cf45cc5b64fe985523fa48b98ca3063e4f9a9f4c19901da02a29f3cb1d0d0632cc3b987eb057245740a68cb727cb365c64583f9199135a619d8d68a7bb126424453db804200d41d64ca78d721adc65353d5892e492a7f4c2a91fd234d43419391279613846cf93d18cb248527f4d1731a6a1a0c1548c772722324c62d8c9b160e32843b9847507f23fa2456c4e5115934d635b8d34a797319c65584e326b14ca66d28781058e) (ReplayFast.packedGroup 6 0x508401b5425a84a3142a1fd035044639fa48cc697123150f609181108e3307fc0f193f6849b08bc12646eb8aa636c216cc71905b21baaa1dc23b06a550e635d86b7183550de35c86bb182550d630c8613185942ae34990aa97df022c5f7543183660c4a38ac6bf28611c2638c80390e2a1c22a19c32b166950c68438fc6a7db059c9f64fc7894e3f1aa17c1730a5935de143860485b30b646bb4d1d83ca34726c6c0311b1950b68278ea3044a423a5f7c381006d2fae5f58bef09c630025f5c4e117d550ae2fa8232a8534c7401c53cf871a105a0dcc59103712e8e9e784e517451dee3bd82c6a59b3a1c83e822520793eae3418faa9b034fdc6f38d1185120862321c28d0c85040e0818d11259a3602a13c46b0789509660e832b17b1508629c84af02ce5084a11cb710a5d508629c8b910a5610640b3914a9753058c2954ba397462e9c2708ba8a83f186454a541d88ea10b2a0dc695210e19f2904d209149550665378a7f06562a229f9c1f320194aa69f98e5125523faa114c1f304512fae2728beaa82f07cc3aa541583661362a09ca9d108a2a92a08c0c501860d2aa07c6972155501657684e115d5367e33f93c91b3d421e15d9086a7df019c06893ee95e32bc458a84df1609235e33f88d6a7e750149f941b983721812843c2bd006d1236230848ca08f421c74a8225208d50361458218a1ab41cc86a83051fcd4c660309318a817196425a540988ea15b2a03d03d2022088c7435405844e088472f54039d1641fca00c22520814ffe77693fd8d2e12ac15e867ca7f706640da8cd0a7eb4f649fa53f9a686136425483c4a7ef1a5c17953df98121d545b64c21814623125e0d3df1781307e60f8c25186e137c6224c1f983e138c2708c20a7eb31bc65184df19854fce81692a91ce54fc616189209617018c58553e58a7e4a225f9c61517e548263aa8a70a3f70424085867c9bdf06fc9044b918a7214a23fbc2b305622e420dcc61f0b224fc42d681fb03de01643048381037211a404583f70c4e058419286bd23f6103c29c8def0db61b8c9fa8641225633349f280d10516099c01b808d0d1e19f415782bd0fee4fca7fdcffb0ad11fde9fb82c70ef21e7c1ac87f705362a529fbc7f718614fce5e98c15188e32f4554832b27e54fd629c85910d7a1a3431b929b0cfa00dc084810d033214ac0d68d92a7cb06e430f83250b2218248fd840f08d20fdc313912b04ce02349f28b7ca7e7080c82353e58fee2d9a8fdc38108d247ec20b47f788f618543fb8dc0838f0a6c52c41b98c3e4f940e381b8a7e3187c2d493e4a7df033c1a582eca7db12bc29553eb89c62db22acc55909b5177e2ef8818a7cf18547064f159e2a1a720e3cef3050e071c15553e5864a09a4131809b016506e630f85910c1211a404581fb03fa16a41c08417037237be234808b0cda12bc01b80d1253619020dccdef0c6e1a4c94d81b89bdf14fc234808b0c82034401b81671bdd4f5630a8b669c6318547fc4161864a164430f860502c24f540b485391c620c5414681b31a554f562c8861f0c0a182423493d524754f7614d86f4a7ab05842c8861f0c0a47ee7798287257134168fd8c9282c3164430f86050c1211a404593d502c219bc68293dd0b22187c9f1c6090c0a4f86234923aa7bb164430f86090c0a11a49ea81610cde022c19280a307523bcc2068269277a44ac2d4929a9a0b4f5419281690a7238c418a8cf319ea4a6c2f292b086cb0cf4682416181160c9418b831102c205a419e80db0052105c9c983651de54f56192809b0542099a9dbc1690a5d4ed69e4869aa75b072400c53838d2a17629b9c6b719414d6e2a98db28a2f145c41f45058d1a1b7428285e70d554c7e158931f18d54d2e87e8352a63f13748ea84c4a52713845b6463b8d6e4ed22ccc5990c751f3e3e784b6a52305a418944ed89da37ca924c659097148e633c856aa3ab044c8b751c989de37ca8bac5e702ed403e3418cb29fdb13e43584b0d8d721adc5864e5b9cb60d52411c8230ca5396e87482c89bfb161c34586291b93080c2db4ccb87f2109a65fc563084d2b8623d8e0c8d5b135426b846b0abd076e23b842682af0a2c38740198032076c9f3401983b62df40ab816903b6006465f93930dbe4b2457085e30d4a17a43564cbf82ae0c7c0b48539269636ca541c47d126923be34392931d11055e0ab81db16ed163614b82951505055e2c6839f03b645cc5b6858d272234d40ed831f0d0223cc477883f0fc64fac0a6815696c70a543264b1d852a24d2410c2970de91ab6152854117062b0c5ae8b5116fe137c14b8629213516360ed8b7d03b645cc5b681db0b1a2dda327c297249116362c684df27364d622c6c1db16b9145e3f1851683b72c7417f81da86871ff441041db803245cc18f8fed068614e40b492c915c2457433d866f0a5e022c0ed86cf0d5a051c35543439a6a3fb42c68683003245cc65f864f0686332c9c886c50f022d8c5e58b112676343e0f98aa496c7163c3418d3527221b143c08b631a1e2edc99d81ef1b9216b25b1c68316c6343e1fc884696c731dc9ad8c568c9f32fc69a8fed0b1a1a0c00c917316c64e443b6883f10321fcc68792910c9e1a0c9c8876d0f3e12646fe8b1b1d36312a6fec683107e1fcc6fe82b11cb537f641f87f31bfa396e91c8bb69a1f45cc18f8d0f029a)))) (q (q (ReplayFast.packedGroup 6 0xf2c71b4e3d885e38f2aa8c52522bd4db69b68eb2aa9f487c1da554d8c8e3b3a2ddc5c10b7543a61eb85a6995332a48748d24981f1adc607554b989630641958bd4aa93132c263867caa8f2b9c568832b15b5551626684cf2311550e61c8c4709c23142aa0cb21162e13845834efb863a3beaa9fc4e11696138408e89f2aa7b30dc4fb811d169d54ee8438de6975314e45d44c0f8d721aec607552181065482a9cc729245620a2913c0df244d54de027812caa6b015c0965533a41a09a2a98d143262654be00a83b09df70c5c0d783108fcf3c3c77d8e2c8a3f06c428f91ca8a2b12643f385149e97157ca1780da9c733d5471c82251e9554b6086816eaa572f0c604832b1871517634784ef0d55094630c8250a64b1aec5f8451d81ea53d2219c4330a3a52da968c11d264a45ba31dc6110c7524de24f92d0916f0c8404482f928ba215a432c865116d24ce23d856c925f04748b7486590ca24dc499892f122a08bc0458087011202447808edd07f2054c49355298cfe4e9aa93c08b011250bc29886d52a4b19dc304542f8d7e0334064808b011250baa91c0870d9e1b4c134552184f24952a8fc2170bb149fe045927e9317183ca86898aa38f185c8e3551d812210b2a8dc2ab11cd546635d93a6aa2f487c1b352338c420e7c919551581120ae418b48158112205276ac089063a0c5240ac31b06290ffe40a83ff1da9373e3108dceaa27384c6a18444aa2300d401982c2a95f1adc308876c9b1300cc2568d89295e14a2a87c31d27990b062c88033058251b46ac831708d205b420b550d81163562a85c31d181a542613480ef014d541e35b860f26f5541615a81150591540e33f86f4aa030a3430254ff88d23332a7ec5491bbd53ee99a85d8a9f3040409954f788960ed2444c689111153d6026807aa9e713845be533382d24ccaa78c54909a144b68968366a9df10f46c24d7b81c60d9c2118d7aa9db48dc04a54eb83460d5a64bc689192d12162ab8484a9d31a5417b54e78b2e18126e4c68b1b9153968208fa305aa4292a71c789045153863f08776a3630cac8d88352a9bf0cac35d911aa9bb0a24387438d871a148489954db909a14a2a6cc0571be5535e35c86eca8ab188c2d6543188ee194a819d455006d318e2378c629c67103c7194ff3836250c272cc4a7279d260e7f989831cb13fce7f98225044640227f9cff3044e40caa6ac05d01ca09bc11854d3806a00b40138021063e4f3214ec06f044e0a72a68c49f289d533e35f85350db503ae02380eaa99b50a41c080389baf127c6eb54cb80ae2182293c6c10a4e4572a64c61f062a0c4433c810d031a18229a4c46f2691531e121801700121d3c3a381f89c6f116471b54c581be01caa61c68b040651caa60c0fb0b0552fe340876ca383470432944798086090c23c8efe9217242c06d4efb844a3bea037c03f00dd52f601f8070a9770894a3454b98c6e1812a5bc46724751dd62868170853b1dd414e406f844e01baa5ac37b08a20ecaa59c03b00e138f622e8e3ca9630adc18454af836205baa56c08301023b729f8c03500664fc2a55c58f0bc616b2a54c011002e20eaa53c28705ae44aaa4ec52f267214aa670c61b1e990b7e16f949d00be3382a52c40f1b11528e145821ca9430c6c295852f08ce0d9418a549fa8f626caa31c6dd28c53fb63478feca93b0b6c16f81a324b9526e2338416a93319ec33784d4a92f104c29454958956135a1b0d14706c1385e02c8bee886310c470b4e4981ca03a472454938b6642b2498c27112612a463078615152152460d4816ea91f189415251cf8356473a1edc05d07b552368c4821a9107021c1308882a917172469c5489834a0d5a1b3c45106f60ec21adc36706b61b6aa43c0f108ba10c40538023082d51f6a3e879e909f14d4427548581ca01caa41c70100e152062cb946c908f1854423431382d219ec189547f8656461aa3ec78b230d51ee08e888aa6cf150c0949366a30f0acc184496792ce250600583a3128112562728495230d259ea3d897f28fa46d42a4868512ce4dc62709370a8fb1a3c4c8547b801613ec4a051c1a3821a72a3cc0670cf219ac17954779cbe16cc74054758a6a14a290ed21d0d3551ce15b832b05b551c618e8310a8df4dd4a36c61f0c0951ae2e9940c9beb112c6fa54638d1e518a9dbc539276d303618e8c0c9dff038477f4eab87ba3aaa375c5330dd54fb629c93eca883188ca20545f8d221b7417e945ea5df0a049774d4581e23512656c27719594c4e02f9312a8d31d4c380806f000e082a9cbc08125f9480e1239396a097412c95042478d86091c90193a4a72f1db4376879f22d24e5c1ac5467877e13ec1fa546585420a7c06d546389ea1aaaa30c11d2541517e28486aea2d7015c1d64daba2d64a8244dc4ff1135325e6d5869c98c70a1c8f84c5998c631642728c96990f183c30a8c86a8bb0d7418a50178136405aa2dcd77054d5166044808b0a5d515e26b942709a95156843940ea8a719ec6f354518cda19bc0884d2b863e022406480cb1a564f02075c0eb01511c36070870ca88b14e4a224fd381963f4aa27c69709ad513633c866b05e1512e27b92c0a45f14e491745d18ba219f2a24c4990971511e0d9834aa88b2e442978d670362036a5e0c6950bb92e8e5d18bc0a887107401c54418b2a07ec2d6522fa45e) (q (ReplayFast.packedGroup 6 0xcc9ab83c50b5e0a049bc91512976066a420c0071d8e00cc9ab83c5004a00ac006884101fa107c6919138800f00cc9ab83c50b5e0a0453895451d96132476480bb1c423c2c9bc83cf1d7a1cbc8a8929f235a1c0475c8071000e083a785d5451d961324764828126f21cbc8a891ad079e1c04a428f0b1d715516538803326ae0f142d784ab1d660a0407f8cfd034a113492a8081001e3ad475c810d0b995216a458ecca53f00c4006884105064a7a785c2251e16001c10453799d6603fc09948419d66017c14080ff00664de414182851d723b0475d81a3010621049118a711d8e5214a97c3dd1d9952161e285af20ba46f68de88e8a6f30094015800d26f14bbe1e3882b1d994a7e9778ecf0ba60862832c283006220ea66ec2cf04351cee15e90648e6f337410f43338e76056c96c873724be076416a882904120a4c199443599f216cc21a8eb70c8e55647634099a53e02626a5cd4b1d7d1756012802b001a037453880db08c63b1a2e6c5cd0baa19f289bc03104310a0689b826d0062085c89b94851d9e0a042da5485a26e09b401895448ba3172c2e8542ba77a41929abc3d71d994c4e67e81e903d65524764802129163b3c06384650776182c989807b1c414c4e1e78854a5df113c22c84551d8e3b0c762808b083d46deab88eba9013068c40491b724f329c467e807107960f3c7618ecd1d92097caa448098346017c53880030012001401f812f1d6e1cc4905920d0f6a16bc4048ec30ba63b3c8a9c44f0502488a7bed55f1d813c2e11294849abf120c21091290a1a1532691c28724f12c3e58781a71d8255ac6914b0f879629c422c806304f6020c118871d22a21ed46af8b0f0b663ae466b82cf1d6654bc74e4b0f810609ec22c806314e22c3a6afc06314e21c743da93568c6717d43194cff84f650aa40dc5af10363ae414182ab054e0c843119532903716bc2d98f7d1d9d1b9698983b081770dfca1380bb0337559c75c40bb88d63acc26694270b5e01940068cfd23363b1c05d8a711d9a16f42e1882b1d9e09fc9cb8ce71d6a3b040268089061e01eca0d881a8177466c763844f1d9e169c766406da35a23a2006c00d19fe3882006c00d078e02ec7638a712b1a3b0c0368eb901ae0f3c7648ecd1a7213242d785c31d963b3c75992ef04fe339c9cb8ec1035e3ad2006c0bb1d8e003422681ad1d95003605d8ec703361b9476081af03663acc8a98ecb001a3b2492e87310fbe3c2a006c00d2b0d1b96ac78eb300da3ae405d8ec714e209f4673400d81763b1c538806d1d7256440408003001a3ad40d78eb31d821b946af55919d9a563476180d72b223b3cac9c5c31a71564605d8ec714e201b475c8061033609fc91186ff00e200148a18eb294e3039c538558f8b5e563476180d71a723b32ac6ceb301763b1c225806d1d7255840d481ab1c423ad476080e70bdd561eaa98e20817702ecac652ef88ae4bbc76140bb817606ac76052ef88b6114c76792ef1d8944de89b8eb8817702ec75952ef870e169a05dc06d1d720b540cd813500da3ae416a827d03360354397815b235a4bbc1128ebd017634f2977c06d1d720b548efc3791d7533ee217848e99f30394538d5611c4128de072806e80db558403645b5aaba3b02120c5c9043101b67598e2103563b040d68ecb03523ad406a806d042e563c1678ecf0eca116c140872f0b6a056c07292ee80db06ac76081a91d6a01b406b80d5019e032467c8cfb03d2078c75b8ebb06320c146f781bb133629c40c287450e861b143d28241146e48c4130406d80da33fe76680c31ac101b60cd80d51c4201b47058219043a3adc67f8ebb059e089c767808304f63af475995871a7a3b1c8ef80e70352454c92a406d9d663b342e28ecf0b923b0c22c8e2100da388406180d5042e078c75b82271d7a0aacac3ce211d7e089c1b78ebc80db3b0c76785af03360b3c09a87310f6a0ed41db806d00220054ac39254ab1f0354aa2d545043156368cd8e2099ff3adc1138ecd19fe3af2ac5c7310f6a0ed2977d2ef1d794bfe1f792fe99ff035c06180d50b8a349c155863d064233faac4c0831d7516d60828081033603542da558784f63aea41dc2cf042d12fe41d87a9000e12faac2c0e707b5560e137958181f23af29abc5af26ad55fe0d19570826f03d414181371d7d55f61bd83b299cf068c02f82d5001e488c92a925f0026083a007c00d001e339aabdc26d05060a1475c8ec103b20b5417ac2f5041d44e676780d9018a113c22c845b08aa3b1c7618ecb1d8a0f041df91390b2e24e42a98492a2730efc8af8553227155162e28ecca5d7075c13b8223041546de8db92eaa3bf33f4225844d1d8655147654b9384de08ec14e8b9323bd55e60d28eb2aaef0a2467e8031021a55dc33e940f0d26087aabbc0310512172caae821eaaeb3afc8f78eb687c30f84766557389923b22884c3e10b9244241e2457187960f3476385711d9155c60418279244544de13b8eba9243248489b556f8c8e3af2ab6c0f323663884aaa8227007e558aab5c35d1d7d55a61ec807aaacf172476655658c8e3b1aab1c0e700e555860a18ebeaaab0f2c1e495551c41557e0d18eb2871b119c1c6555d85ca3afaaadc3d929e948a60419228aab30fc47665557844208947668eb71c42191c1f88ec6aaab3b24aa9c1491d7d38de074827f044a) (ReplayFast.packedGroup 6 0x318c75e815d2ac2388449885af1d660a0402f806d0336562466c81a319ea3b020aec12f1d9e04dc75c800f1d960094015956118c638841128ebc825f01b40078ecb025e3af475981371d72066c14080031d8616cc1a2412f80063b0c09b8eb9001e3b2c0368025005655841be8e211c6e3b1a036c1371d72000c7618eb30502057403683331d9e16cc6738ec1050a3af475d95570c8e481476387570f6a47fc8cc406d81b204dc75c800f1d96000c7618eb301fe02bc5388cf91d8e3af41fe8287025e3b3c75d872f0b6601b2199c1371d723acc14080ff051a3b0475d81a305aa1eba0aec1371d72003c76580991d6a3acc14080ff0a4a3b14042815d06663b3c1468ec103461602199c0991d6a003c76585251d8a143409b8eb900063b0c2d984050bea3aea0aec0d9001e3b2c75980ff015e29c467c8ec71d7a0ff4143812f1d9e3aec3948c17066504de09b8ebb01060a041418ebd19f23acc1448ec103460572199c0991d6a000c761850d0a4a207c7624137801e3b2c04c8eb5021e0434759828101fe00c467e819b026e3b3c2e89589043e0b3c92a81a32aee3b0209bc33300063b0c75980ff006204dc71083cb226e16bc1da87b122a2085c167905d0b6904de0188217026e55ba199c00f1d960094015837d1d8d066e012802b001a037453880db08c23b1a007c031001e3ae40cd82891076003c75c819b05123acc0d2828101fe0cccac49254866700c41a7419b801e3ae4018819b066633e475e8283069f16fc2d7821886673b0407f8eb303363a7490581a500be46da0cdc00f1d720b3c001854901323ad40878031265a086a007ceb3001e0b541f08ec0801f066c75e80031d860ccc76785b3069e3acc0d2828101fe16fc007925487c3066c75e80031d860ccc76785b3069e00341678bed1d7d0d3e75980ff050a3aec76082d5237a3a721a2cce71d823afc1ae92b88667066c75e8eb3034a0a0407f82870baa56248a140b18b66555c058419b99f256247598281034a057607f914281631ecca5483b6813300ac04c8ebd02ba00940068cf90336036c0018ec3016202ee22591b2816302c4760802b01323af40ae8025001a0534019801f01760b3ca15834e81770204759819d01323af467c80ba816302640588ebc813302647678eb30102000c7618281004a00ac00682870baa066c06d80fd1d8e112c97e419b81323b3c759819d0102000c761805f0502111c23484630e3a3b1476387b506f655541d840b182ba33e40588eb91d6617bc0018ec3004a00ac0068447089646cc06d415d99f2026476780b11d720534a288eb3033a000c761828101fe00341468ec11d760b5418283330336057422b844b0a1a3b2c76392750956499a04cc0b11d723acc0ce808100063b0c14085b308b202641a28ebd19f210d44208e2105aa0f8476043458132000c76180b11d7216cc759957b1d7502660018ec301623ae42d98eb301fe0094015800d0e76026406e8a7119f216fc06d8ec71d7a0b54230845d1d823afc7658ec506ba0d141ff409980063b0c22c80b11d7216cc759819d0102017c14092a30e3a46b43da8cdd1d7a555c04c4cdd9d6602c475c88411d7e0b54760873b001a2fb2420c00310823b0a39dc0031d8611640588eb90b663acc0ce8081050203fc16792550b7f000c7618eb301fe0094015800d01ba29c406d8ec708c211747658d731d8902c601880b10b7e33e40c58ebc8b7f053405885bf006233740cd45bf80063b0c01884591d9e0a2c39d821e816300c405882892aba085a058c14d28a200c40588a7119f23b1c75e8761050634f415e836f05e102c62d78ec11d9a16fc2e280b100063b0c767884188b2066e7598081033a02ee07f828124a902c60018ec31d9e1164759819d0102017c14080ff006600c416790651d7a33e410b92cb0e3a036475d91dd0f6a0c140ae850d127244cc762837b076d001e22f8ec6800702ec71080030b5e001c7598281006600940158cfd03363ae416a8ec1016202bc0d2819d1d963ad4235810d021e3a7c75d8ebd03b2089410591e10df64bbc03a40b19d66001c0cd8eb91d7e0b5476080bb1c4202c400185af059e0a0400683e110823af45f6c35d0699210675980bb1c42000c2d7828101fe33e41128bed28d10f861428ebd1d7633e411292288337559c00140bb80060efc019801f017601ec06391550956554c26a40b1833602c4760419b8006001c1678eb300620b5475c85d32272085a058c0b11c42111c0018025005600340cd80db051a44e20cdc3e101ee02ec763844d1d9502c60588003000e3acc76685c90b863ae476782d5044a113c7608ebd1a963b1a058c0b10172000c2d78eb3050203fc92e915128d2066a1feceb3004a00ac00683fc800700cc42083c500060f4c76343fd87fa03f4760933505aa3ae2001c8411d6600940158d231d96000c0d18ec11d3e3af4785c64719ea3b3a001c0331e1638845388003089e3b3c94ed0e91d993c2e019884107b20f12691ca71006621041e28eb3034a113400183e11c41000e0198841078a0f1c759828101fe49748a191510006520a420ceb3050203fc223846b08ca117c7658ec51d8e06940428a712285001e759828101fe001c223846b08ca117c7658ec51d8e06940428a7124a9001e00f9357000e3b1c420929d1c4121064208ebd19f2))) (q (ReplayFast.packedGroup 6 0x1cc76380b119f210541e68ec9028e3afa058c5b3025e3b3a04cc00700de3ae41388cf901323b3c22c80b0813301cc0978ec680e73aec0378eb92ac23884003822504e2112c67c83cb082a16bc71b8ecf00e63b0404c8eb3034a33d4765409980de3ae4041844b2ac238841e5800704e2089467c805d19b101ce0378eb90106112cab08e210796001c138822519f20174aaf8cd880df001c037828b1d9e559403983e51d9901ce766806f1d760a2c767800719fa01cc76185c91a86384c1c58ec50c1617d404c895912322b5475f40999d760a44ab08e211d6e0984113809880e701bc14580731d8a338471e407380de3aec1458ecf0bea036400395611c42066c2d48eb703be01ca0cdd5611c42089c2d48eb6813308ec520406f80ce001c67c95611c42017400680991d8e47b4762808503363b0c037845106f6089c0978eb71d7e3b3c70591ef04ea16bc7608eb303461bba0cdc0991d8e019c006845f01b600bc76685c907ba350a037c0991d8e019c00395611c4200340378ecb08c2036c75d812f1d9e17d40cd83c700e63adc705927f1141066e23095611c42124c2b8888e80df02647638007025e3b3cabc827506f611440428cf92ac2388402e9223243e0edc13a8cf92ac2388402e8d950df616bc705806f1d6d0266766800701321714aa6409981323b0c0038291001a55bc1f09000813317241be85c9001a11b48004007aac2388475e8ecd0336026476380071d720a0c2e48378800f02647638ebd033601a4006825f000e113c2248ecf1d8a0a1c04580da800f0cdc12f8ebb04ee020cab08e211d7e02647638a711d7a066c034800700ba0034911925f11d20b3c1b48ecf050e02cc06d885706ba20521b4cebd000e3aec13b80991d8e29c4ab08e2100ba0cdc041922324be23a412f819b00d200341b48ec50116036c1428ec105aa3aca1b4cebd000e3aec13b80991d8e29c4ab08e2100ba0cdc041871d0f3618ca19bcebf1d7a342c7be425f9d76076413b95611c4202647638a711d7a066c02e80d9088e11ac232846d1d963b14767957901064a8c96c83fc81333af40068ecd0336117c19b8eb904be3aec0ec83dd092602640978ecf1d56001c15582a5291e0a1411c8ec106d21d3c3a9922b0f2e33fc4148ec51d6a384c76785bd29024684aa8850d0aa23b2a1b4c2a52ac2388467e92eb11d23adc16782551d7e4a24180433785061724800425f9d9a066c22f83dd01320cdc755419b9d9a0da40cd825f07ca123c04c833788760cda12fc5811d9a066c1b4825f1d8a0ece1f28cfa84bf3b0c0cd812f1d9e11641b4800706f6077c1d987ad24560a9411c8ebb03b233fa0efd5611c420f1c1e684930afa3b220cdcebb1d86001c763843503363ae42028eb2833710d476180072ac23884763841f1d8a4d743d68c1706d23b34006806704be0a0c485819b266a182c7ef8ecf011209ec2fa881f1d6a077c0aa8926886b107c7628ec31d8e10d42c0d2b71d7110d600395611c424d743d6922b03b209dc0ef80b31d9e3df467f828525c5107e7618ec70896558471083cb14e2001c02e841f1d760aac1428ec11efa553cab8441f86d2003404593351d723b0c0038eb31d76101622595611c4229c402e8ebf06ba3b047be82d52ae2497c474436981b244bc75f433799fa0da475f415b8796558a003cecd02b602cc76780071d7216cc76185af1a720364155415b800e3ae42d78ecd02b6349c1538ecf01b216cc14fcd391d85056e766815b053e0f5c761429f800e3ae414f841f1d8e08e42d785b30896206c7678ebb1d9629c4ab08e2100ba020c13b81d92ad63b040d38541254617b451f415b800e3ae414f85af02b63b0c2d98ecf04ff44ac2a084691ab107e611181d5007e558c0fc874b0e05056e2d780071d72107c763800d1c261014235815b08da3b3a0adcecb1d8a11240428a7106a25584710805d0c4e09fc723956b1d82069c951815b066e080c3148aae880b01a420280da883f16bc766800d025e3b3c2d98ec308be107c1ee8405805e0f12003c5af050648340038ec71a7a0a9c190862304d1001e2d78ebb001a101476782832002001c76195611c422c3c40d8eca880b0a0c69382ab064254cc30f8540800f0a0cab08e2106f2001a1ffd18904310ff6153823919fd0f8676784691d8a11bc765955506f602140318a71088e3aec137957923ad0de61bc846d1d9a0df6989824086f30de4006900086f3335c07e8ec7069f3afc16782e505c63acc4048ec0868b0dfc766864721d23b3a140cecd0b863b3a0aeceb303464db2039c03f19f201cc37d875f22423aea097c12f1d7a3b3475f8463001a558407d8e2102ba089475c819b85161714800415d86663b2467c846305023aec37d875f03363ae4145815c866703ec23192fe85035584710846300ea0f34ac98ec2833700348f0920506f216bc75982d51d820a341af863d0bda32b20aec5c51c1618f475d8eb70bda448209bc37f21d104be766846319fa03f414383e5091e026475f80fd1a7a0da431282a68133123c29e849280db334475a400f800600b400e802f01163b1476684511d86170c1ee92848007000c76180991d6a003c22b845108963b2c7628ec70a4a447a007c025005600340078ecb00da04bc767846f01b646cc0018ec3026e3ae4aaa802b004a04bc767800f1d96) (q (ReplayFast.packedGroup 6 0x205634984d6901330e408e89f88f67511420880db0aba2ea2129c091221a094a3d7c31f0a7205a49f4479b8d1e396433e457d8afa21223afc4a109d6154c6ae87598702134a3abcd8d11c11d4ea88838887ff0874144831085e30bc4179828907fd1c0e3408dc48ddf1bbc3a9870285b745ec16d47538bd22bca3a5c6df24a51cee30e91188e5f11ec9f34719a33a0ddc84387188e3b0a6c5224717894e377a381c5612a811bbe26f8b068c7b30dc319c2fd0bf313f490d40b1816217622f7d34706010fbe1f7848a8baf0ea438a45d58b8a528a2e4c16f02ea06c429445bf806200d46e793da8b6b502c34d45818dc23fd22b8c32b184d014602a8051033108be05f80c903a1083e117820e8aa30c74160816125ed12fea6d922c887737748c24435820e05c20d4c107035205c2053c0ed009f013c053441f89ba22c220ac4fb0e2d1026304826908d249aa202c61d26010ff635d937a87c3187c18e826887671a0c88d437da0b2408c1118eb0845316b41ec92c080e701cc1148caa86f312a41e084d686ef0154025814a84532ddc1bb868917961a1c65884f704520df41bc422987660ddc3438cb10b1e1a142eb83790d0e32c41df8c6107860f044ba8689179625c434284e319260164114849f210e37ac2e643b389ee0ddc3448bcb0d0e32c42c78aa50d0a0de41be85d7129a16b465a915f0c462c440f98ffd204617d480e437d8b921794a688d0486ef1a245e586871962163c34286550cfe17841df8c6116ee0de42718c9306ee0e9c8b48dfb18f501ce0398caa84530b8c10991ef299a503c4904201a14a419c1828fda80e72ddc3438cb10d122f2c3138aa506f201cc649858f074e0e8c1bb8c7b18c21df423b861524ad01ce26e89750d0e32c44b8865b0d0a138c63083bf09ae19cc33d84ab06fa1d642f2929900e60804588829504510df64ba89710ef2349458880738bca4a64311807326210de63438cb10d122f2c32c86a1105e1de43e8858f06ee12d4649437790c24dbc08992a118250da632a88b086bb2c5423d8afc869f0f7c2e48e12868b022c033828b266d0cde045846723d1004e0098f0f1de208ec78242ef8d9e1b5c1bb42eba81a1812174c69105e10a7e2788df28503047495a84ba84bf186471142378a260b1a107c60f0bf10826314864a83bf189c67041d9929a52720cdd1492755057611383d082ab187c304412f881e34ca05dc6811fd102e63128c20816319e433582ee813311340d387a880df0a348fb406d886e4e2a009c01320c608fc8044013848608f47fe400f80a62fba003c5410c8211a43044005881218746b640038006001cac18eba8007000c0028ec30132113c2248ecf1d8a0e1c94e400d844a46e2002c0bb000d000e00780131d72000caae80072ac2388437c8eb7044e5602001c00501621bec3af800f00263ae40368ebd000e46cc00682e905d6000c75b8ebb000e44842f6864722623b3a001c007018202fc0018cfd00e50036003800501621bec3af800f00263ae40368ebd01ba0314ab08e21001a3aecaba81d7172500160098eb92b123acc00380dd2ac2388402e91f3000a00fc92a8eb7059e04ba009c00f00260d7c75f401380da3af4009800f1d66001cab08e212b1201bc0d28ecb236602c437d91e101723b0c71b8ecf1cde0b3c8ef40b9800e3acc8d981a51d96003c32382811e1502c60038eb32366069476580dd2ac2388403a9555079e55cc761406f80da3af4759956126323882036c0f9000d004e00395611c420894ac0400f9d66001c06e80c72ac2388402e8ec10346004c75e80fd1d8e01b475c82d5001e3b32036c0131d7a01b476095611c424a9475b803f000e3acc07e8ec70346037402e876103d23aecab886ff24f1004e03695611c42004c113822500de3adc0f18eb88027001c06e95611c4201747598ec103465624911925f241602e475c82d50162004c82e40b980da558471080b9007e3adc097c1e3000e031410b40b99d663b040d195611c42017400380dd2b1247ca058c2d5041101be00380c52ac2388411282171d7101b6760806d1d7256240378099a366001a037ceb303465584710805d000e03743d486fb018e030405f800319fa01bc75e8ebf05c60b9c0398eb72ada5214761407383c62482037d561069e3882036c2cf1d663b040d1800701ba031cab08e2100ba4c541128ecd1d7a03f4763800fab121ea491192550df6497c002801300e2083c1e585af053d001e0078ec700e63b0c1a28006801f04bc0398ec3199e02647628ecf00e63b0c22f800d016202e475d85f500de3ae40ec800f000e09c4ab08e21044a000c902874f2456305c11b8303091e1084201850d02aa01b205cc0991d8a021405c8073199e3b0a05cc00f000e01bc75c82712ac238841128cf900ba12fa058c0732a5e3b0a04cc0731d86117c1d98ecc801f01cc76180991d8e003c891409981323b2c003806f1d7209c467c95611c4208940ae8ec100e63b0c034844f08923b3c762808b19e5003e00680731d8601a40078ecf08aa3b1489c91ec801f0264765800700de3ae41388cf92ac23884112815d1d8201cc7618069001e33ca04cc00700de3ae41388cf92ac23884112815d1d8201cc7618069001a113422d84531d8e3b3c762828d23d901ce03980b9013101ceab08e21000e01bc75c822504e2) (ReplayFast.packedGroup 6 0xacc35d88d31a9713748ea8dfe8ff737fc25386d900ae0e04a2c87150d9a352c6f5859f073a1fea75ac1110b313aae8c488428b6b0c9418e8eb7109a00a42da8b41182a3af471b45b59d7e0c741928eb7109a053419080270d7616d44fc8b511d5613742788eb49d5727e433f87730e8637fc7008c388b6b009c75f867f063a0c9435d876d0ff23adc42685490b6a2df42b384dd09c237fc5b645b59d7e05340138eab09ba13c435d896f03de19fc37687d30eda20bc1928ec30b6a284a755c6bb004e0c741928ebf12de07bc33f883f249a05348c383291d6e1574a96884d094e135c6ff8ec3144a369450984e11d564daa761c67f0ee61d0c0c095291d83023414882609d7f0c9418e8eb7109a15240a68029004e28c46618b85183a1a0c35d88d30ee613743a18dff1c02328a75ec4f11bfd3ade25384d509f63ada75cca31170a307465184958d76125275bc4a7063a135426e80271d721a844178ebb09ba00a418e83251d6e30542788e369d6f009c75b4ebb8cfe490c5a04eb9863a00a40138b8509ba1a0c6618c1d18de1aec8ab4eb78d7622c272ccab105363142711c32b2961369619589dc805300a40e3c68f094e154c27a84d480530c741928029004e0c840e38b4106420c7419280270052071c36986d91b4a30240e389ed168b2d1408e8b478cbe2fb41644b458d06102e3b987d725a1071e36986d91b4a102c35d8b4516da1a040e39518968b2d145a58b471c4638745a14e23a97e1fe423a84df0ad9102e6d2840a8b9327bc26f89f288171a0c35d8633268e102c41f878313f226ac4ee85e309a7530c515440b85661a0c35d892f0d8a45bc3d388092a560d52014c6d3268e0c7419284fd00510bc633c82f08053178c0144407894e134a014c6d90052101c205868f094e0f1426b4495823a478a030c6810d062942014c4070d1e1b4c8ba85c902ed009e3698e230c6601842a98325004e18540148495191535b63078c728baf0af47764029873e00a22e4c4a71a720fa426b402980c2156c2a9831d064a388c34b84a70db251640148d5b09ae35b491683871cb219e42eb8e230d2e129c01484d7063a0c9401380611ada15242a986d30c661854a5293f516ce216c2e445d78bae106272cce13094e1b349254d6d8aba1a5c366952d17260e242c794268ff71a5c98184d68b9331fc5038c7516ca35b42b3449590b62d9a014c0610db20c9426e85530a92388c0138615094e516427e80290b92396424a858f2562175a24ac7fb144a280c24a8a2a9d6b30e49978b508ff73acc2b387fb10621a6c343910718d13ace5be932f1935396618e8325004e01842a98549170a28c472c8c1d254204746514e598efe1ff42b38cc28b9339646454029894e0c9418e86d9006a00a4019802317de172272ccb670d4220bc3e88a09069231da42dcc8114124cc463b434f853611f41b640619cb2129c36c85291c460c946d88df926861a5c42d834f00c20bda42dc4a70db214a46fc838700d2516436686d710b6492c98881fd210d216e36c885a9d571b342e682f69cb3388c18e86d91b620c940d7952d1726163c42d4dab9b56380271bc9ed18124cc460e49e98c1e27a45c14e23864218547118e3689a7134c2944e378dae30c43078e59189d388e18e83250c2a009c36b8e370c1e39647114e9f8c1e28ba74ec3d70b59396e3078b829cb3164471ec40f0c1127a64f4811d1809388e5c18a2f18362f5c7118ca09c6f31dc5048b6717fa2edc711c11d05620cac72d4e218f3e0d526f5c4a7053e352c67384bf161e384a6eec68f09ad009e25386d928b20c9418e83a307560e6c1d384f1053e352c25f80270b2a134c5b887151bb909f613e8279204d3776a208ce1026e135c40a866f1bb9352e253945909e20a7c6a58d2712ce4b5a269c4a709a537762d085a903da3716a518ce09b6f19bc26b4da58746129c34791c928ba13bc1cd84bf0bc6134ca1384d69b2b0b841a34d89a65e277a6b9d4910dd535b68bb83489ab7259c9674d4b9ab61baa2e4c5c90a5d349e092812b006d23a630b90fa8e9f14ec3a7481b81f6206a243c53d090d1cee39d88e8882b1a4c20a440b88163622691c31d29910936309824c9a17020ca6a4ba980622ea2682c323202d1c360cf870c99ff158403942d9a3b60b6267ec59b297133ee06f94b299f300eca624ce789e2534266fc285239d10c622e8430832714d46db40a78326029a0d4c1870351337603f94ac81e303c4a774cd9857e07b2667c683265132b633f8da48c9f185c3274c21870e4d7a5f6c68126192ea600f94208207067c0814b938d7e3f1a2acc6970ab12c3e15d938095ab4c3c1ab4a7181da361251fc3d319bd05c624f917328ea05c2221c0ed088525c602a917e92630a0c8f842e785c60b9c1c4492788ba33ea492c525228d19b63368924924320c43e992490d39242e144821c8b631afc29c85b091d30064312911891431a348d2929926220a2c2fd488f8c2a4f0a42bc21303d9145e0a985169093470c34e44878a0e121a3a7c4ff0e9d21062718844907718946d6481f8c2e1bb240dc46300dd1d3e24f8d3e8e8f13dc26c46e7a982123c2c14349823a12ea15accb702a628c20fbccc70c523322030c2b9021a5242021c22103aa0184121804300fe1d3ca6392370e8e1b9c1a48eff03ee0ad430a811522dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x421c5ba401d86420c7409d93ef064a007466f834b05124fdc15e953711c2098200ec13b064a1b34a2682ed27fa04b4a9b88e1003a24c41304151804e0c7427b8135064a06f48e5832110c2116c79c8f331ed602040ce8265241645440a88cdf06963d4c136828d01d24e5c2278f7282a33ccc02f8f5f02a238d40a18f5c82a3039c6fa91531eca3dcc09b8f70829f13dc36c86d3026a07342c185570a920c740138325037a472c190834704aa518c468813b028621840a7815108b63ce471a8f5f1e663dac040819f00ba039c132920b22a2454c6fa8f732b263d9222dcb4113da0474604415182a20fec1958fdd219a3e94749826522a237d486284538bc634e21fdcb35077b277408e8bc282a33ce47af8d4b0656054c5e5414f84f2472c5ee89df1226245459b8bdf023a036c79c8e351e663dac28a826d02a2053c8d142558da606f41a384f70db2160c2a491cb04aa2fa45ca8b41183a27b41588fb50d1223e408983bc84ab13dc12a83fb06563ed415a8fdc87f713dc5e58b3513ba054c7ee8fd70b6a04ec1dec11d10c254aa12ac4f704aa04ec430827998822d4461c8809005109567eb90a31a96054c6204135863a009c19281bd239613dc12a8fd7026a0c7466f825509ee0c740138325037a472c09a8fcd1fba09e412c8cdd1dd203f41908d1b0276050c8da8fe51e723dfc26c913f1afe392ca75805f090e037c90583bd1fc50d16096814a826b0c740138325037a472c27b825507f63f3c7eb813504e609c47ee82e51f8904d618e8027064a06f48e584f704aa0d1418e8027064a06f48e584f704aa0fec7bf82cf1f9e0c8407281351fba0b947e282252372346c0d28fe4826b0c740138325037a472c27b825507f63dfc02f82cf0642068c09a81cd1a36482c8da8fe509b244fc2438fe31f9a114cab843fb89ee0c740138325037a472c12a8fcf06420d1c7ee82731fae073468d813b028646d47f284d9227e35fc79c8f7f1c96121c1ab805f01ca3f8c9058085077b114c91143458286392a12ac54d068a1b4c27b86d90aea06f48da94c10ac2009c190823909b244fc24383fb04b20954155826d08b6466c1de445b8e1a43221dec14d1afe25546d281d7077a09947dc8ed71c82037c22d43bd8e521cc491587df10520ef4869454d868a1b4c27b86d90aea06f48da94c10ac2009c19084d9227e121c6a683fba12e423c2a68f96868b1b4c27b86d90aea06f48da94c111a61584013831d06420d1426c913f07f6121c8738fb10342099439887df06960a34677854e87f725541fd8fb90342114c1de87971a161fc21fdd1b512aa09bc36b913f07ee182401383250472067413287290e62454491587df077a237c1fd8d0b1d5a050c85e43fb88aa0fec87982351036054c43c48df84ca1ca48ee819d020a056451b845521e6206c00e802b12ae237c096811d1edd28de137939701c203c47954955a0e23e442a6c1a1146d0d1627b85750ac2009c1928239068a521c12e854d033e1c346d2895520e228dc7c84da5a0423e2451bc51108a64c3c132495583ae20a43b186ff241628dc13287f19c82050c7cf470da0d6406c7d881d72a7209922a6d0d32192068428884530a9a1fc490582651f490d1636984f70db215d40de91b529821584013834521a606847d284d9227e0994243873121921f7c1dec51108a615321a2c6d309ee1b642ba81bd29820d1407083bd0e1a3e7c139939708a642f2386c4f7077a009c88e90b0890f1b4c36b8486877b0384139819f05221b4c27b86d90aea06f48da94c10ac2009c36b813b0286136489f83bd0e1a116c4aa8487a3da0e1c894915f090e181431b8d4292ab50b47d88ea312aa413a386cfb91d5a1eec82a43bd81c209cc0cf829104c2078ca3591a1077a116c7b7907102f61c3222dc0810a22114c287939700ba39021decfb119de4e5a1a2c2731e563c5c09d814300063b5c715826501ca45449cb870108a6116c1de8f271e5e0d1477c4d4b9b4a27e269fd1632a692dd634b91e72a75234e36985750e9d1cf622a92548b7b108c22481308b6b05fc3a0873d22d21f8c79044958b7a34e21fec49f224900a695a926c804f009c27b86d30db2009c2a984a71a7d009e190802707fa2d42013c6d906420c7425380270052125434b85b511a62dd46cf83fd892a1a5c190831d0db2009c01486850b6a234c1fe8b9505620a7c089918287fb1aec1598d4b07f9367ea198b4096eb19fc1a38d9f16ea2d426cfcdc317d2367c5cf4dc38cfe0d1c5ba4d9f8d764c7a5bac9291bb204ec14f48d3970a314460e8bd90d063ada3fdd16f0ff3044c14f45b586420c7419280270052125434986970b6a2df45128c1519361fdc35d892e8b6b3ae47d585b50d7638dc5a045b58b6a27e45a88dc3187116d66cf892909c254aa24ac029063a0c9401384a70db216d429585490ff63ae47d584a7092a2df45a08b6d0d762dd224ac7f9144a305424a8c9a8ff338dc35d88d30eda1fe44178dc30ace4fd420a9341193d234e4f68a130d7613849e8933c8ff70c8418e8325004e00a436c85b5245a129c29588d30d9a13c414f81250256356c0898bef0ff6079c6f58b5123f22fa26f5c325063a37ac4e491f913d937ae33f831d1bd62d0459a8eb78d760cac4944deb86420c949c28185011a203c13048d38a92330c5c28c1d0d06) (q (ReplayFast.packedGroup 6 0xc94a9a42e7804e0c940de86d30c6600741c2800d09ba1b6436b8583298246d426c913f090e3eac2b0828f05cb0b8435d8b770c12396c21d42e185660b243bf8743230a234c65b428f93924444825425d96da1534649401d8da618cc00e42599c3a278200ec31d125a0072050c033004604b200ec1bd001a137418e832102a20734190854f064a346c18e8385004e50dc2ab8549037a472c00e869701b604ec12a8fab04ba24a436283290f4e0d640a7838d04b219dc33c944b07160444050425985220ca400e81bd0a9e155c06d800d09ba1b3412c80231232125417186f1051d096636693fd063a009c7d5854f037a155c06d854901431c3418e8321014209648438134829f0c9419080db063a009c8e58697001a137436b814e84bb00740de8325064204ec2a7855701b60c7401391cb0d2e003426e86d704ba0ca4172814f829e0b9c20682e10c0a18dc09a867b070e1eaa172c25d065206f419283210a9e155c06d82551f56007409d8d1b063a152401391cb0d2e0e3448283610cee19e4a25838b02220b92482c54f0d2e06f4190855701b60c7436b81350cf61eac37890870a8207f42e193108de30f042a043618d9a4ff4013854f0d2e06f41928321071a0974194855701b6095468d8549001a13741b0802306fe12521b0cfab01b60c74172c70d04b31b6436b84450142096401b8211051d09760de83250642153c2ab80db04aa3eac68d831d0a92007434b80270db21b5c1b087ab289619ec25584a9026a24e489986f105ca1c3422280a104ba4a3401b46f19f560c742a78549001a13740138905092904d65fa813486c30c742a781bd064a0c842ab80db04aa007409d80272396003426e86d7099a1bc433c838b02220d8417091290c0e2fd40a743619f560c841928d1b0a921a5c013831d06c236fc482c0a10e1b304c6048c1b234e2ff2378c54f099a0e141aa87a1037a0c94190855701b6095468d8697001a137401386cd27fa19f415d8905070e1c3437843a188b60b321c3c69705ce0e1c70983a1210d24162a784cd0d9a1a5c33e838506aa1e841928027037a0c842ab80db04aa346c1e090870e1a0e3431b94808e1b0c9418e86d70c1202846438c0908b62482050c6d90dae0284222454f837a003426e86d90d9a1b4c2c194c1236a526489f84d908be036c9a1891927fa153c1e9848f07521c322a7c21507a6350a00ec697001a1374192831d06421b340de81cd0a9e0d1440d867b2932135c2ab801d06ef036c1bb814a868b006c01280650689206e6f3924527ed153e34b849f2996218496b812511be166417843858d9a0c8418e854f10360e144708325004e21840898be905921dfc3a189f9230a3102470c2af05620acc7e48b8691bf3f242e6908691a701cc8c143858b1e153c00684dd070a19ac24f83a309aa21e6a1392c09053183c8b7481b86422d422e6c37f19cd153e1908c39001a153c26e86d90da6160c36685cd0d1e518c26c949907ba0e243efc5e31a851736190831d064a009c0068c4104721f7c2e6881b17ce2d3ca9e91850e8245a4a30481b89c62f6c5a187f182a604746d547df801a153c26e863c8f2f5104776463d8da61b642c183d309b117364fb84e313dd153e2a48027064a0c74190854e8b6b2e1ca3d8b368aeb1a64180454f93f22fa45a88c41101215360a985b4892b1a5c366944b09ae4ff433d84a91086084401b438d871a457c3d542e18cee19e4a2585970b3e04441e283a1006d053e30486070cf204d61458842801b0c9418e83210db21b4c11c84f7037a04d42c18557039a053c3198151001a0b8424a8be7166e09546c48bdc84ab032ca65886119ce04ec1bf8254892b0c8418e8325004e13dc0de81350da61b642c18557029e054400691cb0a9a09e2173d129279e135a014c63d169e30fca9e802885c324fc06d41518d2e019c03480d109ae0d2c151400d837a1b4c36c84f7026a160c2ab81cd029e0c8418e8027064a472c0a8854d0c66003406d899512d623cc9978880801b13dc0de81350db21b4c2c18557029e18cc0a88321063a009c19291cb0a9a00742a78575099a0b9c7d594370dae0034148825919be0a1c421867906b2468430287a10f4e450441886c50d42321a006c26d09ee050c0de91cb059e0b845fa8495065e1e5c00683051e9e3e44738906f0b9a40aa006cf7f1c963f14724800c8f2f3f3c1829060892b3f748668f5f1f4a421474985cd20890b8636986d909ee160c26681430d2e0b3c2ab86cd051e0b8433e84951d5e415c7f38fbb1ee243b484c85cd81ce00f4112890485cf032c013831d064a472c36682e304220b9c2e681111dda0f122bac0cb029e1a5c27b86cd2896135c9fe867b09521e5c4218211050615d401b4797829e1a5c27b84d709521b34a2593fd01960c7466f82890aea1c3601b81fb251915d602c805304c1153e0de86d30db213dc09a85830aae07340a78321063a009c19291cb0a9a007434b814b0a9e0ddc26b9453051219b21bbc37700460ee403d4377863a14541bb8077008e509c10a82ed19be09822a7c697039a13dc1a580db28a60bb401787ab221243522a6c69709ee532c43092d719ce04ec1bf851506960bb4a4590d482a3053c36984f70db204d40e685830aae06f418e832102a204ec9f7801d2996339c1bf8515125a036a28ac0cb04ab) (ReplayFast.packedGroup 6 0x238c1908b4b12fe1b64366849f053e0494278812b065a0c24417832f11be2274597432f91c625fc2cc934116f10c263c587e529620c24597866524c24d0a196c8e312fe0ca4195832d165d0a3e0138b770642007414782e0865b04ac24f869719ce237c1bf86791d56349a147c6bb0cfe461421d87410e8a1d0c3e988010f4a0cb45a8835506b20cac1478b6d1bae2cd2196c4e124d90b8619289c8823703cc047401d86ee003400e811b25262df208dc377001a0074192811b1d66270a08dc01d004e2ddc190801d16a20b8400e837716da0c9411c89c911da046c0a986a1204a20bc41b8839065a0cbc39f87e50ffa1e9c0c08d970ada0d6407085bc870f421c01b859f1f910dde36c87f8803b044c36c829f003a0c941908808803b1b5c1fd82e10d76009c36c811309da00744b781ef0a9e0ddc33f9243105e04741c381532682323a00ec3770232047401386d902260fec27682e1003a08e42a681ef0eaa1ddc3bf87810ef21f8c3a187fd10721e7c2b4863d06aa0d64196832f1ff615246498965153a054c2a584fb26860a640c08131092e109428d463d801a25fc4ad8487268232522b4c11d25d2298a2a6c6d707f615342a7c5e5262115361bb811d02260fec36c84ed0c2a15341cf8a8c8a9b185497487a110621a74343839f18e1121e2f284868a2f404483e822120790dde089800d064a1b641bb84dd1be6134e51284e11425121e36694410b1e4ffa1bbc325004e287408983250db20a7c1bb8a1287f7009c19283fb090e04741bb8a1c892b17ac4a644878db2044c14f83251426009c36c8113053e324c1fd82e102a60acc35091a9105e20e40f7873f0f4e0604760835887f71a6400686d902260a7c9fa43dd81c616f21c6d47d06a90e1e35d951912de1b1414881ef0e8a09840468180870b19242b643618c1e22c2170c1130db20a7c18e8b41063a0c94170802706c204744f28377893248f21b0c31d064a1b64190822b05c20c7453a82e792024ba2170c6d906420c74192822b004e003408984dd1be60b845ff86b914ea0b9c14d952885cf0c7419281130db213746f9800d05c22fac18e839f17e50b8627089e7023a2cfa00ec6d902260a7c00e831d064a116a147c5490c9215a212ec5871b9108ae08989df166e047414f8bdc803b0c84192800d05ce0074a9f80270d121a6c41787d1045604744228b4884570c94190884513e100760138321064a0b9c35d81130db2007414f8278803b1b641908699001a19fc26e8df3183e0b843b68615073e30a2006c325070a003400e822b04ba0a3c173c32b192d0b9630a892885c320bc44e42b7a2fa52c215ac469082d0a3e0898861170a328c08e8a3084bb00741c2822b06560adc0068027064a09745c282c90eee493415a94b084bb00741c2822b004e0c940a8868906561a74417878b296227240a98b7682a31a240a8422b803a0c74006822b183a1a247ba8b4084570c74192811310c2116a00ec01d063a0c94013822a84ab054c12a400d803a009c192831d001a08ae5ca8bcb13ba2cd40a9822b04ab4a849a2877e8457044c43083fa801b0e140138325001a0cac11589c916ee29640a9879d296108ae15b822b13562a940a9947f0f1a45a416494610226218454e422b8656518c115829b06a61e842f1878709a508ae195822b0f3e4a9a115c2b70ef21e2c16494b10226054c430825c801b518c1c2800d004e0c9418e86d30dae09542a4943718262d0434182b11c3a178c5f88c1914fe080c14d822b0c2a183c5fe8c1b074e1644604845b0c12126416483f7178d08ae3628e0d0eba0f3c1154255a8c61a3c00684dd0db21b4c2c184d907ba135425487de8483183ca5f4201853629920a8c2b72305053e032814a81771b64369845f2325007600e8697001a13742b08027064a0c7419086d3037a472c05d84b110c24b5c3a78ce706fe155c0a78ef7078a0f1c1ce83d904aa073409d84e7009e0d2c06d82ed0fb61e5401691eb0e0205447758cfb1c99054639b8fa9060a3e4a0a7c0bb19ce003426e837f10c2049434b92d72996127c18e8027064a06f48e5801d06421b34587803701960d2c09d82ed0482080209ac29b135102ee3698633001a0c9405d8a3107160e1419289ab05361b4c3198a31003a1aec1cf8a090c2a54a205dc01d004e04d412e81530da618cc35d800d09ba053c5c28b6d09c62d7431e8549017618541cf8b66829f009c09a8321063a003426e81bd02a21b4c3198fab003a1aec1c286d90dae047454e829b029e160ca6084d9227e11cc2438e0d0c12183c650414f870a04d408e8a9d05361b4c3198ca312d60074013825d02a60c8418e800d09ba06f40a881130d76155c0e692e92a521e7c307878b1942461c194814e84bb324c08e8b76826b0c740138325037a472c190813509560af4088813b103504d61b08321063a003426e81bd05ce054436986330aae15247d58027064a472c00e86bb070a158468d81cd070e036c172828f026a09741708b770932054c28b8f370c8a3cf2172c2e7064a009c00e86d30c660e1c0e68321063a003426e81bd02a2155c35d86970ac21b5c33d82af0cf2135c1bb8d95029e457c17289c9105228ba172cfab05c90e2e50984e314050dde34b800d09ba19ec26b81bd0aae0734190831d02a20dda1c3c88112d625d43f888f286c3))) (q (ReplayFast.packedGroup 6 0x45a43e9944904f351846084201840209e418e8117003a307213cc183022e00a400e8027056e0acc13c8caf154609645e4868b04060cac16d42798052054c00e811703060a3c5ec8259874605fa100c01d1946045e01482b703060c7436686d3069e045c100825904f20e1460442db85b60d521c2c6d306420c740c182b700521b341a781170402096413c863302a654ac1c642798fe2047424c9221023a222c3198a5b1c3a15345c4425980520c94369831d030618cc13c82591c3a273212cc4870ad20e1412c45699c3a27fa243ce1d133d09e6369863300520c94366831d03060d3c13c899b1342266419584871c4109e6369863300520c94366831d03060d3c13c84870f3e277414d8353065627b2243c11709be4f2c1004279941a278c1c289d0840300a401383250da60c740c1820113ca285c4d18633070a274a100c6d30d9a0c740c1834f0052009c1008bff191e2a5c3698633070a2ee2100c029004e1b4c18e82b7023a18cc13c904b28c21de43cf820106a909e65c78a7704570a6c82f4117804e003419286d30d9a0c740c1834f00520adc08b8ca518162a7c50a8c8d28c21ddc3c194c30c662f1208bc6d30d9a0d3c60a86b90da608ac5058a1f0932045c31989d5254226943bb87832985045e438886f05661a0c08f81170c662754345832b134a530c3c287870ef21e2c41387a1267643fc2c585890b0e1ba43b1912106a508ae36981530fe232543198bbb28fe1e3454c8787298500a615b8183003a00340138325063a0c8436686d300522f8461d89f3188a0d3c3f88c32805300a40138321188100a6190801d030600a41158c3718921ae415b86830746309423e827924b2189c3148ce1189909e630a83a7185d08ae0c1802906421b4c366831d069e30e2014c00d06420c9415b831d0da600a426f822b04f21fc470e85c884f338745ed422b803a0c84628402986420c940138239063a007425886d90da608ac319802917cd08ae11584b104f108ae4ef822b0b6a0cbe7de926c856f0c845a886d30d9a0c740c182b7069e00340138321065e121a1a7c34f28b90cbe369832f0c66291c5298a490a97054c147432f8da618cc19743778d721aec59e434f89fa18cc347849f1bba0ddc9f8854a865f0a6c2b493a50f160cbc5b78b2f02a6388a197ce1d065e0d3c26f8b6c865f2d5c0a9832e8ad32cfc59d8e1d1672153626f834e8a970f5ca134487863a0c944df8183138a0adc3698997053618cc4de8425865634c4a61438586564a3ca6143778d1e127c27784d4865f2ce45a1828f164d0ade00e8b84830700741c28183170909560d891ca830700741c2831d183a00740138385196e060c12a801d070a060c08e837719450a3e19582b684030cac1004183804e0c940c1801d070a286a0c1c01d001a0c943698183051e18cc511428f8da60c9400e8183051e45d443e887b090d0a3e3698321064a0074147818310ce109443e8a01065e28447cd834f135113b66bb8d3c884b1b4c3198182865f1b64366832e83071b4c192800d003a10940c18a22884b1b4c192801d084a060c4e344258da60c8418e8325003a0a3c36b838513b610944f589db065604d467481ef26211096192801d0da60c8418e828f13d60cac34186b9026a446c1a9860f0f46179451694810de62804313847d0ca10e163698182851f27dc0c1c5e3268d05fe67383091bad00760c1817f051e0acc35d801d001a009c36b92a10eee1f8c9268385084a460c32c868700e6054c8b78da30a360fdc2f88cc11a0232f2212d2a10f0220e48834385801a0c94512817f003a0a3c95087811072441c0c1c17f051e007401383250db21b340a88183084a0e8c24f886710d20e144e64425a5421dfc3a1918508170e8c630418382fe007414792a10efe1d0c0c18027084a46142054425803a05fc0c183251f2a0a3c0a892a10f0220e4436886b13f6274424393411419102e7ca8c92870b339c6eb832d06fe2c3ca134183801a25fc0bf828f003a009c95087811072060c1c2815318ba25b40a88bc5090e4d04652438582fe007414792a10f0220e4006897f064a27f4439815113aa121c9a08a1e830700341928385030628921c2c17f003a0a3c159802711a5060e0bf801d051e4a843bb82b30efe1d0c3f186bb001a45bc0c18c6707460e142128d9719350e160bf800d064a0e8c1cf885a851f0e140bf831d001a0a3c0138c0b0d7200741fd8615074e2fda1fdc67f1e810e160bf831d001a0a3c0138c0b0d720c944f3801d18023c8c5f582e10c2a0e7c5fb42e18cfe102a147c31d02fe0074147838505c213841fd8b8d08771a247ba43fb870a0c74147801d02fe0b8427083fb18061a1c53a829b205d0fee18e828f003a05fc006838505c2138448d891f090e2faa1c2c28f063a05fc00e83211f2a2f72184c37f284d0a3e18e817f003a0c841478309070a3cfc5c34385863a00740bf86cd0db20c841478309122a244c1c28be30d0e23e4470829f024a04ac6df43858d9a1b64190831d051e2454489832f893e2c3c196c29f19ce0dfc693430989ca0e8c5ed428f82fe007414782e185c20d64908879f0cb64afa170cfad0d4220dc3fe8384851f139418e83a317e105fe18e8b4105c20034013801d051e0c245b78b690932054c25c87d90e8a05fa184c2e1001a009c1478b6f02a6) (q (ReplayFast.packedGroup 6 0x195432e921c80b719ec6db400ba562002c02d40d39cc639541108e7881a31a248e0400b839e002a067c62911d10306286841680cf154c7c24025865650ec87f400b80161a5c0a7800b05fa264406080251309006e343801a804b24ec452829b268220e43d392b10016019c1a98329004a0bda060d2b100161a542f2929a804b19ec1a2400b80164ac200dc60f0c522122005c14f0276002c0a383348017009400d890d1276033c06081d10ac2053c0a3889305360d643d08831113a258c068800b12b903462f380d280d30c94034401b8036070c02d4069814618941354065864a188c9f2405b92ce01a427d92cf1a25009628381c32591006e28084b1121a24ec06780c10456264428581d10ac2002c00d829b00b5006e258801b004a04b406880c10556019c03288a50bd238e2005c01b004a04b406880c10556002c49d80670aea3d0c101904d110915d6033806500b6080c7c58e5d2062040401e84e90fb61e548f5870124ba02be05780708457243411585068a0b33ac67d422b9276033c06081d10a0a21d444f822b11c9141e180814e8a0315d40a7434580d213eca27414f8a0e140439b8345256201a403384fb029e044c46c896709ae19b421d89028a034ac406780c10a02053c09481d08a0f250428347378e6e2642283d2b10a0e1d3a1a2d2b109f612c48da83450386356a3a7c1c306891cde03387370cda51e49b193ee8e6f034406082ab1276033c033834d121a229414d8e4481a7034c068806900ce1a346b247118a76160a104c60f04111c361138e648df3015c59946758d0e1a2453441578cf219bc33a867b0bba055c91c46f197da0b2432f866522e11b966fe88170c99192636093b321dd19168fd84bd12e118f62ca81e30b5918ce21182d28c17012403d45fb8bea41e22f8c0891f39175e35d861512dd024e049811a802354c400886e48ba301fc0428ee48b97148423393ce8b93562c92e45bd8d2e135c96086730cf6161a2dac4490846120c38880968b0f24648194569810220f2257c03303190ed625783b488b3105425491c4876b12b401b43858cee3ad2049c3ed0125062e0d581d08267290c14b8a868127466c0998fb703c60ed4a0685af03160e141e383d9027204cc7d7844b08b202240438f351f663e647c98f831db255f40748041047a05ec04987ac88b30ed414585fb03c604cc0328eed281a172c6aa93fc876b078c03283b50ad2086468880cb01b253342d293fe876b25641ec85a50ad50e160f18385076a085c06c838d87020e321dac38103c615a410c80d9071b0e7c6708418870b0e04025806503c62fbc045828b08d217ec88a9087073e0e120c5c3eb254a483414183d9100e0dbc1b19453102904ce09c83d923360f1c0f18133254a085c37c89590516062c0a190ac831716bc02f818b089616d41da921f071a3d447aa85871ec10e36a7581432149062e7b690cf21e253ac22c958a826704e41ec919b078e012c0f18065059e04cc7b690dd1c2a53e43988395073e1ed41b390e501162fbc2eb838510a6338471d821882670b3c1ec83c703c601941c6818b04323444a0680cb01b20e541cf8ce11dda106407f813321c6423483490c7089e03a40d19520826704cc225805f0e62482c3da836720da4244865858781d255fa1c6c3c70b5e0e342c385b58e621ed4a7b45878ad2172c16781390096078c032876529f234ec2de8f3a871b15a42e582150b5e0b3c09c83eb07b20f1c02581e300ca380c7b483950b560e7c2de8fe1071a06743b287310f6a43642248586871b022c23484170bae0e322c3c10121be019430490d90b6a43842379349035a364c2c380e31e4916f61ca80891dda043ca0d45b58a22158c56a4587a9ee41a486390d9089254822b4c3d910a5080669e80d9040111062208d848a9b0554234946c8a631aec60e45238c3e167c302451f863a263a243c5e91fd90e3603380370432085c257924a870b11a4a06923b095e17421a7c4af02210d2e0d7830f2a590c6e6a589ec85bb0c6c18842b790f244fa12cc4e309c22bb2116c4a709a9081e0a68207051a3382103c0f303560194103822d01b6022ca1795270daa3b4467a8606845b1044116852f0a621b542378606845b10440328677045a1b54304420781e606ac0328533039e081c06d808b28b219dc33d834b0c121b5c8e842078822081a116c0cd082214b42978cf30cee182a103c5330aaa14b2102c08304de488a100c0fd092506c65338a6d09c2298a0c1c789045904d6291884d0a3e131208bc1b108ce465c019931c814b02942224029829a0e3200ec59f03d90036192831d0db208e400e8183056e00a408b820113d628a435d82b3001a28443fd829f02264a843bb8783249a09644ed868b0656388c87f82dd28e6099410282070e5248ac3078232801b045c18e8325003a08044f586bb056e1a0c014800d026a4e9a013d11707f232fa006c027022e0c9400e8201143612640068a23069e1f5c30a8a07073e3e6c25a434f8efe0adc08b831d064a007410089eb0566060c30a860f140e28b416381ef05b7253413cc39f0bd5080600e8027022e00a415b831d04020b6c13c92f115450b6e16d81530052007408b831d14fa4bc415b80290402047416681ef28921f643d3874506b23b040c242db856e080408e801d004e045c18e8e010e82) (ReplayFast.packedGroup 6 0xefca20858f12fa277a506c1af11e9282e0b58a0b0a5a19ec7f94a0b82d614ba500c6bb0d6e29ea4ffc689269927ee24c927293ef1adc9b984e1198127ce64f84e1197927c65e684e11779279e4e7861113b1278e5e984e11785278635b8bd693bf1a4c72749139226098a4edc11d1f7d274625f8dfe938b2714574861115dd2716309861918a5270e437829e8e6f267c39b49bf94de26a696f8a58934b2db496f8bc2933f197425a425f87f2097a16cc2d9299926462cc85d8931f1aec35b8ad6930b0c94979409d813a11124bfc6151ad92456255891491c70e6c47149718c2e185457c48938246224a4b6c53f0dc2459a4b5c6231f8123666ae930311b1259e30786171631258e30786151905257635b8cc492771e2449d495b8b4a161a4abc6b7155d255610c828304c52506a0f8a4491c7163c1d588e2927721bc44d49318d7a16449fe492d9852186456f49218d7630221a0c34105d9247e8fd814a92373c6c2709112922b1a5ca2b4913a656099a486c7f91f9123b634b849f11d9164e33c8d1d0b590ade2c982b6920b1fe401b8587095639a40884903818e035c0e849018a661b6a47cc84f08ce12fe2508535097d23b633e86cb0989239635f84a10cf9238e3c4886688b71aec22d48e1801a09a246fc1cd00dd0e1e35e838691b3154c78142538c32094a058c695050a0a1c05848d3857a0bca452c61529ad227e1098bc09127059c1a74885863a51ba436c4a910d922062a9822c90fb18d431b80da8ae321f45cb887d0ae22f6a43ecbf106562eaa43dc389105521e60628d5290eb031489a4069a67607bc91880688d4b0c9435242d185a2098a322c297109102ae07780aa8017002c32245f1801617c22dec00b0b790ed600583b4870b002c1c245878016161a22cc00b08b119260058648865b002c196438780160e1a439c00b12e121c6005893090df002c6934515801614523cbc00b0f2d1c6600587188f67002c3d9433780160cda2dfc00b0b7d1666005859890db002c9b4400f8016003a435c00b1c2d01be005806e90d3002ca8748678016506a42dc00b1b7d214e0058f4a907b002c877482980164f32413c00b28c9206e00594a0902f002c631480b801648ba403c00b277d20060058dee8ff7002c5f7471580161c521b2c00b06c91fe600590868fe3002c9de47df80164e623eac00b1b9d1d2600587488f57002c77647a3801647c23cec00b1b251e360058cf281b7002c06d4037801600da3c4c00b22091e1e405880486a70d4c1488ef28f0b0c4c93e475d862622c239bd2150cb24dea312c62525791a9631280a304d117ce27088b08a43003436d442995e634945ae4343a6ea0552189c313074e002c99286b918c21adc636834306260eac4a284291ab2104c29293bd063110a662b83130d72318425085350d6e31b41d58343128a4c9498d8529085215d42098a03057e148416e8af3015a309c0488297054a3422290c00b0756543a189c6b718da1ae46308591025e1adc636873718ce0d0c9928c57091611ec2f9875d0626348c5018af301223b6c68c43138d6e31b42c8861b0d723184992831f06264a442908e070cde178c352475d8a92319c32a8c6f27ea45922f9c7370916319c62b847b0d72318499285f305fe36cc4078c2715160a6c6e345f398b61ae463093250cba195463793f51b66280c2f9921c86270c7c18993b68e6f1ae463085530d6e31b435c8c610b2204bc35b8c6d0c361ae46308533264a160461385912636316c62b87370dba36cc6d68a032a6a2bcc5ae811d052e024469480031aee4b1239bc6b918c2129c63793250d72318462d865f0caa374c50185f30e6d1b9e33b8d328be704745ae434386861adc63686b918c21d3c2f9417388de05ca2f9c6b718da16441a186e718ce17cc35c8c61264a1ad462b848b08f6129c34782ff26c653743528e6f20511d3e30e840f025e181c2cb8cf4868717cc35b8c6d0d72318499286b50686128429a884f02d60c3430d859119c23c349b188f486871b9c35c8c610d6e31b438b848b18ce17cc1a184dd094e1a3c26a43438d6e31b42c88c5b18ae11ec35c8c610cba1b0c70883430a72280c25a87d50f86200c21683f70122055457946a5951631a499286b526c652345d582031b310d0e35b8c6d0b22186c62b847b0d7231841a18e071bee14a21a1d3250d4a36b47fa8af30686309a373c6b918c217cc99286e7061a1baa373c6b918c21adc63685330d6a186c94445f38d72318432f865518de17cc26e86e727ea37fc0898737a3062d72373c6e70d72154c63046e7801617cc26e86b718da1ae46308945264a1ad437393f5094214d4214884f032637fc98d834b0822015c9b48ccd19c11b9e35c8c610a6617cc26e86b718da4c942538df10dd635749a1816b08221b9c37088f519c117ce63783290d6e31b435c8c610d6a17cc63387370a921d3c62d85350c361d741ad8c268ebb1b0c1aa87a719591d3e32a93708e6f17cc63386b718da1ae4630873718b612846ef8c57091611ec2788e108e6f2d7463786b918c24c94791811d1b66280a2f9cc6f0d7231843618b5d0be6316c25093b1113517ce791811d0386280a2f3c31f257515d600583b5292e00da285c00b0be5141e29b8be48a03080c6d043438ada0d0c88043458c3e1b6a19ac213270508ae07e9334829f)))) (q (q (ReplayFast.packedGroup 6 0x23064f68bfd01222b6a45dc8c1119222ea138d0f704e12f1636e86ae97831af45f249018d7e24025ded42729312ece0d28fd88b3b1674386914b0c812ea62088d66974b19bc33d8b9789aa0f7c26d4b8fa7921a721c4c38909ad2e2630e8a84881b10346ac4b879da22d5a2fac5f51cd92bbe5778ba082af0f040ab4b7988c2123a5bac54106f92dbe1bf915496af1af42cb886c969f55242ee486da15621b401b4b4d9c264a0c7234b49a476182259dc47d08ee2a3a138cc5508f63192105d28b041609c484d42d59c860b547334a6194c242fa586c5d519c12bbe23d8ba6952f2a5c72f4aa38a763f0254cc7fb1ab12a5e81b83cb20752a1600386048e1b1814303808b0a1517ee2fd92db1cae089480345fba0621c347f8423f9fd63bd411f90268beb17ec11285f48bf7416c2fd9080800700f401d800294c34c2474540fd81fa355a4f3c9e71d0a0f2474049e7879a436a4e2c6211a2925f687a90990c8e43b247ece8b21720f2c856470795260fe4551466181f612422b3c69709ee2202279c4f311b110ae35f853925e50d5642d890c8673128457783810a5d0a6634389f28303059c01b41318c2a2eca013c6171ff100960128bd7004a060409881c3004d04c630786b70261097e5e184e3175508c62a98d5d094e2cea0d8c4e3265d060601280270d6e2184089860f07f62cd2098cff90cb6277459a892f1785009e0988027004a1a641b0839f174504c61d3802681330a4449a40278d6e009401383610cc21844012867f0ece1bcc34c8ba31ff21a1c4f8869f0362189c326888f05362e6a013c02522e61adc04c8a971ff222c432c84dd0262044c6ff83a3004e2e842728bb0804f1adc33f802713aa2b3412f8bc4826319fc3b9874307f62ca44de9351156502660129173013206040988bb109ca0e8c5d0413189ba37fc35b867f0c221dcc7fc81310f8a19641d1802713aa2f141fc842b0c75009e35b867f0c221dcc3e284e5004e2e920c0c6b70226183c098cff907f61a1c5978b3109ca25f45934099847200948b986b711621a8430889e7105e20dc41c8b99176223fc47e8b290e7e1ff43d3856706aa0d642b68549089a29840d38273053208c404c92e70e0e271408c8131030205344278baf02a60ce24e2c6a1105e1cfc9c38eff030919865d684e1176101a64f188b0804b29ec5c1888900d207cc34482b12306271401289a7023a2a6a012ca7b17060ac4344918302262184012406994f62e0c158868900d2460c08989c5004a26dc08e8660938b070c012c9c514f601a45c186890d3a20bc3bc88390f4e20b43c1878b004a2b8c9d58a84938b29ec0348b830d121a7441787c10ef24cec00c8b49106e1ff458689c5048a40ba4e2cb13136e4cc458183a7074627142728a98961b29ec0348b830d121a741589183022620bc3bc801924fa2c349d58b4d169e29ec0348b830d121a7441787790562460c089927d161a4eac4d34b4fa8f62a6a5a6c68914f61a744178779170601a415891830226006493e8b0d27561ae45508a7b17060ac4344918302263af2586cb13136e2c349988ebd16052d265718c4313ea4cc461a83a7185a50d404883a3283a308a330c8611605179e043925080d3179c0348a7b0d122e0c15883a723064ab451745e7801a1a242f3862314f62e0c44481ef00d240bc1488a7104d5179e2f3806914f627d43448b830562460c089811d10c230d22f3ca7b188601a44fa8c2d0d122e0c34e9331106e30d43fe83a318461394a0445b18cc212e2034ca7b0d122d2434e882f10721de43d385b100d22e0a2d8ca7b191218542d8927d1a6a4d6ca1c45b194f62d24344869d10721e9c192869922e6188c2d88c7d18e62e0c44481ef236249045fc85e718f116c630a8b4d0d3249f42d88ca6969b45cc3448b4b09c21a2434e882f0fa21cda5a5d3731ff12d2653d8c4e967f021c1344b3d83de222251bc5e5146d2cee98191fc9673183c9e245b18c4600342d845e78c46179a59bcb0727562a72599c6990bd517d67418e8d0bea39aa596c0e700e12c6671f8d6304d510d6094831d239a10d44374b018d6e4d8221ac2bf22ba3bec21a4aef8942508c4274a7b8d6e296e307927c804b4cec0128aef2756296a012ca41004a29ea57dc67f15f3183c5964af18b1e24da577c6892676460411093d692fb17944be45e78dc6179a528d4bf14a10d8635b836095bf1adc93e4ad784062d3205cc7fb017110b6048842c95332c4ca048afa885b11dc2164a978c2618445644a878c2226ca15bc58f056d277e34194ae81630a0c05845e78d82179a283c6bf0a0d0ff627583fc8b7f00b42df47d587321f5234fc5e50d3d1b2e2f289de866b166c19a4343863a0d0a2e8c0331751012604085d0808f46bc00f8e690d9a1b2c36086bf008e01249fd44098d06480a17dc4090c090ba617d82e8907b1b0441e481ba8b2206a450c5e311411ece25387b294ef187ca85429d81ca0a72333c6830ccd25be35d896e8373187c0dc4a6d84b22bc2534c68f1841299676a886890534f044144a5b86562b5a47cc47722010966a02825909ca2c020a7c8b1029e324225fc4bf0832035c75088f8949350e44584a3793be252c34f4a2d8d9e1b4c1314a29811a10b250dc1b31f0116062998580942f0474696892e942b1a7c4ef828b250128469cf8cc092fb) (q (ReplayFast.packedGroup 6 0x29dc54f8ab913462af655e84e5062649f45634abd959a1a247ba927d02261ae46ff8b0893472794245829503e635e480289a309ca49f457749a39af2268c93e8ba6934735e423b89a29573122c52f8ab7956e1d7423e8e1111612ade5668aed15ee31ac23b8e10953f122c33f815d11922a649d48295156e139455e4a9988ee4f1c5ac4a7793ca0f844569391129a0eac58684f10bf6145c03d813f018e299e6ff923b1ab1052626e86a1106a1bcc3ae847d0ca613744588ccf1bc2089c0a48cec94bf07cc6674a558c2a185c57b415d8d42293441a87b909161d744588a530caa4f1c8e0815d1b05294e55e8b6108ee2c72526c6150c2e2ae2509c61516c122b627889e51282122c4568a130d72195432f831323062cec0898e111bfe139454f4a13916249f453384e514bd22b64a08a55149a22b4216c7c10859279e8088e87044e41f24f2c1cf0085265e35d8a7e885b293c5198a4d085a265a1dec3bd07f526ce93e8bc2934749f45d848c996c213945a946758fa21f0433f876d0cba0c4c25a8b07142610b463b450795ea185430b89b306922ae21f0c6150c2e2f9c57441758d762792021c699004a010c0ba83e1001a37c437185068aff164417d41f9863a0bea0bac0430472009430d894d0b22543434c820b068e07e433a8301161a05d41eb83e507da279ca9584e10bfe344c2a9855682eb0c04105834704724f6c69f916311920b0c2f586bd0d262d5c33e804d00a6129c57281751eae3c447e88e7f02f615fa4d0c5231ab218d420b41f9804a010c105894d0b221af434c81f907c2129c33a93db22c60b0c7b3467580860034012861b0b770eac4f6458d9c7e358c13043efa13e42841e58e7e87c3009430d80430b22003417d42ad8db209aa105ca7700a60f820fcc239129a0f1c1f483e507da0c045869011207a42d40fc8e868087009430d85910b1a38f40128675129a2c342c682a50d320c042f2804327b6458c1058c63255201343fd8d5d27e9082e012894d0cea1794021916327b62c3415286990602082c124d2a9009a2a62105c6a1105e1f440eac9411801010e0128675129a163434c85e50c361644a86839b0a6a010c26e8dff10de30dc19394cf080e1b8a021c025129a2c3434c8301054a010c27885168087163429a8025073619d44a685e50086311426e8406808700944a686750bca1a644a08a8b0602010c0ea83ef1676378445841d580860eac1cd82ac80871a6433a8025129a2c341d58edb054a0c042d790111bca40f4124907d1e2e07542dd804304151706349883c8b1b00944a68675161a1a6418082a50bca16341d385c114764aa22e0c9a1178e2a2c2718a390b82298a4d0c67f0d4220bc41887d117da26844d186171471170630b927c8b1b19d4012894d054a2c3434c83010bca30fc2c692a929ea030c063923b1c8e294c2af85c08b770e6c4a685912a1a1af43f88c370f1216ea2e0c5c1009a480426d4a53804a253433a85e5161a1a6418082a5187e163495494f5018e48ec72385c1009a294c26e920109ad163633f8a8b054a2a5452289ab0b1a11dc7844a538d3219d4012894d161a0a9418085e50d4220c452992a9039a53d261bc2bf186d294e33f894129ae2a924d1c8450692294a4d0c9a3108a2682631ca8b18a7138c54e4c45951613945544c018e6e2a7251dc0f329e919d6012861b0b22300433a839f1c7a28ec62946758cea311251dd3c914763fe45e3cbc71893138c1894a3ba7921a7441787790c2e2c1c27189b193622b1ca3d8ab68ceb009476d894d0d320f1c1f283ed06022c341528c29128219d47fc8dbd1afa34346c78ce3189237822c6c6b91b7a163451d4c5d8caa49ea62acaf50c2e18542718ae898a74ed441787d118a6211458886170e6d314e9da882f0fa220c433f8b070c2e2fb2626c4b511f1312612181f8988b1a6424a8024933f267c3b64c01804a253434c8c009007200c4478c3b87ee30ea124c3471db637948088f172146551c12488b085a308441684c3f8b8644a47234c3b8c4e391a4f3ce7f206a428480589e703f12326464857091f330e45838c7711f2316a61bc94d161a07b2608cc1115a130d661c91bb160d30ce25a9112985f1b844804c2d8c1e4e52614c94d07da0a949544ae5a87e402a56ac1a515a92b4e30b861515a504ce5728132984b0a6ca814b878c3e2e1a611c087017e032c92d42d585aa3a52110c1971cc2088473b4ae585362b92424c617109130868ae81af0e992bd630b861515e927c645889f11ff11e1e1fc878695cb0a545724c1b87ee35621c2c67907091e1e74487871bf9304644e934f1bf9208e14d88228c0719dc3014c0b8f5617aa601c94d18030e8c2f54849852a21225ffc6170c2a2bf2054d3fb01522d6a5fbc61710412fd6148931682b70a345fa403f807e056a5fad2af288e14aa4f8c6870d1227c2054c05301512fce25394fc97df1ae465b4bed8dda1cdc5e34be789ca2bda5f2c59103da2a622abc55716912f8e188834d035f0c440d7915c97c3384c62f86028a17167c2854bdf920646fa285c50b0e1902a69fd80a9018633425eec0d9258d2f6e2548f868bff3054623832b17a5167606280c70c81142e2a0850b0bfe032c2ce48fd812623f25e6d00319412f2630b8b06978f1ae464949edaa12098a203c553080d2326a1284e32a55) (ReplayFast.packedGroup 6 0xed615c8c210cf90dd626e8d3f05f2052a034c06906ea54342c8839500860e9438a438384222a12150c2a11b0a09a21bac2592a1a186c0dd94e7039621f212cc6990929076e02181b38d7a16441d5950d073624320bad3fd0f5501a630d8699129a01a42a7859102bb2d2406c8a8480d3164430d85eb19c218d45a44043808645cc0ae8175026206cc4f080688367010c216817582ba06cc4f18bd3176e05d435041b38086076c1ba81b283b7057453782590367010c0ae869903b629ba0aec15d07ca06cc344867f0d3a20bc548876d0d721adc55043398c1e0ed20d9c45b00860f9401283bd036650e40ae868915223fe20d9c6230a723414192816903661be419c83ad0706206a22dc04307ca0ef400c815d0d124e445008ff887cb1a241de869d02ba2aa40ba8a94877b070c021415d877a05721b9c54f27e905760ae8043038200920aec37302ba010c1bac623064a15fa1b9c15d00861a2433f869d106209641b9802506ea50e437683e18c1e185464443b58c2a2fe21bac5390c463414192842b2a4605a40d993db0df20ed440d4373808605744a68b0d064a10ac12c86230d321b8c6828d6106ea0dcc9544259808614e435f86230d323f0412c802482bb0574344889708b60f8434c815d07ca55049c8898f18d5116e02183e1085b072401243e580860f849d6802487c31a6402181db02ba1a2434e882f0ef24eac57f86890d3a20bc3bc93ab02ea2c5a124c3a5072a201a0edc61b0d7a25b412441b38a7250bc0b483a5072a36cc53287f103660cf431c415d82ba076c1ded1730085076e0ed8699008609660dc8249860225345868c29054a458c9ed824883b7186c35e8689008625b40ed917316be2da40ba869c83b71af430d804312da1a249ea869d105e1f442c04175906a1bcc41787c11005052632e88b08157138c5ae4099950e26da021c099015605d40a48bc313c204c402182e11669010e4f081310cfe27644de89cf1332010c4d686ed1ff207cc9aa404380860c843118c2f13a612641fc81db11de275a0edc6230a9e2734271930503b5052604c8175026202ac34c867f02922eec5df8bad08f61adc92c89f11162189c34f8ba28263183c0984149829205d404c8259165e3c4c2f94259823a4cc41fd86b7179d05260ba8099008627644e789d50c1e138423d86a107c224d441783210c460a443e0814882eb0264055867f0d121a74418817512fe4dcc37641758d121a74417877902ea0264a3d825f02ea1a2434e882f0ef251ec41880990cfe09649bf89a684b305d4344869d105e1de4a3d804304b21b8441882b1013219fc6928adf136e0c84311890129ae286212cc689013202ac12c897f16950966344869d105e1de40ba809928f6096412fc60f0c2a281212cc1750d121a74417877928f628240ba86890d3a20bc3bc947b106e1ff441880990cfe4dfc22d8a2082eb02640aecb830c1e1a247898ff8813302ac12f894d02ba0fa42f283ed07ca2c3412c8175077a10b44cc89d5139e138423d8615013217ea216c11d266210b430a8bb0877b32645318bad1776185423d89f12382360c1138cec82eb0964055825f129a05742f2861b00862f0c1de8321041630bc269811d13ae273c343817489a710b430a8baf244a2e2a1dec3bd085a04744ee442d968e0fea1dec6170c2a2b2212cc0ab04be25340ae85e50cfe2cac5948b310c2a1a1c9a0882f0fa2490c591820b04b21602140c11d244251ea12fc0ab04be0a0410583bd0859116e2708932877b1a2434e882f0ef218541de8c7685031a2434e825f015620bc3bc828101562794344869d105e1f443bc8b3728f6134c39b425f82ba0e9430d804304be02ac4f286890d3a20bc3e887c1149a116c2c0d4f30e6d116e55d8b6916be270423d951c82eb185434e88310cfe3fe44528174877b51ec504428195ea185c30a949e84bf0c844f642598c36010c5268ff90d721aec5bb85811681057612c825f01561a645d186a1106a1ee40ae882f0fa219d410582810c2a22c439b86bb17190576245894d161a291c5978b29164e18540ae425f88b6186c05582590086097c190820b185e50dc1de8615175a2e842718281975a273c1408b8a84bf097c283c6a10a0e20ba22dcb3504b31a644a685eb0156458c9ed861b0b22010c4f2825904160b0c19093db0d7a1a4c5c3867d00a6129c13585471a8d10b6344869d105e1de4445845b1ff10966055894d161a1a2434e882f106a1ee44f2842d0ef219d412c8c55275616ea33ac0ab0a0f1f442838674885b1a645aa8a4d0eba122c216815d14a516ee7fc8c53062502ae1d180aa86c30d845c143e1a72219fc350882f07c216ec52f8acf13be2b222ddcab316022e0a1f0ca35160229aa055c0ab0c46010c19085ba82bb11f41e88935044e08947f74149945209aa068c32104c502ae4f2814913460a4433f80ab09ca0c4c0688ba115de4f9a068c4e506260f8493e40ab93ca122c4568149134602ac14880d102ba2b345d889d5174e07cc23b80911ddd057626e86890d3a20bc3bc93ab14aa2af2068c8c914262cbc54c80d0829327940ae88ad14ee299c5668ac9091618540a48ab694cf279453388ad02ba13c455c4a678d121a6c417877902ba222c08989a3272213c40f08a6694ef0574456861714bd05764f2815d1159268e45689e509e2))) (q (ReplayFast.packedGroup 6 0x9ae0068326849319fc3cf87a118ba1db2110c59710cd08561fd86550cbe460a07bc0f7091d076e019891483ab166c24a415f8d7e1af48af80bc8293179450a40b3a7762002033c0670ae902663a7871680d30a5412940678112022c2964043808601a403380990166163c1d5839b02be188c611814927161fe42a7945526de2bc400680391632504439391730e6a36148ed41498b1e0eac1cd815f0d7a268447140b380ce163c04c86230a9e01a4021800d0d2a09a402983ad13da098c1bf809b055602cc10a85e081a3014c134409981320e8c0a484dd01a2019c03482a50132163c021917319ce375c9b78307078615240ea855f22b60324a7a85ba83ab50e49c88ff90cb219fc4308cff02260fec5c1911716cd052603380d1272202642c781490085057e35f92690942219a0a4d36f149103460ed809980ce057c0a480d1272201a404c81c313ee1a6433f95432a821a7c313882082bf0524068939100d202640ae94390cfe1db43768ff9103245a432d88f909c610a4545415d838600620a4c0d1008602649c8858127220da417d40d180ce186c2a7894d008601a434c815d27ea0344350882f106a1f4437981491899034657a8a4d12821a8441787790fa212d43328d250157185457f40999db6019c0af939100d2010c34a858f01320e942f2854f0d3e1b2c20a86c90dae189c10982a5094e0ed422c8013181e2194612888281334e442c7809909ba02ac46c93d881574e4433f8bc71ff2196c1c5876d103223e449780aa81331a8441787d101a21cdc4588b93057202620afc0670c36153c4a680430d3205749fa80670c36153c283415d8c361a5427b8881187e1d1ca5b8cf080cf019c0ae83250c4601a402182d10442308c0ea84dd05e21a64371842b074a0e543fc826b095609240af943c84d70e941ca87f90f56216c0f642498d2e12ac35641d580d209240ae862300ce010c11083a5184609ac2ca81d510b509ae11083a5072a010c034815d0c46308c3fc826b05da1ccc2c3822102ba188c033832500d2010c16883a5072a308c12cc7f903d90926033804300d20574a8a8221064a12fc018824883ab19ac33c8677064a2554a1e82f7252a098a0aec22107460bc4033815d003207541de415d84420e941ca80430c3654342c887f917260572110c06722e61a64178806900ce09643718221064a10ac9ec86a1105e1f4469a88b112c61a1c4bf88452a0e185463c4221a7220064a1c88b10d3229b460f822105321912168c2d112a912fe31182b9074a1eac42d82d103d90f8607185b486d313dc46c42fb9a6a22c2178c1c300cd064e2aa84110325019e03383a300ce05fc02142e18cfe05bc417869b0caa4f420b7c7d1133d026635d86b71809019e04c816f0d32010c034806705e227dc14c83e11ff105be0218067013213740b788d907c20b820b7c00d0c4625342c8820b126205ba0cbc11d13dd05be17d86970aa6357437584a7172e384c2ac816e8133065c04c897f1cb6258c99786870c2a541c502419780ce01a40218699032e0bc649885912a1a253435e800d0dc64bcc2a38b930576302a0cbc591001a1a5c31184f711020bea0a7c80916a103460a788b10d721adc5b990751921019e06880672722065a033c06701a2010c9c884f305c334d47fc868714562dfc1708c9e83ab0a6448d81d484432f342718854832f065c14c81d593ee3fe20cbd39101330da49bd86b71e264dcc9978a2e80cf034403480670d324fd4350882f10721de43e887a703aa065c8898abf18660d243328d250131019e068806900864e4433f869700ce34d4458876d1ff20e2c40c882f11f2196c4978f1481a303442c8950d0c3601a40218221074a0e5438a89031691088611080d10b22186c034804317c20ca42c8950d0d7a0bc433d82b91bf250443c68ce085e31a6434b8b930cfa125c178829918c6307c9be8a6c85e319fc350882f10621f445f684b5204a24b2110c0d10b2254344a686bd00d2010c59983d7074a0e543fc85871a26210c38a915b035a08444819000832f300439b8c3481fb03648c740d1aa1a09641d28043072a1fe44a683d70b22186c5c985570e8d02c60cb82211ca501a603480fd01a202c434f83bf2692344a068c0fd07460342107c20f155d0346058836301a10a8633b867105e1034606880430162073c2bf829900d20ceca1c891b1ff102c607e80430542153c2f2858f28aa0be405882ee85db0fb42d642a1808603f417c82ed231a1ce410c82bd01961eaa058c0f901620a9a135c3e928a903f60e0826b054203f21bac3ab07360d52183c9d11bfe0e0425f40fd80d2134c07e837504d613740219327060e0adc9b740fd86ea09ac37084d309ba010c90c80fd03c21c44438836306de0bb21bac4d30d32073c9fa426b8382010c03484d309ba09ac0dd81cf1fbe0c1e67383e526062742135c1c1060e134c0218623064209ac4288374860f070434c804300d2134c7ef84dd0cfe073c62c8b5514da2fac17c82b3056e0c1c19482ef039616b46b0837489a7070426945f3a3f654d2269c57f09a60a863118321054116ee1d5839b0d2a163c3fc88e527161c2424a88e28b030064524457f81a2134e02180691fbe0ef224ac2bb10ad116e43680370cf60f0426d43e5893e13c434b86ac877b4e4452440d18c460342033c53300cd) (q (ReplayFast.packedGroup 6 0x397c02e80ef2ae101ae00b80e102f2409c041834b206a09f405b903f034e0a4411e806b01e6397a035c0fb207602dc81f844d002e19e4337867b112e3644035805d007656141ee92a90e9e40e2070c0ed1dea03e481680f31cbe225c3b58812816f03ec81d80b7089e112c4419042816f005c07d903b016e038481e84c9206e3e340798e5f1bea45441328fc3037e0d2a070c0b701c2137400b866f0cf602fc02684d706fe1fc43fc881c81c302dc72f8017112e031c06180c50f3a3bd467d86fb23d63e341328fc306960c3c0e292ae816f031c06280bf206a03b477a80f30f4640b413980b703463e3205bce5f007640b403f889701ba0f6ca0085a92551005e00b803f81da3bd200bc03f017e031c00b80c50f4640b40798e5f112e217a02fc449207100fe05f80c7002e03143d1902d01f640ec4628421002e03ec81d842320720e044198fc3267217b4a5b85cb086602fc06380c50f4640b40798e5f112e1804813826f047a00fc05b8234807f36441818305206a0d6c0ad401781f640ec0638d91207e005c2b1903d007e40dc82083df0996131c43d403f81f640ec23d80c3018a031c3ce8ef501f240b43b580c3018a031c07d903b0f3a3bd40798e5f01f240b444b82d30e161bfc3d485a9007d005e81f805f206e03b477a80f301f2005c1f09038802f03cc72f80f9205a03ec81d844d112e037400b84830f9248dc3b582d2802f03e481680f31cbe03ec81d844d112e031c2109027070210642f68017016f02dc3b14017847a09bc0318233002e050407081a51f1903be44b80b78dfe33ea01fce5f255200fc7f5405f8a1e40fc02f80b71cbe03d4366902c816f03bc81c80b701f640ec226889701ba09d437d87050fde1e646af4275912e33ea077c0fb2076113444b82750f961bfc366902d01de03d428e8ef48f53500467c4275912e03ec81d80dd0906108c77a80ef205a09d43d4405f80be143e77a80ef205a03ec81d8647208641042e1859c80bf03ec81d903f089a225c06e807f1f1a017c0d2850e8f53410c09b904087c3397c01d902d01f640ec44b876b07c1143e3d4850f0f8e1434241842108462302464d02d118b191c8214897912e4102460d1292071225e44b8137118203e481648c1a08603ec456c6472075225e07d80f3152d220e8208137206d217e913876b847a409a366c26f204d147667d8e5e888b18f44a5424d849a217c3b5432b865600a20b9c1730031083634686aa817b188c05e839f041a38fc315420d8d9a18ac28e8266817b1b3435f86bd0c4616a4134820d00da02f20c0c18107f707040dc41818382028c2a283250c4606d444183a9118a11141cc83fb03321a940fd878902ca060406c92b91de50fee311888307321514222812307f5220e0e181c1073e080477943fb8f121a920c0c3fb07320602105c16104152206a3087770fc6306c6cb47458f4e1d141ac8bf503090d4e6bb891285cb1a0c35d82e4805300a408992a10ef21e7c1a940298a8a028c192802903311bc634086f090e3306c28d48659da221f242bd05121260894753485195262d940f98afc90671494a4d4821810634821aed0b91e3241fc1ae901290371a74418867f1ff2207c055435d84860d723fdc1c501b5008e011880908e21b043fd8d8700711fee0118033006a1fea404c6c100f6031c40e94cc82af0e64021402f805e055c43642f18cfe0bc218bc68d27450c1e30b8b6285e31b149a98ff8841716441d4831d013251b40aa840d10521fc4a7f8317060e3bec178874d044107e6311859102c207e4097820a900f178ca3148038fa21de49854801852a080ca7193aa8a270a5428947d5a1fa471a289c1f3049a144ca0b47a196ba1d545f8428fa832551c18d87e701222edc460828f18611e260fe81fb006d000e00180708ebb1fc418c474f8cfa079c086886a8e8f03b4995473980c6021422892228e6f135c26c84a722b5034602c80d0888b021c04584448dcf0c5c33c8154876b103c37383b48e6b0c7467083a9081a20a43f8828d17c51c9e1a380388e231b8435644cf8d063d6a1c1cdfd29c2222a102c4cf099a079a070c0e104090bae1c182ea8e1313f48ac42d781b20b5a1c7c38f082d1ab6310910a8d3f1a445e2469b88c6190222bd03708ae40fa33ac4950dd91916a9a84288a2b0e941ca85150f5518de68883108c4b0e6c43745e187320ea42d089048aeb510401b81fd0fa914562ba8515043116ee0fd81d48b6b0eac3c4458186763bda2bfc6bf0a6e18922bac69711a515ce1cd893a8ab3103c6ac45578d96084c2f283bf25f616f2242c48501b50cb629d832c8aab1af430d896c8a9316445424547874e010a283c53117de2e0415c85911725134e2f48770897f185c90b8b62841f1fcc1078a4488b31a0422c44958c2e183c52044598d062db2215c39907521fe219dc49f161e0cb2174c2b906760ba2110c6bd044110a651d814a868b1af41a244058ae600da0b9c31f076a19dc0b940678a724fb4033420f9556083c53f43fba58633420d0c1a117663dea0d0c19d03423e821dec4e115390ed620793b682e71af42a2840f080a38cc0b48a0b02e50da641b87fd12650d960a98832864f26dc9978b028133103c04c8342860f51c42a6912706c90bee313919e85e3520431b8be285db1ae4552401d857e007214cc1ad0d59) (ReplayFast.packedGroup 6 0x10403880158df647641d8801501873e346fa9151011600247a2801729d6065481a903f066e1e3414288c8812f382477a80e300d60e0481b844b028a40dc04580171f1a13649608467066e09b4008939703463f0c81a8525124a01bc49c406b88e640dc1e48a97028a40f202fc3c7002e01ac02f810880d70f1c00b903f012e53d40354097878e119400b80972252143406189272075030e0048f45002e11347c68ad508fe01d477a81891b09025e232842f086e40ec77a80e3089a3e3403ac07f00123d1400b8101034a450c13685f080d7397c02f83c700123d1401e8fc300d61084217843720763bd40718f8d02f603ec04a406b9c260e0400b91290dd6213c6d88a3f075a1b5481d80592956010c138405f878e005c264903d079e40ec88e842f0a4a1bac2464057870201341f38f1e809f0404991403fa9123e32004c0c300d6005c00484410a7a14cc77a804f206e015c01f9039223a10cc9f0903b207e115c82180e303523f0c0d08f8d0ad2041431885c880af013c81b80e1207a0f241e680db2075013e00484c3018603bca9a403f82b6030c00b800908823bd4070803b812e40f2004c03b2076002481b80e1207a466c72f83cd007640ec8cd8e5f018603c477a805719f61bec38091eb0f2a00fc258812d020e03d201fc0e1207a4644035403b801240dc070903d0186005c1e4803b0f961bfc01f9039009e3bd467d815a809f10dc027403b801240dc01d807501c240f41e4844b08e601ac2b081391cbe039c02f84831dea108467d916b0e020fd43ca85a9008613a203ac0e1207a0f242258381207200fc3e5815b00d61584073805f046a120a01fc0e1207a0f24a8b403ba06e038481e83c90896030c0358561002e00ec1c083972072361477a80e3007d00ee258903701c240f41e4844b00d6158427387db0fba47643e58367207213642a98467293649ac2108ef501c6120a004c15b01de030c004903b2a6a0e9c1e9845f002e123a004c0091dea0dfc070806b007610842119039225241041eb84068077038481e83cf19f61c143cc80df00d6158424184492072022c42f803b20590026070903d0186005c02780f1086e108481d90390892042c72f80e7079e017c3e587c90dfe305ca5e807100ea3fac00492b30802500c09b85f48217015c00b956881df005c07f81071f1a3f0c0ce80ef1dea04a492e87310f32017c084d4f51cbd017e06180f12076005c02780e1207a01ac2b080e7079e017a077cf8d020e3f0c1bf80ef078e0f642828e5e81df3e340838fc3033a042c08480ff01c240f46c8925d22a21c0409c8e5f19f60f3c81d904108be20aa070c4f700d5036e8cd8e5e80bf108421b805f0905030e0e1806a816f33ec06f8d3680d702dc06d83c707c60f9c1e98e5f206e3e34070903900d60d9c77a87b101e245440c780c281c3397c81b903d0282038205bd03b01b63e3405b844b027902de02b80b7038a40dc077819d1f86061c7a4423588463bd20e2c12901b503be077903d2076036c1e3800102fa1bec09c8b2d1cbd069e1f6904082fb47648f583b1002a497209ed03702530f5c82040fb9ae20992077c4fb01b704f407d9037207a069c72f80ef0252454405b80db01e9050621e842f1dea025c81c40ef81f640dc05b916b070203ba094c701079a37d467d903b087a3bd207dc057016e36441bf83ad084203ec7e181292a6a04247c681410b1e42aa0a0c37f1c260f14a138c5f2072111c81f82650a221ca460b8e6d080504a605b805706fe0eb42a29233024602dc02b837f075a03ec7e18017006e216c09e807b030204a42df81372086074c0a085bf1fd640f400b82a701b20a1466c8d39204e40d418b830514da2d545f581f314f905067f58421205a4aa423c8ef5087a22b2094c5a9208103ee05b80db820e061ca9a40b7822612c405b903b09e240f407d8f8d0282071472f80e701b604a45ac89fd09ce1f6c3ca91eb0e02099467d94bd1ec605f206dc0db206e0dfc26184bd016e40ec0e28e5f01ce13c481e80fb1f1a05046c88563207e11aca13915504663f0c13291510e0233eca5e8ef51fd6021c10289c28467015c0448187020e1f7c42641c581f6069e00b860a8283005c1e7860b1cbd036e06d80b720763e340a0815b8272397a0a0cdf522a209940d48fc281b713c481e80b720760f2422583af002e49a47c684d90aba156c06d826d0272397c0738b0b272e068c7e19035030e213419e8f4681f7127c9b380b709e241041eb9037073a0f1c81e903b0962005c0278ef507260fb472f8df5012e45443ca903909ce158c81f883301eb3f0c1328f8c81c3005c07a40b7816e005c07080f588ba1242070c0e107ce397c05b8017147e40dc260903d01df40e404b80a71de9038624580b7802e02dc81b845f12f1030e1328fc2816f13c481e843d085e3bd481c81391cbe025e1e6806b86f6114497a8cfa807f108c896403b889e11348218817207d005e06380c3018a1e7407c8ef5205a1dac01f870b01860314063879d1dea03cc72f803b002e03ec81d80dd0c66025c81c8421247500fe06180c5018e1e7477a80f301de397a00bc0e1007e3f0c0768ef502f63d1402b801701c200fc7e180ed1dea05ec7a28109016e213c669403f807e005c0708179069640d481380b7207e069c07d903b089a0374035902d01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x53945ea403b8a8227cc4be401787b20faca4a866f1a2612ac0198093022220cc304814307b212ac1f581cf0a82513c0088015198e25744b189f0802b524c860400f868e42942ff952b09c242fa001c4f922b2050c001868f09f2518c26c839f07ea118439b8490800713e43478003045a000c1df83bb02ee1b4c36886cf0d1e0e8c36f84f9002a005c007832909aa526489f8497095616b401d839f07b20e941529391007e49c417b403faa56256434094191a6a1dcc3eb84b9022602a476d831b051e05ec3f3403d8f12006200bc1770d9e0eec00a800302ee1b4c36786df0d1e518c27c84d5293212ac01d915d00324b82007c003077e05dc36986cf0dbe1a3c27c8017001e1dc41ec84d5227e12ac2d6803b12b20a94823403b8bce1e5a00bc1770dbe1b3c1dd80150746005a007c1770dbe003a00bc061286e2abc3078929151100562c8839f1691003e3b8834680070eeca31914d07b205dc36884cd28b2157434783bf0d8e13e48ac82fd291a003c10283b907761b4c1d186df28c61a641e3839f074a16943d581ff0cfa20f407f91fb021a08e46ca852f07ee106400a819912f6000c3f390471c7217fca95831b0d0204740bd8b671ade211a001c997283201840014015837229c2001c19903a2037400a8e950006489c409870111461e5442384e8802b3b4c7718e25033a233a007c4cd077e0ee41dd84f902ee1b4c36886c70d9e0e8c36f9463001e253474e839f07b20e9433c8015129a518c8ac868f05fa523400b855d28b2076401b814d088605b4134943912f64e44147898300c219d44949169133a292c540947b14b9005e8ad855f1a6a11646c28ff325ca09a44c18495041e20fa00ac3b90776202c8a6400f8b2a3a72004c0c5050e53ea000c00902520002004c0111cbe0174000800f2072410409b904308aa002481d80e7002a132481f8f8d007e06949058821204d0056008804c8013000400b845f091e10847c680170002005477a845f001e40e48208137208611540048751207d00260088e5f01be00247a2803d034a01d41ab8fc30e5205eca764015887a4792008c041000340dc007903906f611447c6800100760edc0088729182e10042f680150b5e1502022c46f0c85005681b800f20720dec2288001002a00460079039206e3e34000803b06ce0f1c1bd8451002200247a2810100c6021400b819504ca53ac81f8fc3206a023c7f58045009e10043de86e903ae409a027c01701121e340078e6c807700247a28101001e40e41bd8451002e1eb43d88c1722a210040ca826529d640fc7e1903501121e3473640119f1a40dc007903900123d1472f803d007600441b3403b80123d1472f80011f1a04040079039206e0dec22883c7152e0f3481e904106661d4481f8195002b1ca460b8e6d080100463d887b522a21c14057835680033e34000903b084240dc00b80111dea005472f814507ce2de426c4015801e40e4027803a80233e34000903b0842003c81c903708a200247a28d9101e206247e1819d002240b48cd8e5f007a039400a903d009f0f8c6a74015879a01c40be86fa802303c4029843f1a89000621080091e8a04040079039206e0dec0318085002e108c77a805314e2481c22181791f86067400880e701d2397c816814504ae40f48138feb0002075c6724011833a00247a28101206e003c81c80150e52482c8ee873902b209b4288903f035a1e742378010802b067400483571e890046821827b204d003e008800f002a3bd2008c011001e3bd2008c011009b00240a540118022010600b955a802340f4004903700ae40ec1e49037207a00247a2903b0082038c0bc817b1f863e340088579207e158c0264011889600247a280170ac2013481f8525066e15dc0c6856f04aa09b401980112936451c0d18bc1061a40d2026c44b034a013a020c0091e8a01040808f8c808340ec0048f45008201ac81e806d0702017c0268e5f016e33ec40984210dfa1c8409084b1012e025402c83ad0b520fd204bc0091e8a010481d806b207a01b402f804d1cbe204c11c80b708424c0c04a85a5012e1dac81640978c36005ca2d4095811a08fa026c0172ab640ec035903d00da017c0048f4500820254210804d02421c7c39280b50f9a025c81f856309cd025e1c080091e8a20cca5b8b711f86143491a819f040e40d2026c06d07020254210804d0962069c1d64095a07601b407180091e8a010404a870b0e46048425881a7012d017e1e4805f206d01b6035903d207600247a28041002e40e4211806d1cbe030c1e394f4818700247a28041207640f481c842300da397c00b8d7b2ab640da036c3cf016d01ae81d80e300123d1402081451cbe005481c8423235602dc3858a972416132481f803f801200fc7a2400f8116005c21b92071b0a014c035800f07aa384c26491292606187c0338cfd0f6501ae00b84371b0a01ac29c806d27c23382035c017086e361403580c322521362061c4a7031214aa035c017086e481c1c08d8507f62dc2007c00f09e23822007d037086e005c90383eb07c60fa472f903b2882003c07f80c2802b01ac1e383d507d60f8c81b8e5f207633ec225801480d700247a2806b00be132481f8f8d034a0d5c8a8870119f6051472f406b80d640ec22e842f0af901ae0358e5f09e2025a035c0e300d640dc22580091e8a) (q (ReplayFast.packedGroup 6 0x47d49438d068453081c478820f063e2334040807f010624ac713900d0f1e07cc1f980ff1119085607f86172219083e12793e4841b13d43a5420785fe264a102cded1c4d07862e2940c83b3187c1a186e7141a181a0ebcd9b10b905ce0b98b7c827300348b9886129960e9c1cd8139024a5434311878913d904e61cd84eb10c20e8c053849f004a1d7c0eb81d909b204e426a81a929321a4c5ee846d086a07dca128c6f1d2e43441e790d683b30ff40ebc53b001a029c1d383a30ebe4e2c0e2857725e507163608726835313645b784d4834f00d4068c61f0b3e0692053c0d1014e3f241d184f1056d029e2788671017a034424f88ed289e057c05391da834711c4079807a81a30aec00680d1065a02fc06581cf2a35034606882bb057a068c064926907c90346278800d29b21b5406841a58c0a0ad430441a38b9a00da0d0c2c716f9067e215895a82531b148b7878105660b3453e81f315b1007e1d283950ff20efc2f2858f025221b2007c3bf0bca0e7c00f8395074a04a4007914b0f561ffc05f8490833b321c0c0939c8337335c1314195818a4b4a0c7c4a70e99061e24f84d7061213520c1c68b0fc2199c2dc84972329011e3898047101104163e2810482fb177c183417b9456047464f4177894a128c3c4854682eb440c34e4173a54230520b7c755182905b62c8946d0a9216741a9415b8562212c44541598d1249ea00ac60f002905368b488311ef20b1a0a4c1f312dd00ee30b803a828b0c8405e89c48283164435e8bdb169904fe0f78546827b185c6de86ec81531b3c1344079aa1a02a2026c6dd00f100ae1da804c803f007c01541338baa1112096c66b054104a62cd889e800b18d400241238d26116a090c61f1c790446340816e82170fb458c410989520e22083c3ed0b19041630c951c8203184466540ff8c2e36a207dc5970a1503d61218245274100be360858f0c46510403585c110da0ae401740f18c2e22c2077c2910e5d008e35e86bf0046510a075d1c90da25172074c61505e1039e15c804f0aa1039630882f081c70b340f7874481c3185c57940df98de319c501933118b50376341881f03e644ea06dc5912a1a055443587350581030e35c881e816f1a7441a80b58de602be0ef88e88153013c0fc4097873215d204ac29503e6060c692408d8c2a0852043c29b286101e636f85fe80eb0c841a240038bd2000a038c5e3041901b629e883a80d701642d640639cd6416c1138ff680c3420480a82271d19017e0a9888080bb12bc41940578d320b6c0214053873e010a027c59102aa07ec0fe82c1082600da026c6210d7e06040b9896d16f60092025c4a7249501165ea862917ad01067468225210100fea3b8e8c80771a0c0cd40178d06077c25f40158c520a6c37240138c1e185c589401180261b2c00880150a2a1a5c0f282f2802b004c00082cf001e022403e808701163c64745906721663f6c06f8277002a3e8c860819d020a1cf200ac0cd0196004c3658640802700441e381e3002616bc1df8a37059e0054044808b216642b47ed94b50f6245443b28fa2802b004c2c7801103c628dc007847102e9004e00889591c16032c0f185148023000c1cf804315622534008800f0292519a008c39f0086253400181f7129a003c0088541002900461cf8043129a000c0088013001e4c9c0f092d527120df200ad09d1d62089c811401180060e7c0218013129a003ca20800d28aa188c1d287ab0b0a163c6638955002a02344f685d10022321c5568a930e0e18a46ed85f6802307dc5ba400f8006003c1cf80430022004e0438013002b188c4704013810e486400988ca8023050c00784fb0452000c007839f0086005c3658cc7002225341ec85410029005e007839f0c4603ac364807909f6010c4a680030e5a0f9c1ec83950b46005c349856b0aae0a2c38784a7083a00fc177803a807f1e3426c4017801e0f641f386230e5a0e7c07586d50d9e01e427d80430006005c0f4803f1bce0844a0a848506b900fe3118043043a242ca5180d905de0e3401dc1331ffe41e4783907b0846214200bc5150435003e04986cb00960f642d5800f019603349318641001a239c2f388b700822622007c5ab0b4a0e541d1839f002e024c36580030f12003c30284fb07b2024c0f781430e3200fc0e7803a801f16ac2d280930d96003c1468006801f050c00780170f56024c1d18003072a3eac1cf87890d9601145ff81e505ba15042988d5907ee073c3b987c51916109c23d8cc2808b46349e48de91035003e049839f072a005c3c487ab03ca16941d183d909f61b2c0258003008a35649f084690e2a333418084d91066154c3ae800f284a4292022c03f10860114689403f854a0094180813320fd00ee0209391198e2dfc4f98cce802f000c04986cb073e0e8c2d285ab002e00ec1f583d9009600ac68994950cd200fc30485410602010201fc467247610cc2a986e30db600346c6403b80960f641f5802b0066331c01286bd1a2652543048833086619bc233923b0dd60d3c44986e30a421d5a00bc5a50b560e8c1cf80930d96000c00b402b805600c42de401787d60f641f384ab0056024c03c944f1a2652543378017027e041c0918757001a00fc2a0803b00830054008403b8076331a01fc00d0c12119c91d855d104e244a01dc03f039e00ea01fd15d1436) (ReplayFast.packedGroup 6 0x3f7c07d416398822a940688cb7011a0b9a093c5471622324c0c0932f1439045e0f780d1196e0234350882f0ef22ddc3aa8fdf1825034627e80d1022e1b740384117954a1d2c62080d10536023408b85e32131045e0688cab08fa1d2c04683c70402178c87640fba82e304a068caa5196202340688cab0a12517c3a58bcb1882080c00a829b196a371481894a719c10346552808d08fa03445888617052a194c40c82ff09fa0a946e68dcb0ed9034623e856119622a9404683c705fe13f4620829b01a2424c97282d70abe4fe45e58cd722f103462b083c7091606045ef408d81a232dc27184e5192632ac4308b7702260e9c0468c7a81a32a9426e874b188203445e5897501f6324c26f8cab0dba01c4658829b16ee00544008cb5084a2c4435e861b1826019407fc00d032103ee55284dd0e9631041d38c7b0c2a11dc41140d189ba25d4a2f869105fa020465586af09be1b1c3688581192502ce30b8cb2813742641129056810b1a4c94c408396fa1fdc0d040818d220aa203ec47b0c2a211c61d925880cf1a04362404f96ca271c0488ac080974fac5ae4049809e0124025882f0d3a196c35080d10086254c0f780fb046e23c2027c049009620bc02786a100ce01f40408083119a23c4068804303de039c093404f8092012c417889d121d012e027804b0e7e45cc0eb404f810a013c3c58e2700961de4033809b267606cc47b409b809207bc021404f810a013c024804b00861de43b481ef0b4a4cec9b788ff01f622ba042c3a70095013e027806680ff01e42a8404b8f16019c03e8165009601fc4a381170416247203fc165010a02043f28d9700961e2c03f806711aa2524713809a80ff019c2c8807d041604bc07f404b82c607bc02580b302cd012e3b4804b00fe020c45f824b052622520b3c8b91156021404087e51b2e230c3c5873f00ce01fc7138da711660ed442c41638fca1e2c39f80490102021403f804302c602ce03f80b300950596210816703de05920b3c0430091059647880490ef20b1c32f80e881f701fc041825080cf26340248081010a01fc033880d102220c43e287eb0d3a1a8432c868709ba261c0688953091225cc6e0823113010346024839f074e250c271896880cf1adc024867f010a020c30785fd0cae34ba025c04901f61a7447880490d12243c02580d11279012e04080831c4e1e443f5900d03de01240258081010a151c4b98d9712d1012e024804b00ce1a244874067809203ec34e404b809203ec47886bf00ce4d0415c804b130d019e02480fb127a1a64040808312561a84102900d00ce4d0426e811303de0c8431189871bfe30bc1b94127a01a24aa08bce2711b503fe3f2878b0102021407f81271c4e045a093c7e50f16247471380fe822f365c49140ff8102021409340fb927a03fc4788165047220bc0b388c7022e1f043c5808500fe389c0cc818101f625b40b089771b82253a0ccc82f0ef21cfc024808100fe066448488771b4e4cec09f895e833320bc0cc804f8ef201f410581f9009e07bc9c6855083331e2c71387790e7e0124040807f11ee218c99d8da703de151c48e4191841605b20b3c6b70c1e4f140244165905e1de446688f1114e4eac4874163915622fc7138da71b2e22cc42c802b1185044633f876d18920442093c8db1b2e237207fc93d11e220bc3c58e2701a103ee0c0896d122e367460a40d19fbe24aa05cd45f16f901260248207127a366c3a187a525d2229a024c04910fd026e03c89168093264c103820f009224f404d8d6b00fe020c46688f10d06085204dc09b009200641da893d13022334042807f010603fc3b787c50479019e040808300ce2332059c0830ed203fa04dc049119a24ac040808300cf23c49f988a68093019c0248081010a45cc0c84067836a026c06883250a8a019c0cc808100fe04ec770406781a2026c0598ef300ce453a059d4d302ca026c06883250e7602cc05c8059015102ce21780850165034602480fa80cf01fc04182fd1df9012604d808100fe020c02481691db901260c0809b1302019c4a98049010201fc114847b082219847734067810a2604033809b016701fc0418f0080cf15e4068816301360c94033822d1d31019e29c8ba9094e026c0b3807d018a2e44209861f0d7e14e419280b3024e019c13385232256069c134422d8c3e021403f808310ca3c0430f84112256099a0d3c68d10e50646495897312d2365c3f687931c4e23c204dc0a3013603ee0408085034e260204dc09b0a72260407d80a3032211ec4a941918102020c7e540fb886248b204dc1910d9e026c11a898102ce03ec0b480a3045903ee04f80fb0c1108f66e08952846b26040518081010a069e03f895322e625cc4b48dc10fd2365a04dc0a30af2026c11a40d182d208b204dc09b032215e436386cf013e028c06893ed00ce104407d81e50f3503460c8857901460344363857922521a3c99084db071e035c2bd40d18146069c04f807d02ca29a401b409b832208f42bc86cf013e028c1c08a2d0136019c16b84168137026c05180d10a46058c2088865225508f62bc80a3046b26044a9822902d229a420e422d92a608a64c6808500fe37043df87f3249a185404080830bfa0c2c495419183220c9408b824f0db5083e1148325041e045e8fa8085010636bc41281171b6908a603f80830452))) (q (ReplayFast.packedGroup 6 0x539a154ce070c110a9e03480850916336c47e429587360eac3fc42638b22186c9f1425f88ee01a2129c60f0299093612f876c840b543449883ab070d05162cb919e824f14fc09340df8a060202034c0df00d20bf406f81450bc61c22034c0df05fe309c5ae814517560ac4341894506a201a406f831301662bcc102860f0c2a31b462b94ab041607bc2b8877a840b1a0c189876d0f3e4ba4545414598d22d740a28c6d0c1e08145d583131c1e1fd46fe8a8a840b051463682050b5e01a406f831316ba1a0c54588550c1e2be436288190f021934148829b184e0c84174826303de1e820a2c2050b5e01a406f819117e2093436f8b5d04a6315c0c081450afe280c62d805f00e5094e5ae80df0e960c4c15082b2849b01a42d7820501be06445f88a8b0626309c14d842517562d741268c570542517c633424d80d206445f88591030204bc501807300be0e9c62d419192a20c740b0819081ff254407f4205840a2bcc1898a8b002e2d72102c20515e60a5c1a885af0626150442a8a8b097e0a946ea4205984e0bfc06f41278d820812034cb5d052a309c36a86d70d921b3c9798af3054e01a436a86d70d921b3c9798af3052e188462b861b18da1a0c189824d04a64cec5f88a0322d2049c452810382d201ca034c6d50dae1b2436792f315e60a5c3108c570c3631b4341860d06262eac54581f3055201a415c8a03056a2dec3328073221e18ec2678103238d0ad636b90fd19510a5631086d70d9e1b2436a92f31516037c3a5860d06262d745798c570d060a5457082b389ea319a154cc6d16ba2fc42898af2832f4f1c5be40df98de037c0cb8c6c84d304fc44441978cfe0c4c3078af91ff220bc34480771755037e63780df032e01dc134882e83bf077c18342698cfe0c4c45a419795e62d7463780df00ee20bc3bc819703de010c2a381f90302316c5f894611405065ea8682c704d21e8206fc0df18de0aa45d540df95e631bc06f8bab032e1a2434e88390f4e0d440fc8571254e2a2a0cbc1ef11122d7206fcc6f1756227415480df16862b74444843b03de010c2a386a5032e30e206fc82f0ef231bc5ae888903de010c2a380df15d607044d840df98de151c070818101bd0aa630b8784854f07cc54542a18d0601f2147c68b254e45ec8b64287944251ec5e7417589c24cc41b0414b8d320c04000817502950a1633f876d0d8609f635b81a7170509ee15f915c812b138c04a427580ee20bc3bc804303de09d213cc3770ed909d612281a684e719fc3b681a706ed09be0f7876d04db396c3aa833884d30abc132c20b00fd05d661c888913962e7408e868702e9030e5dc80c31595095e08e87ce84ab271c8fc89ea84a31a64021827928a9093e2f580968027004c27088bc8497396c30781f3064d09269d788451179021666d8084848b29343aa8ad2848718540d3423f9cb64b7c616423d8356453a11bc077171d05be0b78b7c8297052c5254235aa1a1cd2116c755074108a655884e5137d087e52b875514f108562dd858f05725454360820f0b0d081618f92888293185c0a4414da2de1994381414b95ae2c9204dc09b1d5d048e1cd886f0b2a002c2d640e18a7a02f44b540ab8c2e02aa068c077105e19fc3b686b901a101de03b80a7074e0e8c2a381ef02462bcc0708b5c824701dc0538123158602ac0d3412380ee1a7432a867f01c22d9c8b984771e122722070c69d0caa19fc0a6881e812b139464d4077812a1a7434386a100ee327c78a84e318d20e94029869d0d0e262435084dd0caa07bc0fd82f10b7a183c1dc8cc512621e2203bc095001a01dc35084dd0d3a1a140708379040a0f0c31185e70246163c10788670c9250a40af80bd2822070c48941238ce619dc25584cd041e052c09142058d3a1a1435084dd06f201dc04a9495040a083e0fe82078752010a102c00d0c46179c2de814b8f120752070c6a109ba1a6400793f4812b1a7434386a1040a025464f8b1b09c631a40da8052812b08140a586bd0d42025430689511792138c00f80e0840b052c35e86a11e2a012c479801e82974e6c0a580958d3a195432d80770d42069c0f7867f0dda45a40cc8e0d00a6081427183cf160e025454e420595e63494545414ba736092403b8ac31d362d4203bc2f9039e1a8426e869d0d0e1a1434c93f513e60efc44c8d13292a129c25494530cda241c109914b00ee0704a9a814a83d35044a6641d780b20d520dac1ef0c2e069e17886550cbe491a024c04905bd068602491d2833717940084199a5561c7457341679fa608620a9c7e302a621c20b2c9590335058e23d81df0c9d049e14b937719d1045e2da8625098903ee10f81e90c71039608e832f059502361cf923a80e701cc65b808d00063182068c073196e02342698c6080e72ddc06880731a1e2c42068c0731622034467f869d105e1de441886170cfe0b1c32f86ec81a301cc5888617011a318465580d10746324a068c4e105c101ce0468c61073e0344649804303de039450e811d26620b34039920e81cb010c0f78c7b01ca175c60940e5808607bc63d81611a6a039465a40d1881602360688cb7011a1a84417877901f6045c0f7933b16ed045e07d8aa501a232dc04686a1105e1de40218b772756049a07dcbcb154a034465b808d0d4220bc3bc8163022e2ddc021854719264cbc50e81811622) (q (ReplayFast.packedGroup 6 0x2361ce800a80f30e74073402b80f200ac33f8957155e29143098b011ff220bc344807714dd00ae015808d00d2139403c80cf148a02645448fdf02b2012a046c08d14de014c0f7802b07462a7427089a8811b01e452280cf00ee3f7c41a80b5151101e606780f10b2201e42a68155011a03c4067802b03f207bc0b0869900d2296411480a7027903c607883a301cd03c60158a9d12ae2abc270824081cf029c00540518a7205a402840cf94b203c4067800b00ee20bc3bc80e714fd033e52c80cf027b00ac4d59331153903c60788a59019e0e8c09f813c82b307bc4df413f8d4220bc3bc875503de014a09eca590056266c9988a7481e300ac272806907460ef401540cf8056033c1de813d132e06040788a44827b010c0f7802b019e296409e84e114ea175c546413d808607bc52c86a1105e1de43aa8a7e819f0e8c1d3804303de29640058077105e1de43aa824314e502de38b8072805702dc09e8077105e1de401580cf16fa3054073c13f0ea9033e09e802b014e0e9c2b3894101a100ae0158a59027a01dc4178779016e1f44950930714e900ae01589ab14b2047454e40b782b20e9c0678159027a01dc418882f0cfe010c0bb88871496293ca578dfb1706195407380b7158505de02181ef027a01dc4178779106219fc16382cd0cbe044c6fd8a8f1122226c76f817700e625049094159805626ac09e81b500860754a8680e702b1075602181ef03aa2a440d341b5836a081c09e8077105e19fc57c8a9a840f06d40ea813d00ee200c41741d592ae04f403b882f1cb629420dac13d2a1a082c0da815982b229620dac5912a1a015c0ab820703aa17020acc13d00ee20bc3bc81ef036a0b3408e8a38819f3f7c09e402b955207240158181027a01dc418867f019e01cc4528a94819f2aa42b3813c80572aa409e8077105e1de40158043128207bc067858f043e05645c982af058e296210fc94126b60342067caa900562504021853f027a01dc418867f019e01440b482c2819f010c0f7813d00ee20bc3bc821f019e48220acc13d00ee09cc4174051863e014466a402b873e00aa0a8c5a903d900ae0348151074e00ac039811f153905464cb867f027a01dc41886ed0c2e291209ec13d039e2aa209ec2b5027a00940a8818102c2506452c8a9505ca29fa0a8c9ab027a00940a882ed00f2265a0a8c0250cfe2964537815904d237ec54e8a95023a08d40a88a7e856b292c52e82b5167a012a15acb3d00a504f634c830114de0a9433f8159148a066409e40cf8d0e01dc41a86f3148a0ad40678aae847f004c11f42c3a9ae01ca15ec52900e50aee64f820315390ace2b380d0848f0af46c04185980e47e45b540f581ea10249d040f5848e06143a0874322d21e9416680f506b10ab6341883e8533188c18e82b903f64ee47ef82d084a71adc6518681030228c43078b850d8a1e047ef947b17b108964d582810932071e0e3807283cf1b5415641dd8d6e094a0d2d39b01a1065e15c807e82231ebc039400b94760e9c8b9804b00d20eac2d585a90222122c0d2800b03ce065c26e84e503ba4c0c10b8225079e3a943a3835f1c5a0b542118bb0844b16a475490e5044a414a10bd2a5042d08962d482990a6a01cc159822506de4252159ca8f07f22a9a14cc13b1be5065e0f3804b0b520444005848b032e051c87642178c7a085c0ff80c50642244a0cbc04b03de065c350882f0ef24b7c16189e102623fe20f3c04b0b52044424581e68017012c088848b0b5216942d5806900162f8427881dc801701a402581110916543435e85a90736079c0058193028e0772005c39b0b4a002c24f8ebd09e20a6426a41e780d23a2c85c83cf09e242fa0d2c4f1004a543435e81110916012c2d4839b0b4a16ac1d5869900d207745f08193093e0c041594193a2aa173c2328e468223012c2d4839b0b4a16ac1d5869909fe073c01286bd2a1a06942b984a10326079c1809155057642fa025c5470222010c025818100d210b400c809528724e6c4584249917a1db209bc7d10cfe09243b641118a8e01a41708073023e010c0258181022204da08fc4e30dee2102088c6b90d861954039869d076a20bc08889208097010c08f859100961ae4061c12f00e5012e08f854700865434025820b05ba010ca8685910a8e04bc039820b0d4220bc3e880f1108a2c1a025c11f0a8e19fc02582df0d4220bc41887d105c201cc42280c30d1232ec58342e18b2204bc02142df8a8e012c16ec06909c604de5e489b2809701a408f85910a8e010c0978073026e138c04a80e12a56012c1c58bc306ca302209bc069023e33842c885470086253409786a1105e1f4403988450d32189c09b82231936356408380e1085e0c041a3952b07dd088e350882f0fa201cc42288350de61ee43bc847d282619441e8822727bd047e02183a700d2047c11186b709c609063508241105d088e5e1806914f6047e5c18ca1271e1a744168783106a1ee441787d10ef2009402184e3265e27644d393ab05620c9c0708a21096a12ec23e8889093a126c08f83d103e2088c02442db977e2a6c64e8bcd1b910b4e29b80728587196c34482c716690b0603988450582504c58381f316d90b0642289a4857701a426e8a3b14c10ad605b8a448133139430b8297150501e604c8078856719f40f387f1123e0b0a099c61b0266) (ReplayFast.packedGroup 6 0x8dc0f7883902961e9c6cf92a6803f2df40028073011a2dfc5b69341093236e2009c02b000a08dc41a86f3001e004c1d38043015607bc0ef81a71585004e0158005046e20d4379882f0ef2003c02b81ef03be26ec561918b160d004635e867d0a9a05549e7831d0a4e0552002c00f0b2e1af4a868011003e00140218013126e246467b4013800a004400780130d7a543400f867b004e1fe41e084f7289d009e15c82af008607bc0348077106a1bcc4178779001e24c433f820f048a009c2aa8d73058e09e2013c04303de0914007802b058e077c5b38087156900161d4800f0022004c002950d1262009c024842b17c901262d48005800a186ca8685970d7a25340358399033e0884109833511be0a8a009c00f0c361af4a868011003e01a403b882f0fca24c434a82cf0b2e16bc009894d00d60dd404a80490732067c21582210e2a35640e98213169e125c03983f71f7641cc82b851b04ee0bd2024c695054e35241718084804b01dc4178779008607bc12282751d75004e00985a90085004e00780111262004c01281812a6a16eca8685e0804f17141098404804b003ca8680110856003c00880130022003c2cb8b9300e61af4a86801f00d2034408f8bc8803746740ab4013872e0812008c0250016003c099861b0b2e004c0358085001e0044012806900160254350882f0fa2006c2ac82c08037003c01281450c4e0044034800b012a1a8441b87fd105e1de430d802703de5434105808308fa15945f982228023073c015802500d2003c099861b0b2e1a641808011002628eca018e8b09da0f3c85c4013801e186c2d4802680231a64180800f0c36009c2d484f7217d003e008800f014e003c0098547001e49a435f80111b1a46740eb40138026069400840138022029c0074011801e0e8c005400f8036003c008801300921adc0258e5b16fa4a4c458404b801e004400980490c46009c0f7860f034d0126311802703de4e3c5c1869d105e1de40d38889059a2efc098811d03022762013c54f0095004e00780110036004c012804b170607bc11f81a680271adc008800f0036183c009802580a628dc0f186ca80271a649fa88b08023003c00d80132872009c008896713e100460138025003619fc0c08011046e20bc57c8a2702ea32e2013c025002650e4007801b0056009c0c08011046e20bc59c8a111705009e9e4802701322c7a013d4392792009a012c013046e20bca1c867f0ef203a2009c00f2792004c0128181008607bc02481311112396a012c01b046e20bc3bc8025001e19fc57c8b83273e0a1a009c00f003600ac11b882f003219fc05a876d0026092c11f40b58ef2033a04cc0b51821012613e8ff8804b19fc11b882f004a4dcc1244025803608dc41a86f30fea326c007802b179a2f0c0088181111e31c412e8c728023003c5e18237106a1fd44168783105e1de400793c900562bec16d8b83141e327433185890b164cec0fa950504060122007c00f1fbe0092007c011003601dc4178779013203c407384dd012a1384034816f182a05cc00782c528c212cc50f88d7144103c60128077105e004404c94390ef219fc124876d0c4625fc57c8c0512c21d5495081ef02260be40788695262210ac2f0821305e503c6096802481cf00ac0128077105e004404c932f28721de433f80f10c423c8c3b689e90eaa505c0f780e706420ea459f8137025b094417c812c826f02f403b882f0fa2163c34a93fd085610e43a440f18cfe0932008c02505f2006c03b882f01e2137404a89f700d2066c09b80110a7250bc253813d0302010c3c483b9289d04f633f80130ed9004600d80f1012a01a40cd815913ee01dc41787790cfe00441d4804303de07f409e4011803603c44fb809500d2066c0ac813f072a004209fc09500d201dc41787790cfe014c0f781fb027b05bc2708248802303c400d809500d2066c09b8011004a059c8a583410abe1a5c5d282f2826f00c412340f180ee20bc33f813d1a6a04dc0ac813f1a6a03c20acc0250646006c00c82b9053218dc6b441378036066c09b8215003104de034807300ee20bc3e88779026e07bc42093de826f34d403b882f0086060409b413d804a4ccca1c8077105e19fc09e813fa7361db209ed333287203c603b882f0ef219fc0c080e984de010a04cce5b1d75009634c801b004a1b8c04c862301e203a403b882f0cfe03443b685371b5a50e2078c0990036396c09e80250c1e03c44fa8c432662029c61c413d804a01dc41c87a725d200aa078c6150c1e060464440e78cfe2be41934099804a01dc4178779005619fc9cd80e680f3031c36081e88037006c1d380792736006c015867f013220bc3bc80e78eda033e32f86b7163e3494789409980ee1a74350839f0caa0b7203cc01b01c20094159801b01c2009403b882f00f2060433f8e9f1cb6026457c8ca08037010c0f780cf01ce01dc417877901e2006c10a8231287209b420f401b819e14cc35f80f112d6039c03b88350de6010c0f7802b003618542798069010e11dc6278209189503c69c880e701d301dc417804303de0a12073c1cf0049033e02181ef1a6a033c073861501d249f459a40e7976e296c644401b80ee20bc3bc8c8916ce32143aa801b17fa0a6c7ef8c30819f01dc417867f019e2be464440cf8c2a034205ac629109102660d8839f00d1)))) (q (q (ReplayFast.packedGroup 6 0x2bc2045c13b0115022604487f102ce048c76d8169033e04a43b98177025a0414029408b815a13c409e949900b611ac24f83a309860e6c3379457039e06ec0e582330736022404580eb16e1057e056846f0412119c35c8e470ee6010c3e2816c827b0e8c05681cf02de122c056849f1bc64b74601813582ae42ea048c3f901223c9c71482371e39048e311800d13d903ae30d8f4d10fa300a06fc031057e45840d787748193091468f40a7835a08a2045c22903ea06c2044c0890116029a056c68f09de1d2c05680710bc6163c36786c70da603ac09185ad0bce4992056c3a30d1e13bc0c3400b801602b42f18ef6815b037c005c00b09e2073c6eb8ce708d645cc7ef813505f20e9c1d183ab073610a40d98b71098605fc053c0c90361002e1d580a7024a002a053c4f107460adc8b9886111da08bc14a400b8d2e127c27883a3056e002c6738dd708d6029c8b983a7015a04f435e81d702be089401c82d9282253d209ec4f107460adc24f86970cfa0abc0b98113074e029c1ba88bb22de04f20bfc1a302fd053611a836a80e7186c03940d181a20482066c077023a020a008c5910022340c0fc40bf84be194a039c01300e602fc0f980e880e702fc30b81c100e61ae405f831f002602d43418e050d8a009c15c82970f4e4d2a065c70d0c1211a406040bf8056007a039c1030d8207dc039808b017e032406580cd1a5605344b6885280e706dc360831f03ee1b6c107857700e5083e18f8e2e836f1b0418f81f70db600ac00c8263036e083c0a6821508de180a131c31f22ba0c5433c9500836f1b8c0db87fa83f707ec1058214849708b49ac402b82c200ac02181c10d6e004c34186c50f4e02d497480e8843f081c10488528393092c857414d820607dc10f40e1829a19747ac404f82d2013a050c0e1014105b608080aa81c316a40b680e10392188c19083a513d9088e0eb81e91f8105b62f580a181c2188c19081c902da038431181c9041a055c2a08e1f1f822a8c0f48f770086028411190eb07f202aa12ec3f90085096e0b380b50296471a12acdfd01d1094e30b801e84a34e148fc8085010e4d4403b424f8026047402b420d8392083402b820d049e0474009424f86e20232126c25f025908962338224849742dc2888fd484931af498181c4809f133c027424782060c7c5ad42458156015c048801e81a33c24068424383be0af2034c3d100d109061e48068847f1204034423d879601a211bc3cd00d108d623e806884630f3c034422d89be01a2114c50d0abd0896286841a8447143420e42218a1a3342039c52b00e5087e2968072842b14bc0394213881e01ca107c41100e505ae0b580728417104c03942098ab601ca103c55d00e508162a9807283f712b403941f78a7201ca0fac53500e507a6299807283bf129c03941d78d7e01ca0c8c4ab082903ee30d819081ab0a2407d400981aa00220eac5bb0531064e0c98b4c83a754341324133826637120dcc363047906d630f8950836348b42af4009819600220d3c25b1aa10696a86820a82ff0cec0bf419f8d06013c68b419d953a29bc1128a58830b11d40344005800a06120cdc00504a505de0028254809f00140274129800a04a20bac005198d05ce002850682df00141384169800a2ffa0b3c0050a6105660028e5882af00140fb414b800a50920a2c005131504fe0028b80827b00144754137800a2652098c00518e904be0028bb4825b00145b24121800a31fa08fc005140d03fe0028a2281e300144dc40e9800a2ac2073c005160903460028b14819f00145e840b5800a3142055c005191502660028c1c812b0014661408d800a328a043c00517f502160028ad8810700146034077800a27aa02bc0051461014e0028ac080a30014521404b800a271a024c005190d010e0028cc8805700140ce4027800a2f6200fc0051641004e0028b84801f1284039400b8d820ae433e4005801e007c0058181008607bc0098005046e20bc3bc917327bd003e005801f0302010c0f78013004e01dc4178779001e05bc27080490eaa00aa024c01f004e01dc41787790026002c0c0804303de003c025816e801f002c00f800f0aaa06e2013c01f004e002c0078555000a4f240c0869d00922df4025c4e106d22d9a024c027000a4f2434e800b003e060402181ef001e20bc3bc855500261d5460a84e100570da45fe4027801e007c0dc800a804b0a6c5cf401f801e001411b882f0ef2015c00981ef003e4f240158ce10c4e212456d87551585007e00f83a9000a003c00f840d0c361644175950d0ff233845c4828d1085007e012801380260e7c00f8263001d007e007801300a6002c0b080508037086c48594d28027002c18f8005001e1a6430d859102c2006c2f5854919c201ac14688288017007c009800b0366003a009c01f001e004c30f8591000a009c34c85eb0551007e00780130746187c013800501fe007c0248781107208da024c04303de08b2013c39f000a1a642f58069001e1644009861f000a25341d381ef01fe04bc11b8073105e047c3bc93de803f003c009861f000a03fc02b86992a1a007c03b882f12621e2475d861516ce54341c8824e803f001400f89ff004e2d0435d8e3116cd009e00780130c3e001407f401f803e003c00985910241007e0468013000a003c015950d1b8a007c07080570416) (q (ReplayFast.packedGroup 6 0x1a0c4b284fd00ea012c64d8051100e1ae415d8c9f0a32381415683b31f1e4f740c1862f0c62045408c81f1066208fc2c481a080eb00e461c860d0c2a183c5e48c7719420694604854b00ad01ce002800305fa13f418b81db0c89019ea2f800480a3071c002404f801a0d12025c2351045012640089dc80872344002403985fe001201bc005043a1c3c33b913c8057240c0534029831e457200fc1090b8e515a009c005024e4464245401184be3e3a007c03908ce50a2002c00b0026019c0078051019a0012007c0291fbe007c01b80510d0600443628781001e326c07f947b019d003e028804b001e1a0c008801f0d8a1e0402782c9055e074a007c6830022007c3628781005600a47ef8049009e01440258137001d00ae02786830022007c3b380430dda1f4c3e1883f00e600ac0214073809e0144014804b011a066c93680ab0ac60402015c7e3005202340cd89fb0155003e16581ef001d007e039801f011a1adc021865f0cba1ae401b8051036a0254025800f03de0b2c3bf87d7096e08b430f802b01f501ce11c806700a21a0c0088073019a059c09440738472013a01bc02900e600dc37086b9027e07a403a403780ee00a41068011006d01de014806700a200447ef8077168a020a039c067009e0262033c30300a2012c0024051838200a2002c0110de20012015c54f03de4222014c08d0052004c008824f0de100a60088029016a02343408051003e019c09f91c7065200ac04c831f1f4d00ae028802a80cf00440468051003e01cc04c8013029203a2028c15900a202d40b388fb00cd00ae074801f0086144c0094029805200ac027405d84261874a9282148053004c014868304b6007a014c0b502960264009805d05ca00a4097405d86560b940554055842602dc04e821e8023004404480550ac20e7c9fa40578b22017202ac6150156183c02185910c1a0174307804304a6069404c808d0c1e010c12980130302126402b815304ad004600882530c2a06040554011802601f404283210c1e010c35e860d0022069438880911935004603e80850c1e010c2c881450c2a18340988055023e088c02f80a1010e1a4c008807f03f233840aa802f0eee19ec15781ef0b860fdc3f180e51a821374a7840858c1e010c30b808480fb183c021861700fa02160b480e7002603c42c8804f010a017c061407d802601f4044409181fe022e0348c1481131854055407d811a015c307804300a2183404c80698b22017c02ec2130c11014e2c881d300a6055202ac6150241009e67b94aa801f0144007833f063a05ac18a400f801e073c028400f80aa19e4028800f104e1534013400f80aa0ae40098c0d001d016e0ef92dc80ab074c013c01300a23f7c007c0510086183c341802b00ae04fc362878115f220643db809506a208e4013804900aa188c2a782350c96194c497888b058e18b414e808d022601a400781f526c901560218af9100a09540ba405384161fc2028c013001600ac02b808d168a0144307804280a306940cb805100160232028c02b0d8212c4029805700a20abc33786790be6004c1808a1680a7183c30a8043034a02aa028c1d3027e00ac0098057023a00da027c04f00e60572027c01f009e004c005817301d2012c06e404f803e004c027800b00ae009c05a808d052e417a027c05300261a0c02886170dda45a4027888b004d01460288053009e004c06e801e80a7004c0298175003e03a4400802680a71adc02186b9039e077c361804f00261b0434985970cfa007c15f800b011a03a40f980e1146e4fd2027c00b0097093c04640498562009a00ed01104623942005c3a3003a0124278829f0daa012c00e83ab053e1b542789173009202b41d18861074e05bc245800b08523edc180821720a61d1c08d836f06be3aa484a90cf1aea1eea025c2b70b59012600e829f0b5201241d380ad01550126027804b015a0e8c00e81f50d7221841d3816f0c2a01245be868301a2383414881e6809302b41d1801d03ea1ae42a18861074e05bc24580490026079c34180ee80931ae40cf807d0091013e056854300ad012e36c85430daa0e9c1d589ed1db5012612e8846803b007405681250736012409b87888093127c05683a3003a01548b983a70b5616942d481ef0226002c99f85930092023c40480c5018e4b745428641027e055c0278f30809300742d485ab093e02b41d19173074e0e6c2c9933f09e207bc089862b25ba03240278e2d1e5a08c411b8f291a863c9200ec3a7003a02b48b984c302260e8c024848b02de13c4095949900b60e6c23580888093007415780ad0116044c2758139293205a410286b922de004a00ec0ad011645cc08983a3003a13ac09c839b01d63b6c0b4804907fa21e4230869b1a86081407b80c11c8e010c02e812d00a602440254049815a022c00e917302260e8c0248125049a06f4056813902d213ac1d1849f00ba13640d48759017605c48ae825080bb02b400582050d7200da024c0ad003a022c27580eb093e0e8c1cd945722e604e40b48edb056e067c09d81350c36064c26c815f040a0304304401d815a022c005917309e2130c1cd81250256044c371801d009204fc00980378a32009a00ec49f074603aca2b8669056e002ca86861b032600dc36d84d904d61824065801d00ba081c06a831881d7002c24f88150492) (ReplayFast.packedGroup 6 0x3940d78128803302040108035005a1fe4007805b00f603341e2814101b205b400c884324ee007200cc00f004200d401687f9078a019c0a080fd00e6075400c400f8056018401e800e80c303fc0669298807b00f4064802b023e0084082805b00f602dc2d48098807b00ac0108595006a00c401694410f12033412c800e8057016c010807b27b618842ca863d03c6033400782eb0422038400ec11f0a8204140ae801f016a01f400e8a2d00c2279c0318bcd009a08ec1168176801f016c01a8031005a00849ed8621001e1fc401e939300fe16a4015806d0a7a03242c180a500ea0634485831880ff04e408d402b807a00849ed800f006a00b4015886901924e4c03a8149043901d602d802100f60262015c00f27b600f49c9805b005500f601a8021005a003c3f893db0062216c369810900ea0ffc0aa8ccd233e00d4010802d0fe200c442d8101282a4ecc66c803d005101d601080350da620a2026c01f046239ca007c05b004201ec9ed803501ca02440988075009a031c3398669001e134203ac05b004201ec072809102ce4f6c310873300ea510431e80c9013501d602d802100f6039404893db0b5201fc03a409181be02c411882411d1d01fe66b862102ce04c4048807f009a031a03fc16719ae034c72b8e711cf608ec03f813481a708f484582272031024600f8115018e024475340c7845a054c0e181590d5901d62d480e500b6008403d93db0c42031c08a80750e56034c06fce91218608dc866407581ca016c010807b27b6188406f80b100b6008403d802d0062216c0b3813100ea03240f68181055e04fc4ed8d9f01a1037e072823104821c6c74780d382ce01d406481a711c1031e00f807901ca501c0b380b19d2608f4862409980ea01f203cc23104823a0202dc0ed01f2031c058803501a6169c04c86d30d9e099c1e2802d006200842cc80790b5a164c02d80f3037e037a079c0b1006a031c07680d30b4e0f1404c86cf01f203cc00585d30da6099c2c9812d29d2061603e8183a08e026c026c04d045a04c2069c0d3006a031c05880cd078905fe11a807681a700d406380b122aa0f14018802d004202644c886cf0c7902c60e681010e6d01d605880750bf500e60848d43007102c642b80b1046e034a01cd4270b0500ae01c818a804b00e40124027807200aa002c027000901e601c807882ef00e451e4127824e001205cc0b900090206040800481fb00e407e41758072493a038c071000905ce01c81d882e300e40e2416f8072066206dc03901b505060a08004809b0134002416d80720b5a0b5d159000905a601c92b882cf00e4a0c416380724b920b0c3170009057e01c820082bb1a7c0024159807209aa0a7c039029d055e01c85e682ab00e45ee4153807217fa0a6c03917c5052e01c8902829300e443a406580ca00120a2c487000904fe01c831a827b22840024139807217ba09bc0392a9504d601c9546826300e4a95412fa9560012096c039282104ae90d8004825300e447a4125807248fa091d26f0009048601c880e823f0bf4002411b8d66001208cc6ab00090456353800482131b7400241078d460012082c69100090406347800481ff1a3400240f7807230c207ac03917d103c601c89f881df00e45cc40eb807230e2074c0391855039e01c89ae81cb00e41a340e380720742070c0390555035601c834c81a300e45a840cf8072310a066c5e30009032e01c8ac4819300e415240c38bd20012060c6a9000902de3588004816b1abc00240b380722b9a056c03915c502ae01c8b9a815300e45cf40a7807224fa050c039189d027601c8c4a813345140024095800a358406384528007000c002404f83ee013a048d01f044e424a046d4bf1031022ea318004810f012c4e0401f800a007c2f48086811307ac1754087800a3fb400f407f801a00e41688164803f001427e8005062e00146f1807f1c2642e461e85a901ae11ac34785f90da2090c0e480870956043400f4087800a17e436988d10eea08840c48d5901520062042c46d0c8101fe85390b5046e3a1401c90b91ac641ec2d48107033101f603e800501122964042811d00fe2aa40018623045a021c0ee8a95155e06940348a7e8113001401c868f14b2021408e817909621a0c5448a4503320a9405986b512ae34a42c885f2810b0014001807f155202144d5808914b21a0c0458aaf0c1e08b40a6408b810a26ac044807f15522964045818105422a52045ca45007200145448a590d0601fc55480030b22058c11a8a9505f6193a044c0050d1e22a435c899712ae0c7c08193d303f609ec37c883c810b022404289aa811300143688e1d0072296408e86d90daa01fc5548a89045a021c54a82d30d7249b407a87d9148a1e040714087845a06141a491770ad9021603f8aa90a8a07dc54a80850c2a092a042c0050da23872041c4fd000901fe002945f0016070c0ce407d80162a7203bc00b00bb00e403b807d1936311c5be86830de2044c02e8c8100fe0044554407f8d721aec35b81f7182a33040b0824680bb151403f86b90d761adc60a8cc10206017203fc039188e060458b900f00fb185c30a8b170302320203bcb7d144a002c025811d0de2183430b860f0c2a2c5c6608c81034a022a008c6150021012e039804a80eb0904058404b953a2db45e180050072000c61c829b0d1e))) (q (q (ReplayFast.packedGroup 6 0x14009801703e6012c08e82cd0efa1bcc3ad801f0b5e006414990f903e605f405780448033001400b801f100202a200bc01f0016004c0108005002e039c08e800900520324065868b04060e0c0ad80ad024a164458685f302de3d0a00bc0131376007c0b78ad10016004c010905f0009004e00f800f019201f42d780050d0605bc001801315a202cc101842515b64e4c00d8aff1b160042009c00f00fa0014001816f01921a0c0f988010c2e25bc0128b9517ae4e4c30d8017176e004c12f8dc6801f00ac004400580fa00142d7801901a20a6c0048027005e0074007909b0a82186c018400f80160024061802702da058c0ba822b0506003c10c401d8012009c068829b003200748188203003e2cd200ec00b005e002401380d1053600745be85af0032032413f8e191c3601940438ce11706183c046864c805f189c3148ce11705007600180d100320a6c11a836c8033002c068801d0012033400c80c916da2b0c5bf802f0d02185c05c8b35040600545c18dc51b164e9a00ec00901a2033400e8b7f003e2cd42128015168203ec5c1402f80162db4061822c804b1adc31486f4803b0a6c06840098016002403e80d1053600745c1860f003e2cd45b68681002a2dfca6f8b411e2623cc041858f00e21b3c369813d00d60dfc3f887d5005e2b0a00ec009003a186c4a68059004a3634561870d0c4e002c5b6868117ee0342012c94d00fa034414d801f166a510406d8b41084a00160028b7e803b002435d8b410d7223cc00f8b3500fa020c30d894d02660164280805316fe164c0ff807119fa1b4c0a64009803a009400486bb00fa007c01981b9019251043b080050a02306413f888512b900ce03e829b1ba1007600580090d6e197435d86c30d72009407580a701ea02844a6805905021bc402980f1022600dc08840098116000c01d9441003e001410d80250106007405e81010076009404180052882007c10d801d03020adc004401d801601740bf848b21da414c11682ba8013002c01d945503de188c012808302321b4c3689441003e001410d868300fa4cec3c086c5007a007401981210292002418a8182807b002ca2a862302321b4c0ab805d2882007c04b878910d605fc24593f102e643b4116897e8067002c8b180331c7e023ca8987368077022c064816f01064264001800b004a01f402e800b045a00ec5834025804a002c00f86bb172a278436186b9178624444a68059168a014c4ee81ff063e040c13d40258016007c5e180250c1a185c307861515a22f5c5db81a500ae06045ca805f13b9009600f807d01162f4c0128683003e01f4054872f1f1e2edc1cf8234806f084c6ac4035846a097c074400182860002016c123000100ae08a80008053041c000402781820002002c0cd0009008602589b4800b00040a38004801306ac06a400581fe046436981090042007c00481210296052400280270a3e4be43ce400581fe046408480090292052c00f8021000a009e31f80ff0051001600f80ff0232042400480210da61b3c0ab86d10d8e04f4a20812f03fa04cc3a981170d96165c0a4814b000a46fc02a886d004e5262014d4410b1e547a004c0ff005205b40b4858f001100a600080ff02321b4436981bf00421b3c0ab8143003e0424014809f014600ac31e8117027a28fc3ff8cda8057000409d802101fe046436986cf02ae00a40c4809f070a028c0df801f0bb21774236806f001603fc08c86c70da61b3c0ab83850bba0c543a98a2d0f1206441d6402981fe046436980210d9e099a010c021003e0efc07f81190d9e04f2010c01f01fe046408486c7004246fc0ca846308be00dc2ed40218002050c064816f213242541188e7c803f047c0004019852e0a6c51940078d720142000c083028a0004021807702be0082000c16100fa000404e816b000e0a6c83e801920ee02540264019848208dc00f919b1ce5001e061816a800305ac061800700020364062807d007a00b4014801f0032124a003c001051600ac0618043000d00ae000802b12b205bc516812a80570a2c06c80c5020a057410880b50d9e1b4c0618493000e007c0b7802b01262552003d08120fa01dc670803e8003000401a8219043a07ac082815d016a02dc367800705d605bc840907d018601dc01fc00b045a2f32000c07d0002080c01f80b7020a009483f403f807e0fb401ec07d1c7e010428b800b0086098402e803d02de08d437786171b763832020c3f1003e010c0bf403f80fa500c966803f0d36021400f80c300f100fe03e92cd28060004020803f00b60f5c026c04d08be30f202dc6472246007a01fc001008200fc2d99296807b03240b78dbc806b08747058105145a02d2018c54129460224a06402da59a023c28b40078baa0784145810503d6001c36780b4805700a4743823d187a42a2014c231048230f4740401d821e043433e4019821204aa007c035001e00745de8018804308d400f40198032003c01a801d078a0364a1380d701aa0404709817100b6165433e80210052534c071402981ae042405d85830a7e00a2010c021003200740078035078a036410e859502a1008600c800f006a00741e280d901ae035410e816d00b6008403d818500fd007600c805b004201ec2ca8031005a03fc066807128821b3c36980c90c7a16b44c881e5003a0c440c2401d8da6) (ReplayFast.packedGroup 4 0x36008853d017a003400740178012033400980168023007c00480cd004e001403e86830026027400b8bd500ee0a6c116823520be28ac00d8019190a122c708801080370024066801300ee08d400b822d013a01f414d8027026e0394842815f2199002e005817a801f003c9794019801e4e4a00bc00b193d005600f80188027007c0078013002e06040018015130a00660168022802b002c03e8003002a004c00b8181003203bc07586150a7e07dc12580aa8033003c0058009004e06043118003064a03ac2d782cf040605940238065130a00d424581f720a208b407485a90b42042c3c38e63019e08dc5f09048802f002c03e80130c46000c00c82030d16005407585af000a03c40a7947b07061df43bf80a10f861fd43eb80fb002e03d431380691c8e03dc1fb861504be109a00cc015003e02a200ac019003e006c4ee801b000a004c03e8019003e16bc1478015027e03ec517401b801e0014009807d003e188c00185af064a06040b2801b0406011c03292f303ee1ae400182030012009c34180110016122c03b817f18ee08b4828401b800a004c03e8683001e0a6c0c08003003e2edc00d801117ae1ae40274019800a01f400c92ec8037183c0124019801605e4401804a802f16c42db401380fa005c00c8013003e012400240198016)) (q (ReplayFast.packedGroup 2 0x3340098971000e2c6a005c01f001203340098bd4800f001403e8001053600240668013275632143be86f3017d000603e829b003e004400480cd004e004c310853d001a03241cc8039000e049c09b80e50001001e006801100120334002807d00262c6c005800701b900060048027210a420c11b80011ce9) (ReplayFast.packedGroup 1 0x600240668013013a002406680130002001430a8c84800b004c0008009019a0054008800700ca005c0028b451455001e00580010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41829 : (runProg 6 (evenMask 217) (s41829,get4 s41829 0) p41829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 51] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s41829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z7513,(R u1 Z3 1)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨Z1894,Z5544,Z1894,Z1894⟩,⟨Z2748,Z6644,Z2748,Z2748⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4120 u63 63) u127 127),(R Z7696 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5117 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2049 56),(R (R Z5737 u63 63) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4328,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5270,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2283 76),Z6040,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R Z6976 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4671 u63 63) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5413 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u80 Z2500 80),Z6368,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3570,(R Z7185 u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3831,Z7561,(R u65 Z22 65)⟩,⟨Z971,Z5038,Z971,Z971⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6713,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z292,(R Z4176 u84 84),(R Z7736 u28 28),Z292⟩,⟨Z1222,(R Z5168 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R (R Z5785 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6867 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4390,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),(R (R Z5312 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3413,Z7018,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R Z4911 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1751 98),Z5443,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z6443 u52 52),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3616,(R (R Z7254 u28 28) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R (R Z7595 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z1083,(R Z5069 u84 84),Z1083,Z1083⟩,⟨(R u98 Z1968 98),(R (R Z5631 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6760 u75 75),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,(R (R Z7768 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5206 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2177 98),(R (R Z5849 u63 63) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6892,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4510 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1585,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨(R u126 Z2391 126),(R Z6184 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z7090,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4942 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u107 Z1805 107),Z5471,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2644,Z6500,Z2644,Z2644⟩,⟨Z3672,(R Z7320 u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R Z7639 u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u85 85),(R Z5091 u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2012 71),(R (R Z5686 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4286 u90 90),(R Z7830 u52 52),(R u7 Z337 7)⟩,⟨Z1368,Z5240,Z1368,Z1368⟩,⟨Z2254,Z5988,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z6922 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,Z4576,Z628,Z628⟩,⟨Z1639,(R Z5366 u90 90),Z1639,Z1639⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3519,(R Z7143 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),Z4967,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1854,Z5514,Z1854,Z1854⟩,⟨Z2665,(R Z6551 u28 28),Z2665,Z2665⟩,⟨Z3732,(R Z7381 u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R Z7520 u52 52),(R u1 Z7 1)⟩,⟨Z938,(R (R Z5011 u63 63) u127 127),Z938,Z938⟩,⟨Z1900,(R (R Z5550 u63 63) u127 127),Z1900,Z1900⟩,⟨(R Z2770 u85 85),Z6660,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4132 u84 84),Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R (R Z5749 u63 63) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4355,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2287 76),Z6059,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4708 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1700 65),Z5419,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),(R Z6404 u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,(R Z7211 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7569 u85 85),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5049,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1948 u46 46),Z5598,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2826 56),Z6725,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z296,(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7750 u28 28),Z296⟩,⟨(R Z1232 u120 120),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5821,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3117,(R Z6876 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4418 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1553,(R Z5316 u90 90),Z1553,Z1553⟩,⟨Z2342,Z6127,Z2342,Z2342⟩,⟨Z3424,(R Z7029 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4919 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5452,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R (R Z6456 u28 28) u85 85),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3620,(R (R Z7263 u52 52) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7613,(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5074 u84 84) u90 90),Z1095,Z1095⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2894 56),Z6774,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4240,Z7783,(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5211,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2220 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3197 126),Z6897,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4523,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1602 u127 127),(R Z5344 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2401,(R Z6200 u75 75),Z2401,Z2401⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1823,Z5486,Z1823,Z1823⟩,⟨Z2649,Z6516,Z2649,Z2649⟩,⟨Z3690,(R Z7334 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4076,(R (R Z7671 u52 52) u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u85 85),(R Z5097 u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u71 Z2019 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),(R Z6818 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4306 u90 90),Z7839,(R u7 Z344 7)⟩,⟨Z1378,Z5247,Z1378,Z1378⟩,⟨(R (R Z2267 u12 12) u43 43),Z6004,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3321,Z6928,Z3321,Z3321⟩⟩,⟨⟨Z635,(R (R Z4587 u63 63) u127 127),Z635,Z635⟩,⟨Z1643,(R Z5375 u90 90),Z1643,Z1643⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6276,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3528,(R Z7156 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),Z4975,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1858 98),(R (R Z5520 u63 63) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u114 Z2706 114),(R (R Z6563 u28 28) u52 52),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3738,(R Z7489 u85 85),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z7527 u28 28),(R u1 Z14 1)⟩,⟨Z954,Z5019,Z954,Z954⟩,⟨Z1911,Z5564,Z1911,Z1911⟩,⟨(R u62 Z2780 62),Z6675,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z267,(R Z4148 u84 84),(R Z7721 u52 52),Z267⟩,⟨Z1182,(R Z5144 u84 84),Z1182,Z1182⟩,⟨(R Z2080 u120 120),Z5764,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),Z6851,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4368 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1495 u85 85),(R (R Z5291 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3380,(R Z6992 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z687,(R (R Z4730 u63 63) u127 127),Z687,Z687⟩,⟨(R u98 Z1739 98),Z5424,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6412 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3595,(R (R Z7234 u75 75) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7584,(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5056 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1954,(R (R Z5607 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u56 Z2832 56),Z6741,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4196,(R Z7755 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R (R Z5831 u63 63) u127 127),Z2136,Z2136⟩,⟨(R Z3121 u122 122),(R Z6883 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4430,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1559,(R Z5322 u90 90),Z1559,Z1559⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨Z3430,(R Z7036 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),Z5457,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2630,(R Z6476 u85 85),Z2630,Z2630⟩,⟨Z3647,(R Z7279 u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,Z7623,(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R Z5078 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6796 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4256 u90 90),Z7790,(R u71 Z328 71)⟩,⟨Z1352,(R (R Z5221 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z5950,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3202 126),(R (R Z6905 u75 75) u85 85),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z606,Z4540,Z606,Z606⟩,⟨Z1606,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1606,Z1606⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6220 u75 75),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3501,(R (R Z7116 u52 52) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z808 80),Z4956,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5492,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2657,(R Z6527 u52 52),Z2657,Z2657⟩,⟨Z3708,(R Z7353 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R Z7682 u85 85),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z5712,Z2024,Z2024⟩,⟨(R u121 Z2958 121),(R Z6825 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7848 u52 52),(R u71 Z364 71)⟩,⟨(R Z1390 u75 75),Z5256,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6016,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3328,(R Z6957 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z647,(R (R Z4646 u63 63) u127 127),Z647,Z647⟩,⟨Z1650,(R Z5392 u90 90),Z1650,Z1650⟩,⟨Z2485,(R Z6288 u52 52),Z2485,Z2485⟩,⟨Z3534,(R Z7168 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z866,Z4983,Z866,Z866⟩,⟨Z1863,(R (R Z5531 u63 63) u127 127),Z1863,Z1863⟩,⟨Z2729,Z6580,Z2729,Z2729⟩,⟨Z3753,Z7497,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,Z7548,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z5032,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,(R (R Z5580 u63 63) u127 127),Z1920,Z1920⟩,⟨(R u62 Z2792 62),Z6699,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z272,(R Z4160 u84 84),(R Z7728 u52 52),Z272⟩,⟨Z1199,(R Z5150 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6863,Z3071,Z3071⟩⟩,⟨⟨Z457,Z4380,Z457,Z457⟩,⟨(R Z1499 u85 85),Z5303,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2319 u46 46),Z6083,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,(R (R Z6999 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z703,(R Z4906 u84 84),Z703,Z703⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5432,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R u121 Z2547 121),Z6431,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R (R Z7246 u52 52) u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7591 u28 28),Z35⟩,⟨Z1076,(R Z5063 u84 84),Z1076,Z1076⟩,⟨(R u98 Z1961 98),(R (R Z5616 u63 63) u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6746 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R (R Z7761 u28 28) u52 52),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5197 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u34 34) u46 46),Z5843,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6888,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4462,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1579 u63 63),(R Z5328 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2384 126),Z6160,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z7064,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z788 80),Z4935,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u107 Z1793 107),Z5465,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2637 u52 52),(R Z6492 u85 85),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,(R Z7287 u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4055,(R Z7632 u52 52),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1116,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z5668,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z6804 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4274 u90 90),(R Z7821 u52 52),(R u71 Z332 71)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5968,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 Z3209 126),(R (R Z6915 u52 52) u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6240,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3509,(R Z7130 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1848 98),(R (R Z5508 u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2661,(R Z6535 u28 28),Z2661,Z2661⟩,⟨Z3715,(R Z7359 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4108,(R Z7691 u28 28),(R u76 Z185 76)⟩,⟨(R u7 Z1143 7),(R Z5110 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2043,Z5728,Z2043,Z2043⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4316,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u76 Z1426 76),Z5263,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2276 107),Z6029,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,Z6967,Z3341,Z3341⟩⟩,⟨⟨Z652,Z4660,Z652,Z652⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨(R u80 Z2493 80),Z6359,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3564,(R (R Z7176 u75 75) u85 85),Z3564,Z3564⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4990 u63 63) u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1879,Z5538,Z1879,Z1879⟩,⟨Z2741,(R Z6596 u52 52),Z2741,Z2741⟩,⟨Z3759,(R Z7503 u85 85),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,Z7515,(R u1 Z4 1)⟩,⟨Z926,(R (R Z5001 u63 63) u127 127),Z926,Z926⟩,⟨Z1895,Z5546,Z1895,Z1895⟩,⟨Z2766,(R Z6648 u52 52),Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4124 u84 84),Z7698,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5119 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5743,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R u76 Z2284 76),Z6048,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,(R Z6978 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2501,Z6383,Z2501,Z2501⟩,⟨Z3572,(R (R Z7186 u52 52) u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3832,(R Z7566 u52 52),(R u65 Z23 65)⟩,⟨Z973,Z5040,Z973,Z973⟩,⟨Z1928,Z5594,Z1928,Z1928⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6721 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z293,(R Z4182 u84 84),(R Z7737 u28 28),Z293⟩,⟨(R Z1229 u84 84),(R Z5170 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R (R Z5788 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,Z6870,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z467 76),Z4391,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1542 126),(R Z5313 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,(R Z6104 u75 75),Z2334,Z2334⟩,⟨Z3415,Z7019,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R Z4913 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5444,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u114 (R u98 Z2592 98) 114),(R Z6444 u52 52),(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3617,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨Z1088,(R Z5071 u84 84),Z1088,Z1088⟩,⟨(R u98 Z1969 98),Z5634,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2877 u127 127),(R (R Z6762 u52 52) u75 75),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4223,Z7777,(R u71 Z320 71)⟩,⟨(R Z1282 u90 90),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u98 Z2180 98),(R (R Z5852 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 Z3181 62),Z6894,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4511 u63 63) u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1590,(R Z5340 u90 90),Z1590,Z1590⟩,⟨(R u126 Z2393 126),(R (R Z6188 u75 75) u85 85),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4945 u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u107 Z1808 107),(R (R Z5472 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2645,Z6508,Z2645,Z2645⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R (R Z7641 u52 52) u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u85 85),(R Z5092 u84 84),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2013 71),Z5689,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6813,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u90 90),(R Z7832 u52 52),(R u7 Z338 7)⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨Z2256,(R Z5991 u28 28),Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),Z6923,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z629,Z4582,Z629,Z629⟩,⟨(R u80 Z1640 80),(R Z5369 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2459,Z6260,Z2459,Z2459⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),Z4969,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1855 98),Z5516,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u114 Z2694 114),(R Z6552 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3733,Z7384,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R Z7522 u28 28),(R u1 Z10 1)⟩,⟨Z940,Z5014,Z940,Z940⟩,⟨Z1902,Z5559,Z1902,Z1902⟩,⟨(R Z2771 u85 85),Z6664,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4136 u84 84),Z7714,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),(R (R Z5752 u63 63) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),(R (R Z6846 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4356,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2288 76),Z6060,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z681 80),Z4716,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1701 65),Z5420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6407,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,(R Z7216 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7574 u85 85),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5050 u63 63) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1949 u34 34) u46 46),Z5601,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u56 Z2828 56),Z6727,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z297,(R Z4191 u90 90),(R Z7751 u28 28),Z297⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5822 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u122 122),Z6877,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4419 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1554,(R Z5317 u90 90),Z1554,Z1554⟩,⟨Z2344,Z6128,Z2344,Z2344⟩,⟨Z3425,Z7031,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R (R Z5453 u63 63) u127 127),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u114 (R u98 Z2605 98) 114),(R Z6460 u85 85),(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3642,(R Z7273 u75 75),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7614,(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),(R (R Z5075 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6775,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R Z7785 u52 52),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),Z5212,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2223 107),Z5890,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3198 126),Z6898,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),Z4524,(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R Z1603 u127 127),(R Z5345 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2403,(R Z6208 u75 75),Z2403,Z2403⟩,⟨Z3495,(R Z7105 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4953,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1825,(R (R Z5487 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2652,Z6517,Z2652,Z2652⟩,⟨Z3691,(R Z7338 u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4082,(R Z7674 u85 85),Z141⟩,⟨Z1128,(R Z5098 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z5703,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R (R Z6819 u28 28) u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4308 u90 90),(R Z7842 u52 52),(R u71 Z361 71)⟩,⟨Z1385,Z5248,Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6008,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z6930 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z641,(R (R Z4588 u63 63) u127 127),Z641,Z641⟩,⟨(R u80 Z1644 80),(R Z5380 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6280,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3530,Z7163,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z853 65),Z4977,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1859 98),Z5522,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6564 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3739,(R Z7491 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R (R Z7529 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5020 u63 63) u127 127),Z958,Z958⟩,⟨Z1914,(R (R Z5565 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z6680,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z268,(R Z4150 u84 84),Z7723,Z268⟩,⟨Z1193,(R Z5146 u84 84),Z1193,Z1193⟩,⟨(R Z2081 u120 120),(R (R Z5767 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6852,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4370,Z440,Z440⟩,⟨Z1496,Z5294,Z1496,Z1496⟩,⟨Z2313,Z6076,Z2313,Z2313⟩,⟨Z3382,(R Z6994 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4731 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u98 Z1740 98),Z5427,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6416,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3596,(R (R (R Z7236 u52 52) u75 75) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7586 u52 52),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5057 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u98 Z1955 98),Z5610,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2851 u63 63),Z6743,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4199,(R (R Z7757 u28 28) u52 52),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z5193 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5833,Z2140,Z2140⟩,⟨(R Z3123 u122 122),(R Z6884 u75 75),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4440,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1574,(R Z5323 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2377 126),Z6148,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7049 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z4926,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5460,Z1788,Z1788⟩,⟨Z2632,(R Z6480 u85 85),Z2632,Z2632⟩,⟨Z3649,(R (R Z7281 u52 52) u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3931,(R Z7625 u52 52),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1102 u30 30),(R (R Z5080 u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z5659,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6799,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u90 90),Z7791,(R u71 Z329 71)⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5956,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3203 126),(R Z6908 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z609,(R (R Z4551 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5352 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6224 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨(R u98 Z1845 98),(R (R Z5493 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2658,(R Z6528 u52 52),Z2658,Z2658⟩,⟨Z3710,(R Z7355 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,Z4096,(R (R Z7683 u52 52) u85 85),Z164⟩,⟨(R u7 Z1137 7),(R Z5104 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z5713,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z6829 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7850,(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1391 u75 75),(R (R Z5257 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2273 107),Z6020,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3333,(R Z6959 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z649,(R (R Z4647 u63 63) u127 127),Z649,Z649⟩,⟨(R u80 Z1651 80),(R Z5393 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2487 80),Z6292,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3545,Z7169,Z3545,Z3545⟩⟩,⟨⟨Z875,Z4984,Z875,Z875⟩,⟨Z1864,Z5532,Z1864,Z1864⟩,⟨Z2732,Z6584,Z2732,Z2732⟩,⟨Z3754,(R Z7499 u52 52),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7553,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5034,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,(R (R Z5583 u63 63) u127 127),Z1921,Z1921⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6700,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z287,(R Z4162 u84 84),Z7729,Z287⟩,⟨(R u56 Z1200 56),(R Z5153 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2091 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6864,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z458,Z4382,Z458,Z458⟩,⟨(R u126 Z1530 126),(R (R Z5306 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2320 u46 46),Z6084,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,Z7005,Z3388,Z3388⟩⟩,⟨⟨Z705,(R Z4907 u84 84),Z705,Z705⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5436,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R (R Z7250 u28 28) u75 75),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨Z1077,(R Z5065 u84 84),Z1077,Z1077⟩,⟨(R u98 Z1962 98),Z5625,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6754 u28 28) u75 75),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4212,(R Z7762 u28 28),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5198 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u34 34) u46 46),Z5845,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6889 u85 85),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4466 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1580,(R Z5330 u90 90),Z1580,Z1580⟩,⟨(R u126 Z2386 126),(R Z6164 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7066 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z4936 u63 63) u127 127),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u107 Z1796 107),Z5466,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2640,(R Z6493 u28 28),Z2640,Z2640⟩,⟨Z3663,(R (R Z7288 u52 52) u75 75),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4056,(R (R Z7633 u28 28) u85 85),Z88⟩,⟨Z1118,(R Z5088 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6806 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4275 u90 90),Z7823,(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5976,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6918,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z623,Z4564,Z623,Z623⟩,⟨(R u80 Z1635 80),(R Z5361 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u107 Z2438 107),Z6244,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z7132 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z825 1),Z4964,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,Z5509,Z1849,Z1849⟩,⟨Z2662,(R Z6536 u28 28),Z2662,Z2662⟩,⟨Z3725,(R (R Z7360 u28 28) u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4114,(R Z7692 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5111 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),(R (R Z5731 u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2963 121),Z6835,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4319,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1427,Z5264,Z1427,Z1427⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6031,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3351,(R Z6969 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2495 80),Z6360,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3566,(R (R Z7178 u28 28) u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u114 Z897 114),Z4992,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨Z2743,Z6600,Z2743,Z2743⟩,⟨Z3760,(R Z7505 u85 85),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,Z7517,(R u1 Z5 1)⟩,⟨Z932,Z5008,Z932,Z932⟩,⟨Z1897,Z5547,Z1897,Z1897⟩,⟨(R Z2767 u85 85),Z6652,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4126 u84 84) u90 90),Z7701,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5123 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R (R Z5746 u63 63) u127 127),Z2061,Z2061⟩,⟨Z3018,(R Z6843 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨Z2285,Z6052,Z2285,Z2285⟩,⟨Z3359,(R (R Z6980 u52 52) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4706 u63 63) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2507,Z6384,Z2507,Z2507⟩,⟨Z3574,(R (R Z7203 u75 75) u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R Z7567 u85 85),(R u65 Z25 65)⟩,⟨Z976,(R (R Z5041 u63 63) u127 127),Z976,Z976⟩,⟨Z1934,Z5596,Z1934,Z1934⟩,⟨(R u126 Z2818 126),Z6722,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7739 u28 28) u52 52),Z294⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3114,(R Z6872 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z470 76),Z4392,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1546 126),(R Z5314 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,Z6108,Z2336,Z2336⟩,⟨Z3420,(R Z7020 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R Z4914 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5446,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6448,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3618,(R Z7261 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,Z7601,(R u1 Z43 1)⟩,⟨Z1089,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1089,Z1089⟩,⟨Z1974,Z5636,Z1974,Z1974⟩,⟨(R u56 Z2881 56),(R Z6767 u85 85),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4228,Z7778,(R u71 Z321 71)⟩,⟨Z1296,Z5209,Z1296,Z1296⟩,⟨(R Z2185 u122 122),(R (R Z5865 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6895,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4512 u63 63) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1600,(R Z5341 u90 90),Z1600,Z1600⟩,⟨(R u126 Z2394 126),(R Z6192 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z798 80),(R Z4947 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨Z2646,Z6512,Z2646,Z2646⟩,⟨Z3677,Z7328,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R (R Z7647 u28 28) u85 85),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u85 85),(R Z5094 u84 84),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2016 71),Z5691,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6814,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4294 u90 90),(R Z7835 u52 52),(R u7 Z340 7)⟩,⟨Z1372,Z5245,Z1372,Z1372⟩,⟨Z2259,(R Z5992 u28 28),Z2259,Z2259⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z631,(R (R Z4585 u63 63) u127 127),Z631,Z631⟩,⟨Z1641,(R Z5371 u90 90),Z1641,Z1641⟩,⟨(R (R Z2475 u46 46) u64 64),Z6268,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),Z4971,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1856 98),Z5517,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u114 Z2695 114),(R Z6555 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3735,Z7392,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R Z7524 u28 28),(R u1 Z12 1)⟩,⟨Z942,Z5016,Z942,Z942⟩,⟨Z1903,Z5561,Z1903,Z1903⟩,⟨Z2772,(R Z6668 u52 52),Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4139 u84 84),(R Z7716 u52 52),Z247⟩,⟨(R u71 Z1175 71),(R Z5138 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z5761,Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z6847 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4366 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z5288,Z1476,Z1476⟩,⟨Z2295,(R Z6063 u28 28),Z2295,Z2295⟩,⟨Z3376,Z6987,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4719 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1703 65),Z5421,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6408,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R (R Z7217 u28 28) u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5052,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1950 u34 34) u46 46),Z5604,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u56 Z2829 56),(R Z6729 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z298,(R Z4192 u90 90),(R (R Z7752 u28 28) u52 52),Z298⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5188 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u122 122),Z6878,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4420 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1555,(R Z5319 u90 90),Z1555,Z1555⟩,⟨Z2345,(R Z6131 u28 28),Z2345,Z2345⟩,⟨Z3427,(R Z7032 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4922,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u98 Z1760 98),Z5454,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6468 u85 85),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3644,(R Z7274 u75 75),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3881,(R Z7616 u52 52),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1098 u30 30),(R (R Z5076 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1986 7),Z5648,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6777 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4251 u63 63) u127 127),Z7787,(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5215,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z5902,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3199 126),(R Z6899 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨(R Z1604 u127 127),(R Z5347 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2423 u43 43),(R Z6212 u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z7109 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4954,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨Z2655,Z6519,Z2655,Z2655⟩,⟨Z3696,(R Z7339 u85 85),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z160,Z4084,(R (R Z7676 u52 52) u85 85),Z160⟩,⟨Z1129,(R Z5100 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R Z5704 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),(R Z6820 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7844 u52 52),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1388 u75 75),Z5251,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2270 107),Z6011,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩,⟨⟨Z644,Z4624,Z644,Z644⟩,⟨(R u80 Z1646 80),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6284,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3531,(R Z7165 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4978 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u98 Z1860 98),Z5524,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2719,(R Z6568 u28 28),Z2719,Z2719⟩,⟨Z3741,Z7494,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R Z7530 u28 28),(R u1 Z16 1)⟩,⟨Z961,Z5029,Z961,Z961⟩,⟨Z1918,(R (R Z5571 u63 63) u127 127),Z1918,Z1918⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6684 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z269,(R Z4151 u84 84),(R Z7725 u52 52),Z269⟩,⟨(R u56 Z1195 56),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2082 u120 120),Z5769,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3059 121),(R Z6854 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,Z4372,Z446,Z446⟩,⟨(R Z1497 u85 85),Z5296,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2316 u46 46),Z6080,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,(R Z6996 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4732 u63 63) u127 127),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R Z5430 u63 63) u127 127),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6424,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3609,(R (R Z7238 u28 28) u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨Z1047,(R Z5058 u84 84),Z1047,Z1047⟩,⟨(R u98 Z1956 98),Z5613,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2863,Z6744,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z311 7),Z4200,(R Z7759 u28 28),(R u7 Z311 7)⟩,⟨(R u57 Z1245 57),(R Z5195 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z5834 u63 63) u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3124,Z6885,Z3124,Z3124⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4442,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1577 u63 63),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2380 126),Z6151,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R (R Z7051 u52 52) u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4927,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1790 u43 43),Z5462,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u52 52),(R Z6484 u85 85),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R Z7283 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u84 84),Z7627,(R u65 Z69 65)⟩,⟨Z1113,(R (R Z5081 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z5661,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6801,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R Z7792 u52 52),(R u71 Z330 71)⟩,⟨Z1358,Z5227,Z1358,Z1358⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5960,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 Z3207 126),(R Z6910 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,Z4558,Z615,Z615⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5353 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2429,(R (R Z6228 u52 52) u75 75),Z2429,Z2429⟩,⟨Z3505,(R Z7126 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1846 98),(R (R Z5502 u63 63) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2659,Z6529,Z2659,Z2659⟩,⟨Z3712,(R Z7357 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4102,(R Z7688 u28 28),(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5105 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6830,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4313,(R Z7851 u52 52),(R u71 Z366 71)⟩,⟨(R Z1392 u75 75),Z5258,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2274 107),(R Z6024 u52 52),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z650,(R (R Z4648 u63 63) u127 127),Z650,Z650⟩,⟨(R u80 Z1652 80),(R Z5395 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2489 80),Z6352,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3547,(R Z7170 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z878,Z4987,Z878,Z878⟩,⟨Z1869,Z5534,Z1869,Z1869⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3756,(R Z7501 u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7555 u52 52),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R Z5035 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,(R (R Z5586 u63 63) u127 127),Z1922,Z1922⟩,⟨(R u126 Z2806 126),Z6708,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R Z4164 u84 84),(R Z7732 u52 52),Z289⟩,⟨Z1203,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨(R u57 Z2093 57),Z5779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6865,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z459,Z4383,Z459,Z459⟩,⟨(R u126 Z1535 126),Z5308,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,Z6092,Z2323,Z2323⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R Z4908 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1749 98),Z5438,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 Z2550 121),Z6436,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3614,(R (R Z7252 u28 28) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7593 u28 28),(R u1 Z37 1)⟩,⟨Z1079,(R Z5066 u84 84),Z1079,Z1079⟩,⟨(R u98 Z1963 98),Z5628,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2874 u120 120),(R Z6757 u75 75),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4214,(R Z7763 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5201 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u98 Z2171 98),(R (R Z5846 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6890,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4467 u63 63) u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1581,(R Z5332 u90 90),Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z6168,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4937 u90 90),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1797,Z5468,Z1797,Z1797⟩,⟨Z2642,(R Z6495 u28 28),Z2642,Z2642⟩,⟨Z3665,(R Z7308 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u90 90),(R Z7634 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5089 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),Z6807,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z334,(R Z4283 u90 90),(R Z7825 u52 52),Z334⟩,⟨(R Z1364 u28 28),Z5235,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨(R u126 Z3302 126),(R Z6920 u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,Z4570,Z625,Z625⟩,⟨Z1637,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1637,Z1637⟩,⟨(R u107 Z2440 107),(R Z6248 u85 85),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3515,(R Z7133 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4965 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5511,Z1850,Z1850⟩,⟨Z2663,(R Z6544 u28 28),Z2663,Z2663⟩,⟨Z3727,Z7366,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z194,Z4116,(R Z7693 u28 28),Z194⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z5734,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6837 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4325,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u76 Z1430 76),Z5266,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6032,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3352,(R (R Z6972 u28 28) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4669 u63 63) u127 127),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u1 Z1674 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2498 80),(R Z6363 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3568,(R Z7179 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u114 Z909 114),Z4995,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1888,(R (R Z5541 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2744,Z6632,Z2744,Z2744⟩,⟨Z3762,(R (R Z7510 u52 52) u85 85),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7518,(R u1 Z6 1)⟩,⟨Z935,Z5010,Z935,Z935⟩,⟨Z1899,Z5549,Z1899,Z1899⟩,⟨(R Z2769 u85 85),Z6656,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4128 u84 84) u90 90),(R Z7703 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,Z5748,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z6844 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R (R Z5276 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2286 76),(R Z6056 u85 85),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4707 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1698 65),Z5418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6400,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7208 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R (R Z7568 u28 28) u85 85),(R u65 Z26 65)⟩,⟨Z982,Z5047,Z982,Z982⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5597 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2825,Z6724,Z2825,Z2825⟩⟩,⟨⟨Z295,(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7749 u28 28),Z295⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5174 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5819,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3115,Z6874,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z477 76),Z4408,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1547 u90 90),(R Z5315 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2339,(R Z6124 u85 85),Z2339,Z2339⟩,⟨Z3422,Z7023,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z4917 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5447,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u114 (R u98 Z2598 98) 114),(R Z6452 u85 85),(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3619,(R Z7262 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z7603 u52 52),(R u65 Z62 65)⟩,⟨Z1092,(R (R Z5073 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1977,(R (R Z5637 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u56 Z2888 56),Z6772,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4239,(R Z7780 u52 52),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5210,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2217 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3195 126),Z6896,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4515,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1601 u127 127),(R Z5342 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2396,(R (R Z6196 u28 28) u75 75),Z2396,Z2396⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z799 80),(R Z4950 u90 90),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1818,Z5484,Z1818,Z1818⟩,⟨Z2647,Z6515,Z2647,Z2647⟩,⟨Z3689,(R Z7332 u85 85),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R (R (R Z7650 u28 28) u52 52) u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u85 85),(R Z5095 u84 84),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2018 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),(R Z6816 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4300 u90 90),Z7837,(R u7 Z341 7)⟩,⟨Z1376,(R (R Z5246 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u43 43),Z5996,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨Z632,(R (R Z4586 u63 63) u127 127),Z632,Z632⟩,⟨(R u80 Z1642 80),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3524,Z7155,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),Z4972,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1857 98),Z5519,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩,⟨Z3737,(R Z7393 u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨Z943,Z5017,Z943,Z943⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6672,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z259,(R Z4144 u84 84),Z7719,Z259⟩,⟨(R Z1177 u85 85),(R Z5141 u84 84),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z2079 u120 120),Z5763,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6849,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4367 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨Z2308,(R Z6064 u28 28),Z2308,Z2308⟩,⟨Z3378,(R Z6990 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z4720 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5423,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6411 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3594,(R Z7220 u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7581,(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5053 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u98 Z1951 98),Z5606,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u56 Z2831 56),(R Z6738 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R Z7754 u28 28),(R u7 Z304 7)⟩,⟨Z1235,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u122 122),(R Z6879 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4428,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1556,(R Z5320 u90 90),Z1556,Z1556⟩,⟨Z2346,(R Z6132 u28 28),Z2346,Z2346⟩,⟨Z3428,Z7033,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨Z2613,(R Z6472 u85 85),Z2613,Z2613⟩,⟨Z3645,(R (R Z7276 u52 52) u75 75),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3903 u84 84),Z7619,(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R (R Z5077 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1987 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6794 u85 85),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4252 u63 63) u127 127),(R Z7789 u52 52),(R u71 Z327 71)⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5930,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3201 126),Z6900,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z603,Z4539,Z603,Z603⟩,⟨(R Z1605 u127 127),(R Z5350 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6216 u75 75),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3500,(R Z7114 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4955,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1836,Z5490,Z1836,Z1836⟩,⟨Z2656,Z6524,Z2656,Z2656⟩,⟨Z3707,Z7349,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4093,(R Z7678 u85 85),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),(R Z6822 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7845,(R u71 Z363 71)⟩,⟨Z1389,Z5254,Z1389,Z1389⟩,⟨(R u107 Z2271 107),Z6012,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,Z6954,Z3326,Z3326⟩⟩,⟨⟨Z646,Z4636,Z646,Z646⟩,⟨(R u80 Z1649 80),(R Z5390 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2484 80),(R Z6287 u52 52),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3533,Z7167,Z3533,Z3533⟩⟩,⟨⟨Z864,Z4979,Z864,Z864⟩,⟨Z1861,Z5525,Z1861,Z1861⟩,⟨Z2723,Z6576,Z2723,Z2723⟩,⟨Z3750,Z7496,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7547,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z5577,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6688,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z270,(R Z4152 u84 84),Z7727,Z270⟩,⟨(R u56 Z1197 56),(R Z5149 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6855,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z450,Z4379,Z450,Z450⟩,⟨(R Z1498 u85 85),(R (R Z5297 u63 63) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2318 u46 46),Z6081,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,(R Z6997 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4905 u84 84) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u98 Z1743 98),Z5431,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2544 121),Z6428,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,(R Z7244 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨Z1049,(R Z5059 u84 84),Z1049,Z1049⟩,⟨(R u98 Z1957 98),Z5615,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2864,Z6745,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),Z4204,(R Z7760 u28 28),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z5196 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),(R (R Z5837 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6887,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4456,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1578 u63 63),(R Z5327 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),Z6152,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z7063,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z787 80),Z4933,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1791 u43 43),(R (R Z5463 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2635 u52 52),(R (R Z6488 u52 52) u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,(R (R Z7285 u52 52) u75 75),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4052 u84 84),(R Z7628 u52 52),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1114,(R (R Z5083 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6802,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u90 90),Z7793,(R u71 Z331 71)⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z5964 u75 75),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u126 Z3208 126),(R Z6913 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,Z4560,Z620,Z620⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5355 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u107 Z2432 107),(R Z6232 u75 75),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,(R Z7128 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),Z4961,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1847 98),(R (R Z5505 u63 63) u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2660,Z6532,Z2660,Z2660⟩,⟨Z3713,(R Z7358 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4107,(R Z7690 u28 28),(R u76 Z182 76)⟩,⟨(R u7 Z1141 7),(R Z5107 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R (R Z5716 u63 63) u127 127),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),Z6832,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4315,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u75 75),Z5261,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6028,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨Z651,Z4659,Z651,Z651⟩,⟨Z1654,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1654,Z1654⟩,⟨(R u80 Z2490 80),(R Z6356 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3563,(R Z7172 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z885,Z4989,Z885,Z885⟩,⟨Z1871,Z5535,Z1871,Z1871⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,⟨Z3757,(R (R Z7502 u28 28) u85 85),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7557,(R u65 Z21 65)⟩,⟨Z969,Z5037,Z969,Z969⟩,⟨Z1923,Z5588,Z1923,Z1923⟩,⟨(R u126 Z2807 126),(R Z6712 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,(R Z4170 u84 84),(R Z7734 u28 28),Z290⟩,⟨Z1210,(R Z5165 u84 84),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5782 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6866,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z460,Z4384,Z460,Z460⟩,⟨(R u126 Z1536 126),(R (R Z5309 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2325,(R Z6095 u52 52),Z2325,Z2325⟩,⟨Z3412,Z7017,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R Z4909 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R Z5442 u63 63) u127 127),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3615,(R (R Z7253 u28 28) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨Z1082,(R Z5068 u84 84),Z1082,Z1082⟩,⟨Z1966,Z5630,Z1966,Z1966⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6759 u75 75),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4215,(R (R Z7764 u28 28) u52 52),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5204 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u98 Z2173 98),Z5848,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4468 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1582,(R Z5333 u90 90),Z1582,Z1582⟩,⟨(R u126 Z2390 126),(R Z6172 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z7088,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4938 u90 90),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u107 Z1799 107),Z5469,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2643,(R Z6496 u28 28),Z2643,Z2643⟩,⟨Z3671,Z7309,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u90 90),(R Z7636 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R Z5090 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2010 71),Z5683,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2944 57),(R Z6808 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4284 u90 90),(R Z7828 u52 52),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5237,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,(R Z5984 u85 85),Z2253,Z2253⟩,⟨(R u126 Z3303 126),Z6921,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,Z4575,Z626,Z626⟩,⟨(R u80 Z1638 80),(R Z5363 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2451 u127 127),Z6252,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),Z4966,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1852,Z5513,Z1852,Z1852⟩,⟨Z2664,(R Z6548 u28 28),Z2664,Z2664⟩,⟨Z3729,Z7367,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4119 u63 63) u127 127),(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,Z5736,Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4327,Z387,Z387⟩,⟨(R u76 Z1439 76),(R (R Z5267 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),(R Z6036 u75 75),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,(R Z6973 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4670 u63 63) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u80 Z2499 80),(R Z6364 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3569,(R Z7184 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4997,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z5543,Z1893,Z1893⟩,⟨Z2746,Z6636,Z2746,Z2746⟩,⟨Z3763,(R Z7512 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41829 ok41829)
