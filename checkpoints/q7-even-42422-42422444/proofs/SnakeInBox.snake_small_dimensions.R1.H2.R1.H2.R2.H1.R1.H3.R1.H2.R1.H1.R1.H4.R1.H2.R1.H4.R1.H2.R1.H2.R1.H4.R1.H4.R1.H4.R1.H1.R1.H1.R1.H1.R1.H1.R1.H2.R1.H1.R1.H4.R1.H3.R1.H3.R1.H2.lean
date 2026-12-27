import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s34472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 864774697110732824) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6644359235) (lf 1035947767908483158) (lf 6644359235) (lf 6644359235)) (node (lf 123709890896033) (lf 6493992585651732906004) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95117487743109) (lf 3391835) (lf 95117487743109) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 109962706092076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699792580) (lf 909809595953266710) (lf 114362699792580) (lf 114362699792580)) (node (lf 991337) (lf 7674755346455666966554) (lf 991337) (lf 991337))) (node (node (lf 14161191059) (lf 83568521052171) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 119860458373196) (lf 4362477615) (lf 4362477615)) (node (lf 13893198023) (lf 1103509464806129726) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 1008916274136809483) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559227) (lf 1008911876090413120) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449786056728) (lf 8560027917512914272268) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 141304358887647) (lf 8781695136252470034526) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 981868287690981400) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 1144034160576069722) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 9371810775139363586092) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 999887086058979360) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248842) (lf 828759099197227040) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 702645114753925252) (lf 11543830572) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466419) (lf 15435874390) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1103509466014089296) (lf 123709085556937) (lf 123709085556937)) (node (lf 1108019663920054450) (lf 936849888971980842) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86322065875085) (lf 136348502523988) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 9150503904843137646664) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867210) (lf 8781415867995595816972) (lf 999920078253867210) (lf 999920078253867210)) (lf 17248821441))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1103473177566429196) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108608643271) (lf 6125039693076896153626) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 3359091) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 1116987273641754668) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 134702523793446) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 8191102056431446442020) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 688139) (lf 1253401) (lf 1253401)) (node (lf 12013854871) (lf 139653412798566) (lf 12013854871) (lf 12013854871)) (node (lf 119860928987282) (lf 7674512144379207122956) (lf 119860928987282) (lf 119860928987282)) (node (lf 17114783975) (lf 8560226095687728234544) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 8191246158425383026700) (lf 69825364451415) (lf 69825364451415)) (lf 3178765))) (node (node (node (lf 106507) (lf 3391821) (lf 106507) (lf 106507)) (node (lf 6912598055) (lf 8043681221830785957916) (lf 6912598055) (lf 6912598055)) (node (lf 598087) (lf 1103486372243030036) (lf 598087) (lf 598087)) (node (lf 8781695141208057757862) (lf 7674611231267590848538) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898083468) (lf 1103490772168654896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 7305793448880598712356) (lf 7449976913) (lf 7449976913))) (node (node (lf 101165338640532) (lf 864793387331960843) (lf 101165338640532) (lf 101165338640532)) (node (lf 34638576050203) (lf 1116994970223149114) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885321) (lf 828747003226963980) (lf 8120885321) (lf 8120885321)) (node (lf 2105589) (lf 999913478834339920) (lf 2105589) (lf 2105589))) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 9150621000632472748108) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 828744804740546580) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211543)))) (node (node (node (node (lf 286731) (lf 3211559) (lf 286731) (lf 286731)) (node (lf 106113677910169) (lf 900803494129762328) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 1117015860944044118) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564941984) (lf 828759098391920660) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112711552868493) (lf 3162463) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 127557309112516) (lf 1103509462121775126) (lf 127557309112516) (lf 127557309112516)) (node (lf 16644907238) (lf 8781587012478017601562) (lf 16644907238) (lf 16644907238))) (node (node (lf 12013756563) (lf 1116976279532273688) (lf 12013756563) (lf 12013756563)) (node (lf 401453) (lf 136353133035596) (lf 401453) (lf 401453)) (node (lf 16040714439) (lf 1103512763743715396) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 8043618171440365453450) (lf 1008918473160097803) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002698) (lf 7453232280287582666764) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 140204310388927))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773776) (lf 1143997876692238360) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112163609419970) (lf 1117015860944076896) (lf 112163609419970) (lf 112163609419970)) (node (lf 107598678076771388835266596) (lf 8560027923010472411158) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (node (lf 11068532859376786292748) (lf 918828888695078956) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162635) (lf 792723702625468452) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857051963562) (lf 909828290536620064) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85771907383428) (lf 918828887084204043) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824099) (lf 14630551642) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 5534689831825006821388) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958549) (lf 891813893100847152) (lf 958549) (lf 958549))) (node (node (lf 88521223348365) (lf 123151745466379) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 1008916274136907848) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 8191147079233580695564) (lf 15101305051) (lf 15101305051)) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 10469670940) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 999876090942701580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 7453205266386399789082) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 112162668904506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 1103490771497566246) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735087) (lf 828759099465662500) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797335) (lf 1138774) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 8043681238323460374586) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6376054855) (lf 6051207673089068548108) (lf 6376054855) (lf 6376054855)) (node (lf 1693419988264583272) (lf 936853188446388286) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375612447) (lf 6346382606463792283672) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 9150593976835685220424) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424664186958) (lf 8191264172823892541452) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326221))) (node (node (node (lf 1155211) (lf 3211601) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 981870486714220572) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 1103496267847827476) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 7453277323980437848090) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 1103503966308384816) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 8560289139485441769508) (lf 7449747505) (lf 7449747505))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 8265042170506912530496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967253) (lf 7674539165976971395084) (lf 8120967253) (lf 8120967253)) (node (lf 2007277) (lf 1071978769453793374) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 10201235480) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 6711590996) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144036915530023070) (lf 7305604288900155785236) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326231)))) (node (node (node (node (lf 548899) (lf 3457321) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 8486403077401597247512) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161633475) (lf 139646433263702) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7674755343157132083220) (lf 1859683) (lf 1859683))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 139649520484396) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 1103472079396962336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960227) (lf 8191093047033168429088) (lf 16040960227) (lf 16040960227))) (node (node (lf 46731190509587) (lf 837755296490422283) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 15033172052) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436448841) (lf 1103503967784779846) (lf 5436448841) (lf 5436448841)) (node (lf 2007251) (lf 8191246172719034187814) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 9060401236) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350227) (lf 6494019602851450667020) (lf 122610379350227) (lf 122610379350227)) (lf 1153061708849987774))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 9372063005305799114848) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029942616103) (lf 828759098526138390) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3285391) (lf 1187979) (lf 1187979)) (node (lf 130304007577771) (lf 1116987273641623596) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 1103492970386636836) (lf 59928820162573) (lf 59928820162573)) (node (lf 892973) (lf 8560226086891635212320) (lf 892973) (lf 892973))) (node (node (lf 10256777031044749778962) (lf 1008900880973791243) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12416606359) (lf 15033204832) (lf 12416606359) (lf 12416606359)) (node (lf 1008921229322158224) (lf 6124985642184786214924) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 1044936280431722544) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386137229) (lf 136348502523990) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 1144024264971288648) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 999900281742016524) (lf 15101304989) (lf 15101304989)) (lf 3449251))) (node (node (node (lf 882795696851353733) (lf 3260743) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 6778363941) (lf 10469802012) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 1071933685383413772) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 6272640667264605274138) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139277) (lf 3539321) (lf 139277) (lf 139277)) (node (lf 8707709976289488437388) (lf 123157785346106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 1103512761730449446) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 7453277329477995986980) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797333) (lf 15033524320) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287171734) (lf 9371846811632964010042) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232641372183) (lf 7010438364923710062604) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284664) (lf 909835988728627270) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4228112407) (lf 94568200896536) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 9150620998433449492552) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 8781587004781436207116) (lf 123710025195727) (lf 123710025195727)) (lf 3260687))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 319525) (lf 85768618557468) (lf 319525) (lf 319525)) (node (lf 663625) (lf 1103512760522489876) (lf 663625) (lf 663625)) (node (lf 7047274597) (lf 909828290133966874) (lf 7047274597) (lf 7047274597))) (node (node (lf 936845490254913676) (lf 3539327) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11745452199) (lf 13422477384) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260282928) (lf 7010555472807673069606) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 87421711769747) (lf 105558753935371) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 918839883811356736) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868889) (lf 6272613637970259607564) (lf 8120868889) (lf 8120868889)) (node (lf 1941693) (lf 8560199085085080240196) (lf 1941693) (lf 1941693))) (node (node (lf 35736342732825) (lf 10201366552) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595480224) (lf 123152013983828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332689952801) (lf 6125039689778361270292) (lf 53332689952801) (lf 53332689952801)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 83568655761432) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 1008926170010091610) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 134702523744288) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 7674593220167616217120) (lf 16040878283) (lf 16040878283))) (node (node (lf 83418980732527781374738436) (lf 85767544340491) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 17046683732) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553310987325458780586000) (lf 1103496271471706186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 8781695105466144456742) (lf 2023603) (lf 2023603))) (node (node (lf 1279038238836817932) (lf 123154362794068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251527134608856825886) (lf 918844280918343752) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (lf 17249067233))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 11208532131) (lf 9372062965723380514840) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347394) (lf 16443179131) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 61029808136231) (lf 8781442895090918227990) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 981879283478380588) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531337228) (lf 1103512761596231716) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941709) (lf 828753601907441700) (lf 1941709) (lf 1941709))) (node (node (lf 10268893331) (lf 12886007872) (lf 10268893331) (lf 10268893331)) (node (lf 16577405095) (lf 15435874404) (lf 16577405095) (lf 16577405095)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7305793455477668479024) (lf 7986798679) (lf 7986798679))) (node (node (lf 8117414157133615939732) (lf 119853479051275) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551866527) (lf 1117002666804428872) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 7453340366678639755276) (lf 69825498701915) (lf 69825498701915)) (lf 3211529))) (node (node (node (lf 598033) (lf 3195211) (lf 598033) (lf 598033)) (node (lf 11074289796) (lf 8043618171436002656284) (lf 11074289796) (lf 11074289796)) (node (lf 5436416071) (lf 1103473178103300116) (lf 5436416071) (lf 5436416071)) (node (lf 135805726941351) (lf 828755800259641370) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 270353) (lf 3391869) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (node (lf 8117504253868195217548) (lf 134702523875376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452495) (lf 891813892295540772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 1144016568389894202) (lf 16711622809) (lf 16711622809)) (node (lf 5839167513) (lf 5903651734897633214476) (lf 5839167513) (lf 5839167513)) (node (lf 1007707) (lf 1071965575314260038) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 774702704563159064) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 112156897624140) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862815) (lf 5903633724897170210836) (lf 140202833862815) (lf 140202833862815)) (lf 3195157))) (node (node (node (lf 80999653353768227677749252) (lf 3227993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 860197) (lf 9150566931048665137180) (lf 860197) (lf 860197)) (node (lf 128106595147973) (lf 1103478675795738646) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 1071957876719599642) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 134705074077790) (lf 14027448523) (lf 14027448523)) (node (lf 958515) (lf 7674638259462424887334) (lf 958515) (lf 958515))) (node (node (lf 120407060603027) (lf 105559827677195) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 1035933474257272896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120770585) (lf 7674566187574735667212) (lf 8120770585) (lf 8120770585)) (node (lf 69826438225983) (lf 8560226107782356140102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53330676293657) (lf 7379535382582227583000) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 139646433263700) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 7305631310497920057364) (lf 123710025212065) (lf 123710025212065)) (lf 3490077))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 8043645190834743672856) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 1117012562409111638) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 8560027921910960783380) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787525) (lf 3473755) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 11543412780) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249747652) (lf 936831193717538838) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 860233) (lf 8191264180520473935898) (lf 860233) (lf 860233))) (node (node (lf 10403111059) (lf 83571944112152) (lf 10403111059) (lf 10403111059)) (node (lf 401455) (lf 123158993305676) (lf 401455) (lf 401455)) (node (lf 14966972619) (lf 1103490773510832196) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 891813892429758502) (lf 1007715) (lf 1007715))) (node (node (lf 6862900449933387776138) (lf 112155958018059) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 105559827857472) (lf 12685107373) (lf 12685107373)) (node (lf 12691900407449651839000) (lf 6272640659568023879692) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 141304358887615))) (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 7084274890716363292816) (lf 1008889885857857560) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 97926681115943860034904068) (lf 9371981937213971415130) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 6125057705276382412822) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (node (lf 59926403915789) (lf 7527172396562072010796) (lf 59926403915789) (lf 59926403915789)) (node (lf 8043708269824413548682) (lf 1103509462792863776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248810) (lf 7674638256163890004000) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 702645114753925252) (lf 11543085067) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1532083) (lf 16643981398) (lf 1532083) (lf 1532083)) (node (lf 114912724066449) (lf 1103512764549021776) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 999900283755282474) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186389) (lf 136348770959444) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405471) (lf 9371864833728054919240) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867162) (lf 828759097855049740) (lf 999920078253867162) (lf 999920078253867162)) (lf 1157564758855778496))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 1103478675124649996) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643239) (lf 6272613645666841002010) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 1144008871808630828) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 101166210834470) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 8560036937906308562980) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143619768341) (lf 1138772) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819161239) (lf 139654620758136) (lf 12819161239) (lf 12819161239)) (node (lf 5704818709) (lf 8191020978444014092300) (lf 5704818709) (lf 5704818709)) (node (lf 2089207) (lf 8560289146082511536176) (lf 2089207) (lf 2089207))) (node (node (lf 2214846491) (lf 1144037459110920203) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150566955237920948296) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 8560181039900245147660) (lf 69825364451407) (lf 69825364451407)) (lf 3195149))) (node (node (node (lf 221195) (lf 3457357) (lf 221195) (lf 221195)) (node (lf 1324114368627269666) (lf 8486403079600620503068) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7047028807) (lf 1103490770289606676) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 8191120065332397817882) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1103492971191943216) (lf 1695823) (lf 1695823)) (node (lf 7449976881) (lf 7674737337554715590692) (lf 7449976881) (lf 7449976881))) (node (node (lf 101165808427158) (lf 900822189384204346) (lf 101165808427158) (lf 101165808427158)) (node (lf 32439015923739) (lf 900825484228100160) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839069209) (lf 7010456379322219577356) (lf 5839069209) (lf 5839069209)) (node (lf 2105581) (lf 1044949475108126800) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 105563317338136) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 9372062994310682837068) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479582) (lf 8559964871516177481748) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227927)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 123705863954585) (lf 8043681219631762702360) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 1144037459110920278) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 8560081965106489327636) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 95118293049477) (lf 3211615) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 11543543852) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 765696606900404250) (lf 1663051) (lf 1663051)) (node (lf 15638249672) (lf 8781650062872800903194) (lf 15638249672) (lf 15638249672))) (node (node (lf 14161240211) (lf 1143997877296545816) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 139651667968076) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 936857581996605510) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 1044936279760633894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 112156897542155) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12684992669) (lf 981890278594658368) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002650) (lf 8191102043237306908684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 140203773386943))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 8265123213309972791320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 918844288368394372) (lf 1144037459110953056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304034852) (lf 6494001593950499291158) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (node (lf 11068532859376786243596) (lf 9150503889449974857772) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535388921869) (lf 134702523777060) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 936849888300892192) (lf 1941613) (lf 1941613))) (node (node (lf 85772108734596) (lf 94563771711499) (lf 85772108734596) (lf 85772108734596)) (node (lf 12550824083) (lf 126458467762266) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 5682263784414951669772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 909828291610361904) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638229) (lf 123154631229526) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114341567) (lf 109957874352200) (lf 17114341567) (lf 17114341567)) (node (lf 14832853197) (lf 891813890684928012) (lf 14832853197) (lf 14832853197)) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 10469687324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 1103509461450686476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805324288199) (lf 7674566195271317061658) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 12482936890) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1103492970520854566) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 7010555471708161441828) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214797335) (lf 14630469643) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270054) (lf 8265042167208377647162) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6376054807) (lf 6272568601973985820684) (lf 6376054807) (lf 6376054807)) (node (lf 141303956185273) (lf 999903583229689918) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595991) (lf 702645110390882328) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 9371954905720602493000) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105784551419033653416149022) (lf 8560199054298754662412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162383))) (node (node (node (lf 1269899) (lf 3244369) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 1008892084881096732) (lf 15503581351) (lf 15503581351)) (node (lf 598085) (lf 1103503964429336596) (lf 598085) (lf 598085)) (node (lf 7047274597) (lf 7674638252865355120666) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1103509463866605616) (lf 7449747535) (lf 7449747535)) (node (lf 7047094321) (lf 8781695104366632828964) (lf 7047094321) (lf 7047094321))) (node (node (lf 85231410240267290920763402) (lf 102261292744715) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 8486403099391829803072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510256153) (lf 8191048000041778364428) (lf 6510256153) (lf 6510256153)) (node (lf 2007261) (lf 8560172060188781084734) (lf 2007261) (lf 2007261))) (node (node (lf 1318945) (lf 10201251864) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 136347495612500) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (lf 3162395)))) (node (node (node (node (lf 9518817198302440800260) (lf 3162411) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 123705863938201) (lf 9150485864056349065240) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 1117019159478976598) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 5903651740395191353366) (lf 6913040483) (lf 6913040483))) (node (node (lf 6346382602072256233604) (lf 3342687) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550791339) (lf 9150422824656682041388) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 1103473178908606496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960203) (lf 8560027928508030550048) (lf 16040960203) (lf 16040960203))) (node (node (lf 46731190542357) (lf 864776894657298443) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 819284) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223437) (lf 1103509465343000646) (lf 6510223437) (lf 6510223437)) (node (lf 2007219) (lf 8560226090190170095654) (lf 2007219) (lf 2007219))) (node (node (lf 15944730714125) (lf 5772050443) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 1035933474257403968) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 828755799320117260) (lf 122610379350171) (lf 122610379350171)) (lf 1153061708313116862))) (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 9371954879332323426328) (lf 2886000675) (lf 2886000675)) (node (lf 112163609419908) (lf 1117019159478976612) (lf 112163609419908) (lf 112163609419908)) (node (lf 57731273252903) (lf 7231916392896497319958) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3309935) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 94564711579692) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386436) (lf 1103496268921569316) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 8781587015776552484896) (lf 7315693645) (lf 7315693645))) (node (node (lf 1252047977019793426) (lf 94564711235595) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819308711) (lf 126458870415456) (lf 12819308711) (lf 12819308711)) (node (lf 1008921229187940496) (lf 6272559594774731063308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 1071957878195994672) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 136348770959446) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 981894675970048072) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1044936278015803404) (lf 14832738461) (lf 14832738461)) (lf 3482023))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 6778298373) (lf 126454307012636) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453701) (lf 1103464382010146836) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 828753601236353050) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 12483067962) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1103478677137915946) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 7674638258362913259556) (lf 16040911023) (lf 16040911023))) (node (node (lf 204821) (lf 1106020) (lf 204821) (lf 204821)) (node (lf 1107989973884518550) (lf 918836585276473402) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510272597) (lf 7453160222693544607756) (lf 6510272597) (lf 6510272597)) (node (lf 1121531563521933496) (lf 936857586492899398) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596055) (lf 7084324427007554584600) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 9372062992111659581512) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 8560289126291302236172) (lf 140202833862875) (lf 140202833862875)) (lf 3293455))) (node (node (node (lf 24740957888517) (lf 3391829) (lf 24740957888517) (lf 24740957888517)) (node (lf 401447) (lf 1116978477548617756) (lf 401447) (lf 401447)) (node (lf 7047094345) (lf 1103469879702585366) (lf 7047094345) (lf 7047094345)) (node (lf 8121032807) (lf 936849887898239002) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 702645113813434392) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 134703463465030) (lf 6375989319) (lf 6375989319)) (node (lf 1657385142991847472) (lf 7231916401692590342182) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 102815008792731) (lf 105558888153099) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 8486421113790339317824) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967241) (lf 828750301761896460) (lf 8120967241) (lf 8120967241)) (node (lf 1810621) (lf 8560226106682844512324) (lf 1810621) (lf 1810621))) (node (node (lf 53328528777241) (lf 126454038577176) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933327044768) (lf 1117015860944044116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510223393) (lf 6272613642368306118676) (lf 6510223393) (lf 6510223393)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 1008889885857841176) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 8486511200076538052698) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 7010483406417541988374) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 3375461) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 864785693166534700) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 101165808181280) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 8560036935707285307424) (lf 16040878251) (lf 16040878251))) (node (node (lf 10182981044251920580612) (lf 85767678558219) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864788446912544912) (lf 14630469718) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 999910175803162698) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 8560081977201117233194) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 123151745449995) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719620923834398) (lf 8043699260418551283784) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610245066907) (lf 7674611223571009454092) (lf 122610245066907) (lf 122610245066907)) (lf 17249067201))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858498) (lf 134705744666728) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108203214782563847118798918) (lf 936849887629803542) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3457393) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 1008900881242652716) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103478676869480486) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941677) (lf 7305658340891777351716) (lf 1941677) (lf 1941677))) (node (node (lf 10671562903) (lf 12885426187) (lf 10671562903) (lf 10671562903)) (node (lf 16577405079) (lf 16643981412) (lf 16577405079) (lf 16577405079)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 7674737344151785357360) (lf 17114800375) (lf 17114800375))) (node (node (lf 8117414157133615939724) (lf 1144034160575987723) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 1144024264971305032) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 7674701295563557027852) (lf 69825498701911) (lf 69825498701911)) (lf 3227913))) (node (node (node (lf 598041) (lf 3244363) (lf 598041) (lf 598041)) (node (lf 94569074278532) (lf 8043645193033766928412) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 1103478675661520916) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143297191) (lf 7010528444612839030810) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (node (lf 8707800064226900869260) (lf 101166881923120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 936849888569327652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349911) (lf 16643981323) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184537) (lf 102261292974138) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510272585) (lf 6125012663782550487052) (lf 6510272585) (lf 6510272585)) (node (lf 1007675) (lf 999910180299456586) (lf 1007675) (lf 1007675))) (node (node (lf 12819112095) (lf 8264916047727113371672) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 1144026463994560588) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699612367) (lf 6051207677487115059220) (lf 140202699612367) (lf 140202699612367)) (lf 3227925))) (node (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 860209) (lf 9150593952646429409308) (lf 860209) (lf 860209)) (node (lf 128107132035271) (lf 134702523662358) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258185) (lf 7674701303260138422298) (lf 7047258185) (lf 7047258185))) (node (node (lf 10134659219) (lf 837753097467133963) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 134705745166440) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 8560081975002093977638) (lf 1007735) (lf 1007735))) (node (node (lf 120409073885339) (lf 1144019866924613643) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 1116998268757901376) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900407449786155080) (lf 6125057699778824273932) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 14093884496544902529118) (lf 8560289158177139441734) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87045020344130017658339344) (lf 7379562404179991855128) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 1117019159478976596) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 7674566191972782178324) (lf 141302345490641) (lf 141302345490641)) (lf 3522845))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 9150449835259330035736) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 123152013983830) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 6494001592850987663380) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 11543429164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127556839325892) (lf 1103496267982045206) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835915977) (lf 8191291202118238208026) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 83572212547608) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 13691027532) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 1103496271069052996) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 112159514869836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 1116998268757917760) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 828753600296828940) (lf 1794139) (lf 1794139)) (lf 141304358756543))) (node (node (node (lf 1204363) (lf 3522861) (lf 1204363) (lf 1204363)) (node (lf 8264866511433774596240) (lf 83569595301912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713432342723) (lf 9372063002007264231514) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280612) (lf 6272631657866327261206) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 253963) (lf 3539301) (lf 253963) (lf 253963)) (node (lf 11068532859376786292772) (lf 8043681230626878980140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (node (lf 130857723052202) (lf 8560081971703559094304) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 85772108734610) (lf 837764092583575563) (lf 85772108734610) (lf 85772108734610)) (node (lf 1466531) (lf 17046683734) (lf 1466531) (lf 1466531)) (node (lf 123709085556881) (lf 1103509466953613406) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 8560172049193664806954) (lf 991349) (lf 991349))) (node (node (lf 103914386186381) (lf 119852807929867) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117051) (lf 109956934828104) (lf 140200686117051) (lf 140200686117051)) (node (lf 999920078253801626) (lf 7453277316283856453644) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 1103489670241091596) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726957799) (lf 7010483408616565243930) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 9372062976718496792620) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1103486373450989606) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 8781397866791225835556) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 1106006) (lf 1677910037) (lf 1677910037)) (node (lf 16577454247) (lf 900822185693216826) (lf 16577454247) (lf 16577454247)) (node (lf 12544308434414017740820) (lf 8559955859918876213260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 891817192172601406) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 136348770959460) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 9371927884122838220872) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418639) (lf 8781541968785162420236) (lf 69825364418639) (lf 69825364418639)) (lf 3244301))) (node (node (node (lf 352267) (lf 3490125) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 8043699236229295472668) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 909808496441638932) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266164902) (lf 8781415875692177211418) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 12885721152) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1103496269726875696) (lf 5436465227) (lf 5436465227)) (node (lf 7449944145) (lf 8560181053094384680996) (lf 7449944145) (lf 7449944145))) (node (node (lf 101165808427156) (lf 918836583665713163) (lf 101165808427156) (lf 101165808427156)) (node (lf 11585104751532957909034) (lf 900825484362317888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120885273) (lf 7305604284502109274124) (lf 8120885273) (lf 8120885273)) (node (lf 2105565) (lf 1071971072872398928) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 119852807929940) (lf 141300197695665) (lf 141300197695665)) (node (lf 9371954918371161129118) (lf 5903651739295679725588) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277079)))) (node (node (node (node (lf 286739) (lf 3260711) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 8265042148516679974936) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 126450683117654) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564843680) (lf 936849887495585812) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 112710479093893) (lf 3244383) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234467) (lf 126455380754476) (lf 11611234467) (lf 11611234467)) (node (lf 50033081294923) (lf 909811794976522266) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 6125057710773940551712) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7748434236364146507923) (lf 10470088732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532529) (lf 704596) (lf 532529) (lf 532529)) (node (lf 8781650092566125297862) (lf 1103496271203270726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 112159514984524) (lf 1286173) (lf 1286173)) (node (lf 864795044787617948) (lf 8486484164185122619456) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696389844702937114) (lf 8560036924712169029644) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1153061708850118878))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 9371927857734559154200) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 918844288368394372) (lf 9150621011627589025888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 828753600967917590) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 981879282807242796) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1103489671851704356) (lf 42336231399437) (lf 42336231399437)) (node (lf 893029) (lf 999900283084193824) (lf 893029) (lf 893029))) (node (node (lf 1237015) (lf 94567328825388) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 136354072559706) (lf 12819308723) (lf 12819308723)) (node (lf 941365585509941392) (lf 5903624713299868942348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638221) (lf 6711590923) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117039) (lf 1035937872303784008) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853149) (lf 909828289194442764) (lf 14832853149) (lf 14832853149)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1071933684980760588) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805324288167) (lf 6493992588950267789338) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 12482953274) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1103496269055787046) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538181550126) (lf 7231916400593078714404) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 204823) (lf 14630871130) (lf 204823) (lf 204823)) (node (lf 1107989974287270038) (lf 8486403096093294919738) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 7986667591) (lf 6493929530858903093260) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315284712) (lf 891820490707484740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 702645110525100056) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 1035937872303915080) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424664121374) (lf 8781559983183671934988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211535))) (node (node (node (lf 1400971) (lf 3260753) (lf 1400971) (lf 1400971)) (node (lf 1035923583015338118) (lf 1116978477548601372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1103509461987557396) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8191147086930162090010) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027071633) (lf 3473791) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 112163608428616) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 1044931878828441648) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260479568) (lf 828755801064947750) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 85232590831888008332066826) (lf 1144016568389681163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 9150485886046581620800) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120868937) (lf 8559982881516640485388) (lf 8120868937) (lf 8120868937)) (node (lf 2007229) (lf 7674737355146901635140) (lf 2007229) (lf 2007229))) (node (node (lf 35736342749213) (lf 119856968712216) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545776) (lf 119853479051348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338129) (lf 7674539170375017906196) (lf 6510338129) (lf 6510338129)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 9371846792941266337816) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1144040757645852758) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 6272586621870053474326) (lf 6778806307) (lf 6778806307))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550758563) (lf 864785692227010604) (lf 12550758563) (lf 12550758563)) (node (lf 120410416455883) (lf 1103478676466827296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960171) (lf 6494001599448057430048) (lf 16040960171) (lf 16040960171))) (node (node (lf 46731190509573) (lf 918820090991050763) (lf 46731190509573) (lf 46731190509573)) (node (lf 864788446912544912) (lf 15435874388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 1103512763877933126) (lf 6510223433) (lf 6510223433)) (node (lf 2023651) (lf 8560289140584953397286) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 9328836692) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 1116998268758032448) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733439131) (lf 7010528436916257636364) (lf 121510733439131) (lf 121510733439131)) (lf 1148553160883421374))) (node (node (node (lf 106501) (lf 3277119) (lf 106501) (lf 106501)) (node (lf 6644097059) (lf 1116976278525476888) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 1144050653250650212) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7305703369191469744150) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 1103503965503078436) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693613) (lf 8560289137286418513952) (lf 7315693613) (lf 7315693613))) (node (node (lf 1252047977422454807) (lf 1144008871808172043) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819308695) (lf 136354475212896) (lf 12819308695) (lf 12819308695)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7305766433879904206896) (lf 8523800679) (lf 8523800679))) (node (node (lf 6936696433977169445004) (lf 139646433148939) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 1008916274136924232) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1071957875780075532) (lf 1826911) (lf 1826911)) (lf 3383707))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 136349911810076) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 1103469879568367636) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 1103509463463952426) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 8191147092427720228900) (lf 17114718415) (lf 17114718415))) (node (node (lf 270361) (lf 819211) (lf 270361) (lf 270361)) (node (lf 12953526425) (lf 9371864826031473524794) (lf 12953526425) (lf 12953526425)) (node (lf 5839167561) (lf 8191029985643268849676) (lf 5839167561) (lf 5839167561)) (node (lf 1153058410180968632) (lf 999907981276201030) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6375858207) (lf 7379472332187444281368) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 112156897607756) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 8781650055176219508748) (lf 123710025195679) (lf 123710025195679)) (lf 3326223))) (node (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 860199) (lf 981870487385358364) (lf 860199) (lf 860199)) (node (lf 860233) (lf 1103472078725873686) (lf 860233) (lf 860233)) (node (lf 7047274569) (lf 999900282681540634) (lf 7047274569) (lf 7047274569))) (node (node (lf 1543675923) (lf 702645106632753163) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 134704134553680) (lf 7449731143) (lf 7449731143)) (node (lf 1657384043480219696) (lf 7305703377987562766374) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 120407194837147) (lf 981890277923356683) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 105558888316992) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510157849) (lf 7305631306099873546252) (lf 6510157849) (lf 6510157849)) (node (lf 1153055660864929980) (lf 8560289157077627813956) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 53328528777233) (lf 136349643374616) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602263833815416992) (lf 126450683117652) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457250336) (lf 6493974571253223391252) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 83569595285528) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926090784102505085681668) (lf 9150593986731289870426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 7674566193072293806102) (lf 1859779) (lf 1859779))) (node (node (lf 139275) (lf 3391845) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 8486367059599694495788) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 909815093511405600) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 828755800662294560) (lf 16040681643) (lf 16040681643))) (node (node (lf 86321931657363) (lf 85768618082315) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995960976) (lf 15033172054) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 1103509465611436106) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 891813892698193962) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 123154631229524) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732696719070832476190) (lf 918844281857867848) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245001371) (lf 8191120057635816423436) (lf 122610245001371) (lf 122610245001371)) (lf 17249018081))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 7084324429206577840156) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504854519879) (lf 1103463281961631756) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118798886) (lf 999900282413105174) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433739) (lf 3482023) (lf 1433739) (lf 1433739)) (node (lf 130304007577765) (lf 9150593961442522431532) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 792724802137096230) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 7453232293481722200100) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671546515) (lf 13690830859) (lf 10671546515) (lf 10671546515)) (node (lf 12819259559) (lf 17046683748) (lf 12819259559) (lf 12819259559)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8560181059691454447664) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117414155484147122316) (lf 123152013983755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 8265123239698251857992) (lf 17114325151) (lf 17114325151)) (node (lf 53332690001951) (lf 8191210129628363997196) (lf 53332690001951) (lf 53332690001951)) (lf 3260681))) (node (node (node (lf 1188989885655154692) (lf 3342667) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11544076420) (lf 900805693018800156) (lf 11544076420) (lf 11544076420)) (node (lf 5436416071) (lf 792714906532446228) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 7305676349792728727578) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 663569) (lf 3441021) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 12885590080) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 1103486374122078256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 1044936279626416164) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101715631349909) (lf 16644137080) (lf 101715631349909) (lf 101715631349909)) (node (lf 136352328261784) (lf 981886980059775034) (lf 136352328261784) (lf 136352328261784)) (node (lf 8120967255) (lf 6272586616372495335436) (lf 8120967255) (lf 8120967255)) (node (lf 1007725) (lf 1044946176573243466) (lf 1007725) (lf 1007725))) (node (node (lf 14966595743) (lf 774702705502683160) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 1008918473428697164) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 6124994653782087483412) (lf 140202699612319) (lf 140202699612319)) (lf 3326229))) (node (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1333122667527847972) (lf 102266124582956) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128107132035269) (lf 1103489670912180246) (lf 128107132035269) (lf 128107132035269)) (node (lf 860261) (lf 7674728324857902694426) (lf 860261) (lf 860261))) (node (node (lf 10403094675) (lf 864774695634010123) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 13690896460) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 134706147819630) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 8781442903887011250214) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 981894675969933323) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 1144019866924777536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691792315561036808216) (lf 6272631652368769122316) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 14093884496544902529086) (lf 8781650087062056714310) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87046200935750735069642768) (lf 7527136356769936703512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 1144050653250650196) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8560009907512451268628) (lf 123710025113761) (lf 123710025113761)) (lf 3178785))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 900803493995544600) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 1035951066443415638) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 828753600833699860) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112710479126669) (lf 3539291) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 119858310889516) (lf 102816082665643) (lf 102816082665643)) (node (lf 127557309112518) (lf 1103503964563554326) (lf 127557309112518) (lf 127557309112518)) (node (lf 136355080093896) (lf 8560226083593100328986) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 1008889885857349643) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 126457528238156) (lf 4362477613) (lf 4362477613)) (node (lf 14966972615) (lf 1103509465208782916) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 936849888703545382) (lf 811059) (lf 811059))) (node (node (lf 8043618172539944263818) (lf 981896874993221643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559213) (lf 1144019866924793920) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 7305658327697637818380) (lf 52232909840411) (lf 52232909840411)) (lf 140204310388959))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773784) (lf 1116976278525362200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713432342661) (lf 1035951066443448416) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678058756990325784612) (lf 6493992586751244533782) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 90673421184014633310388236) (lf 900814490185564204) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 1103478676735262756) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757540335786) (lf 891813892027105312) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 83572884127876) (lf 864785690750451723) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466515) (lf 123159932829786) (lf 1466515) (lf 1466515)) (node (lf 123709085524113) (lf 1103512766159634536) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 855785096081817648) (lf 958565) (lf 958565))) (node (node (lf 121506572230797) (lf 123154362794070) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 981894675970031688) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 7674638245168773726220) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 109961632350236) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 1103496267310956556) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407277777095) (lf 7305631313796454940698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 109963645616186) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1103489671985922086) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 6494019616045590200356) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 704523) (lf 1677910037) (lf 1677910037)) (node (lf 16577454231) (lf 900822185827434554) (lf 16577454231) (lf 16577454231)) (node (lf 5839151175) (lf 8781316788803793485836) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929))) (node (node (lf 4228128799) (lf 139646433263627) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 8486511190180933402696) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364418591) (lf 7674755338759085572108) (lf 69825364418591) (lf 69825364418591)) (lf 3260685))) (node (node (node (lf 614411) (lf 3178833) (lf 614411) (lf 614411)) (node (lf 127005338427555) (lf 85767679016988) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1103492969312894996) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 828759098794573850) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 999895882152001584) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 8560226089090658467876) (lf 7449944113) (lf 7449944113))) (node (node (lf 1269787) (lf 102260353220619) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 8043681241621995257920) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510256201) (lf 7453178237092054122508) (lf 6510256201) (lf 6510256201)) (node (lf 2105533) (lf 1044957171689521246) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 112160387203096) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 123151745466452) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144037465621381278) (lf 6125012668180596998164) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 900803495069286424) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 136347495727190) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214430625952) (lf 1044936278552674324) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112711552835717) (lf 3277151) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 136350985551916) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 936833392740794394) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644907208) (lf 6493992592248802672672) (lf 16644907208) (lf 16644907208))) (node (node (lf 1220629) (lf 10469212171) (lf 1220629) (lf 1220629)) (node (lf 401425) (lf 14630469716) (lf 401425) (lf 401425)) (node (lf 1712209) (lf 999907976779907142) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674737338654227218470) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1144026463994478603) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1008911876358930496) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 8781397853597086302220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1153061708850118846))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1008889886126374936) (lf 1335331) (lf 1335331)) (node (lf 109964384813188) (lf 9371981940512506298464) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029942616135) (lf 6494019608349008805910) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9961593105864873607178) (lf 3162479) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 97318390292621) (lf 1008900880974118956) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1103490771363348516) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 8781505950983259668512) (lf 893005) (lf 893005))) (node (node (lf 1252017190694215698) (lf 981879282806915083) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12416606375) (lf 139652607492186) (lf 12416606375) (lf 12416606375)) (node (lf 1008921229322190992) (lf 6051198665889813790732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 999900284157935664) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506840682637) (lf 9328951382) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117023) (lf 1117002666804412488) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 936849886958714892) (lf 15101305037) (lf 15101305037)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 3020201989) (lf 123155772080156) (lf 3020201989) (lf 3020201989)) (node (lf 1035941177349128326) (lf 1103512759985618956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 7453223280784909303834) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 119859250413626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 1103509463195516966) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 7305703376888051138596) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 15033491552) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 9150485882748046737466) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5839052823) (lf 828744804203675660) (lf 5839052823) (lf 5839052823)) (node (lf 9445854497302812360888) (lf 936856486981271620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596059) (lf 8264843990133075312664) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 1117002666804543560) (lf 106115691421873) (lf 106115691421873)) (node (lf 105785658228184424395685918) (lf 8191291194421656813580) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244303))) (node (node (node (lf 1663115) (lf 3342673) (lf 1663115) (lf 1663115)) (node (lf 3288653861) (lf 1008892084881113116) (lf 3288653861) (lf 3288653861)) (node (lf 7047094345) (lf 1044916485665652756) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 891813891624452122) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14027202705) (lf 3506559) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 13422461000) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1103512762401538096) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260479536) (lf 828759099599880230) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 85232590957989897410068490) (lf 918839882200645643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 8265060184905422045248) (lf 105015911276715) (lf 105015911276715)) (node (lf 5704851481) (lf 8781343810401557757964) (lf 5704851481) (lf 5704851481)) (node (lf 1941725) (lf 8560181070686570725444) (lf 1941725) (lf 1941725))) (node (node (lf 53328528793629) (lf 123155503644696) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595545760) (lf 1035947767908483156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510338081) (lf 6051252713483388846100) (lf 6510338081) (lf 6510338081)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 918817893578801176) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 1144050653250650198) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 7010456384819777716246) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 8043645201829859950636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 792721503602212896) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 828753601639006240) (lf 15906463915) (lf 15906463915))) (node (node (lf 10182728842672787832836) (lf 85770967351324) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105564995961004) (lf 16643981396) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436416017) (lf 936859781019861066) (lf 5436416017) (lf 5436416017)) (node (lf 2023635) (lf 8781650069469870669862) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635340) (lf 119852807913483) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 918844280784126024) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 121510733373595) (lf 7305676342096147333132) (lf 121510733373595) (lf 121510733373595)) (lf 17249067257))) (node (node (node (lf 172037) (lf 3309887) (lf 172037) (lf 172037)) (node (lf 3422904355) (lf 9150620972045170425880) (lf 3422904355) (lf 3422904355)) (node (lf 12027664488512367419458) (lf 134700241739798) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 65428391780423) (lf 8560081966206000955414) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 8265123224305089069100) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124496039062568972) (lf 1103509463061299236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 6494001601647080685604) (lf 7315497005) (lf 7315497005))) (node (node (lf 1252047977422446610) (lf 12482723851) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12416508055) (lf 139653010145376) (lf 12416508055) (lf 12416508055)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 8560145030894435418160) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117288054694580748428) (lf 1008926169741606923) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551866543) (lf 109957874368584) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034775) (lf 7305766414088694906892) (lf 53332690034775) (lf 53332690034775)) (lf 3178761))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 11544076450) (lf 139648446742556) (lf 11544076450) (lf 11544076450)) (node (lf 4899528773) (lf 1103472078591655956) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941383) (lf 6494019610548032061466) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132676) (lf 101166881873968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 8560081973902582349860) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929301) (lf 15435874315) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 102261292957754) (lf 16711688377) (lf 16711688377)) (node (lf 8120885333) (lf 8781325796003048243212) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 1044943977549987910) (lf 1040507) (lf 1040507))) (node (node (lf 10805829787) (lf 774702704428941336) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1117004865827668044) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862863) (lf 8781695091172493295628) (lf 140202833862863) (lf 140202833862863)) (lf 3178773))) (node (node (node (lf 42334217805837) (lf 3178841) (lf 42334217805837) (lf 42334217805837)) (node (lf 401445) (lf 8486484144393913319452) (lf 401445) (lf 401445)) (node (lf 114912455614661) (lf 1103473178237517846) (lf 114912455614661) (lf 114912455614661)) (node (lf 860263) (lf 1044936278955327514) (lf 860263) (lf 860263))) (node (node (lf 1812111379) (lf 774702701744422923) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 13422592072) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 122058139672670) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 7453277330577507614758) (lf 958547) (lf 958547))) (node (node (lf 102814874558611) (lf 1008911876090232843) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 105559827841088) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967193) (lf 7453205258689818394636) (lf 8120967193) (lf 8120967193)) (node (lf 2089087) (lf 8781695121958818873412) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293661) (lf 139648178307096) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 136347495727188) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7010483405318030360596) (lf 123710025212113) (lf 123710025212113)) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1138823) (lf 1138823)) (node (lf 123708011454617) (lf 1116976278525345816) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 1117012562409193562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 8191075027137100775446) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 936836691275677728) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 8191120068630932701216) (lf 15235375275) (lf 15235375275))) (node (node (lf 86321931657349) (lf 1116978478555529244) (lf 86321931657349) (lf 86321931657349)) (node (lf 105564995944592) (lf 819286) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 999913474338046032) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 909828291207708714) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 9328951380) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 8486421118188385828936) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 8560054939110678544396) (lf 120410684874907) (lf 120410684874907)) (lf 17249018049))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 8264916049926136627228) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 666609718919331852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407277777123) (lf 1071957876451164182) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3539313) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 1035922479141126188) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 101166210785318) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 7674593222366639472676) (lf 1957999) (lf 1957999))) (node (node (lf 711652314142883974) (lf 1106004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 8781541988576371720240) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615890572) (lf 1117015861950873696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588751483038) (lf 981894676641169480) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 7453376395475658784780) (lf 69825498701855) (lf 69825498701855)) (lf 3326217))) (node (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 900805693153017884) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 134702523645972) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 7453250302382673575962) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 12885606464) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 1103489672657010736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976937) (lf 1071957877390688292) (lf 7449976937) (lf 7449976937))) (node (node (lf 87971199107220) (lf 17046683659) (lf 87971199107220) (lf 87971199107220)) (node (lf 1531963) (lf 1008908577824047162) (lf 1531963) (lf 1531963)) (node (lf 6510272537) (lf 6493947545257412608012) (lf 6510272537) (lf 6510272537)) (node (lf 208915397509228) (lf 1071967774337515594) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10671579287) (lf 9150359763266782461976) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 1117004865827799116) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144037465621479630) (lf 6493929535256949604372) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162391))) (node (node (node (lf 86321394720901) (lf 3359067) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1103490770423824406) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032777) (lf 8560172040397571784730) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013707411) (lf 83571944095768) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 13690912844) (lf 3288719405) (lf 3288719405)) (node (lf 16040730831) (lf 1103496270666399806) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 981894679258415176) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 981890277923536960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900401952093700120) (lf 6493992581253686394892) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 14093884496544902398014) (lf 8560289163674697580624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87046201075363972919820304) (lf 864774696976515096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570617411) (lf 119853479051350) (lf 5570617411) (lf 5570617411)) (node (lf 141302345490593) (lf 6125057704176870785044) (lf 141302345490593) (lf 141302345490593)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p34472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x445e0228120a22b06a4022812a889f015c227511383ba17a23f8c16f0fe20a127f2c1dd0bcd20667f285e68fe320643f8511181da14b241bc891106d0fce3b2877307d90fae1f9876707d5217641c885c8fd7234c3f5510f81ea050c097510d859e442e073831ca21300b4218510780d6078c87f510583b20332881c02f0861205605a80b90bd11f4640a8284815f1f44057510181de13ec06650ff81de43f627e80cca1f70334012813ea1f30bbc18e50f7878607ea87ac06520a143ce42587b6a1e3019c3d790caa1df22fc4218841079943b60ad8352a1d7015423d864f089943a6252852ca1cf41dc10050e581de213a871c4a50a5d40de426885991aa2162427c06d05d203323e7c0af206e04c23e5c0af0f961f3c46988c50f6e213c870c05d000a10da86fc0e721bb015417580cca1b7119c28c50d9a0aa080282dc1cd00c6416a86bc0b921ab032c18c50d38a1617a2868c03500f9433e05c831ca19b1eec40b50cb89ca0ff4864c45d08711f563ea80aea18f052409850c581f604a2861c0b5018e0c62860c7bb10d520d605787d1116220d41cb50bf815e1f444588835073941e60a49078a17b1f2c05750bb86c20e7285cc5f1135142de01d846d00b942d61e0831ca16722c441a5029815e40a410050b1818e0c72857c7e30fdd42b6176834a9037224440d50ab80a604fc0f2834aa153014c0f3813e908f231442350a784b2429611d82cc90ab20e442a50a3808e428615a909f847609523e6c7cd015d42761f1835ca137039c18a509987a60d4a84bc33307e142560ae835ca127034403c805d21231eec3e2508f81f204ba140c3610501423629d85b70b15422e2db8c2aa1130784843c2ed077d41d60639074a10b019414050638e4a418a841c0fd037d420618383cca0ff03ac1f1906ca0fb0e441e2507b91d220a646d8828a0f303640e281fb025e41de3f18800903322c440c5075816a0c72834c0e720d141ce075831ca0e321bc41c87c8888f015c27d8403088d41be0258126a0db0bac18e504b80d2039c15d904aa0d7087c307506985760c62833c74920cb1d7c46488db11b1204645e8810a0c71cbc3a4506191d2220646d8880a0bf0c341e248cb919a232a3e9c7d3015d21ce46d88728eff1cdc2dd877ea0bb19b47cd47d98fb223543dc505b81f2414282cc4ff0199203628585e48d971f4440680af0d96098a817c283102b02bc81788149027234c4095057846618e4131480b918a202a82ac8010f7723143dd5053829207ea828c0af206e04da413c8e7104d1f0e46a87c2a09f1ed43bf504d9f12226a407c70b101e226a825c0470125412646a88148f5f215405787af0fa9411e3e780aea08b02bc21c87cf20872314427504187fa154421f503f81f21f7a81ec06f207713e40665039a06e02ba3efc7df015d1f8e46287e2a06f1f8c46287ce8fbf1f447ee812e84a7234c3ef424f849e094c5455021815e40843db503591621fc2819c84b0ff940c60e5812e900f234c40347ed91aa1fb2425c8d3109540be46a87cca05b0f5c1df502b8ffa07f2814d0210ff9061e03581868fcb1f94458880ca04f1f7c46987b6a04b1ffc811c8d50fb1203e47388c08f5b1eb4407425d901e02bc3d687d284af095c00d825c831701ac081818aa043234c3e548bb8dde1ece3d988baa03f015c201844aa03b0074017825491cb1df43dac8e50f6a235e46b875ea03701ac0c54f8d8e5e3e3280cc5070c09405e06483be8487090c12287209ffb0e242d98ffc8f63232c3d8883d0789405617e83c4a02707a41df90118196179a804c75f0bea402446c500f8e7e1cac3cf83570ea1403611f8030a0170c347d2500991b62252803c7570efd230e461870a90eb233443a487f90fe239c3fa50058e761e3a801c885112e20b2800c8e710fd3ffe43f88e7118d3ff610a808703753fee1c487749ff30bcc14b4ff78d723fd62d5849d09ad14ce3ab877b0dda239447388b48a5314a405c853288570064016842a9f4f102c7d34ff38cd619e45f047558f3a1d527f8c38306f93fbe05a80b90bc13fb67e687529fd7141c0f385e09063234c4184fe98f363f9e1c387749fcb02e406482249fc7015c2234fe1800a000c27384590a9e10dc0988fdf90a23f7645887e49fb711247ecc6410c961c827ebc7430bbd3f5605f80c500613f4e393862b1fa31d7c44f88cd11b908fe11e823f0e413f3e02b8501088d3f3639d85de9f97015c3a6873d089d3f2628580cc9f8f04042a04fc58b5e13727e1c4fd1f8307742f04fbf8e7a1d4a7dec02d0251222646988889f77055c07d8122845b16bc2704227845a02d41134fb98e561cec3a84fb78bfa3ed627e85309f670c7406382289f6303ac18d4faf81d63eb61f1831c9f57146442588d310cd3ea617786dc9f4f01bc28084a28c07180c30087748bf717ec2fb87748bc701bc2028fa68bbf178c06485de9f4f12ec27c84a29f4b1d7c1e288d911b620ea7d1c5b307161dd27d0c5b30ee93e7e2c4875f10fe239c46b4f9d84820a5a7cdc7250e9218947ccc8c9113b236c44e4f97854a3e563af8821117a237a7c9c101021606e27c8c51f0a4e03327c7c7250e5e1d5c33186670cd21afc7c6c7490efa3e2e4638f8991ce23927c3c10b03093e16358830b0de93e0e35784b297032e042ae856116d12e065b285731701) (ReplayFast.packedGroup 6 0x1e7c1ad87508867102c224442988520074219520191821ecc37a51ff81d2025a8fec41b096d47ee1c88368a3f31abc3d551e38d5e478a8fbc28f1fe147d610c83eea3d716ac8f5458d8b721632384c70906d547ce17983be896b144c35784b4a3e30e0c3ba4207842e081c06651ef86160aa28f6c50f0c0947ae24e85a0a3d30a3c35151e7910a163a8f2c28f06ed220e4318882a3c7019c030851309694786031806123bf07dc0cb51dd8a72163a8edc06709e2225a8ecc06901ca03328ebc01904a93ff62d98ffd0712033403481baa3ab1dc43b984d6a3a716ac2d351d1809202528e7c04b04b1461e0769186a1fb077407690fca39b15444718fdf026d472e0ca8078872f0b641e18396a393185c350483585b20f0c41a51c781aa12b4020807ca38b16c40df51c38076115c21c91c1a1e601728dfc46108d63ce28decdcd0c7236fa8ddc1df0206060a8dcc6bd09bd18362cd8f868c0f18343b28606a2e701e48b981fca36f074409751b581fa075c0cd8182a367035c02084af00f946c60c18187021616828d7c045024d46b60778318a233187c88c51ab8b0a17828d4c4fd0bcd42c601680ff0202113c328c6510cae1c82207d0b104451036207840d0e411f4603282df06c21f428d3c2ed07a646921f4c1af234e0f861f483e10ee9469e0d68603063a0c7c06580910a5d44c627d844885830b0489851a581de0c728d1c479089146862748896a33f014c0f280cca21f012c88788b2a33b0f743ba519b806a119c257919980ba465e848807aa32b1ae435351938daa1e328c1c3bf070a460a8c8c2ef0629463e1778318a20b014c882518d87ae462e1769072a3130b8482351878bfa08a28c2c4eb112d05ae1b082df0fd6204c0b5800d050905ae1b081cd02d50d4615f8350a3070c8c1be518187a60bb418e43a3874603328bfc2ed03d243fa7e4c1e91f9145f636e917b8c2e1a9a8bcc5f30a3145de1fc8436a2eb1aec16751738f861ffa8b8c409085d458e2859162a2df141c2274fc985f63f228b6c507089945ae0f28feca2d341540fe5167880645962838fe2a2c71e2c8a351618fd605b28afc02b024d43263dd87db0fc6432402e515d895e01ea8adcdbf0c66372a8acc02f04b1455e27d8fe2a2ab17cc0fe515388f23f8a8a8c647089d004e0988fdd0025453e27d852a86a303941a8514d8fc640c2267c0e90366133c04a514b88063f8a83bc5ef0a9607f483b8130a293154409b502b912e40aa8a3c2fb0db945162a18118a287063409450af826242bc0b651418806113a89fc02304a944f6316844ea2770d7c0b55139847e096a89bc5090806112289ac3f9087144ce27d844ea263134404b512f8d760b22165c50901990b1e1658771058d44b635688ac8f070bec3c183bea257100c894c479085d449e4338518a24b06b404951238d721dd2887c02b025144061299030a1e303a42668096a1b7100c21750d18d760b32864c1190aaa04c2863c6ad217b1d7c849c841078d102620484070e41416e02382c509aa025a827c1cf112d3ee63cb8fb88f6b1ed43bd504190ca23727f6c0fb027d3f6e0a4903086a314c40db852c86930d2438c83509f7b00747de4fcb8eae413a365c2e50d953ece02b8fda9f1b13b4878428180ca0a027c1c0dd21b5239e171905a91c713bc82048e180c2424a46fc7571f19236e3958fca91b31cac7f648d581d63eca469c1c5221d233602b9100918b071486348c389ce432245ec06121a122ce02582548b1b1d642c645898eb21622313c7270c4d18a6393862882d7018c0b5407d80c201f2141c065050505b6031816c82df018c0b7407980c201e2248c0670921123e033848e80f7018403d48b18a263e0a2a2c7290a890a1603282848927019c24947498e4a1d223bdc7570ef50d963ad83648b1f1d642c7458b8eb2162a1b5c75b06d50da63ad836886cf1d6c1b3477d8eae1df2315c7270c55188e39386228c4b1c9c31248af919a230a455c8cd1155227e466889e915b236c46c486191b6218240ec8db10391ea646287a890f3231443c47db918a1f6a44bc8d321791e9646987a490af234c457484391a6215a420c843108120be421882e904b210c41247fb90861fea442c8971109219644b88648ff3225c3fc48a7917a22b2431c8bd10c5228645e88a08e17239c385489391ce229a41cc839112521f641c887c90df20e4437484990722122448c8911165223e458888e90f722c443d48039162200a3d3c8d50f4d211646a88448ebf238c3af48dd91c21d7a46cc8d90ebd230646f875e8f5723743af470b91821c2a009c7ab00251ea63d480128f4f1e9c00947a58f4a004a890c361039a0b7c1cb503181f240c288dc1c3223543ae27d90eaa11b1d64846477f8eae1dfa7fcc06d1ff11d5639587549f7f1cac7df4fb781da3eda251c06f0945026e034809a812f01a404b426d80aa09b214bc06d052d3e760368f9c8e9b1cac3a6444980ae112204ac0690129024e0348092813301a404c413f80a604fa3a7c72b0e9d1d4e39587528ea31cac3a84f8780d63e1a0c2c06b0309060e0358182831301ac0c4444b80ae112a226c05708993f3e2058fcea23f1e643ba511d82aa07f288dc06301ee063c0b551198c3a00c2410c8bd104106de2688602836b06dc3b981b4a11f07348474fc38bfa3f0a3f8c0630fe1)) (q (ReplayFast.packedGroup 6 0xd3a9c9c7b700b94e46813805c88770fe421d538f81d2026297ac23325e94e363cc8790a717012c094467f8cf619d433f8c32a6bf11749af534388c24d0a341c6830d022f3a5e8c66b0cf619e45e85389979e19cc5e6538791721bba982c10b26094e16156909ea707186c018538187f6129c247537f8c8e4c4a9aac10b0b3e406a75dcebb04e64d529bec5030b3a17929bdc6b90c3a126c3504a519476094452853798aa615745bd5377851e0b229bac21107121e6c1f753738e2a1c3c38d824326e30bac136536f8092024a971c5590abe15945f949a78d66188a4ccc7310c264b8c3a44991934e26642ae8990934f15a42ab89a6a6db16cc0df536b833a02529b4c59d03094d9e2a08720a6cb1c5c38f8352a6c712ec296536183a61544098535fa6be119c2368f78a6bf3db42398f6ea6bb0ae489f535b835a1dd2681c46d1a054d66356875ea6af16ac26e535584e23b3a89fc015227d4d4e0ca93528f4f019411987a6a6a7034c03d5351854201f29a7d327233b0f948ce463b8d8218ea9a6c3850309173e3f488390b9d4d2e23584751edd3e2e831872f0d8e3e2c3bd53498e761d329a3c17b06460de29a2c2711db53c3e2388f0ea68711c423a8f78a6831eb41314e4790a2410c7ee9047000e04c2332c6130c45198633287150cc135d69a08e47032635d29a0c195031e359299fc72f0ef54cf624e86a0a6771af404884e0a6730ff42475275839649d299bc03b00ba107c42287b88e9f1cfc1ab874ea66b0c341e64e238a9e388a8e1c3f923853aee75d82771de94cce13981531c014cc602a8053029a388a7bec84508393dee13187e5026d3c5e0108015024d3c467bd8f151e2218bc78b4f7ba6623dec3188f7ca66318cc31c8f80a65f3d5431c8f68a65b1b043bd532b878a4ca642088f0a4270e2c9095327818602cc18e53258b5a1dd275fc2751d7d4c8e13982711d914c861398f28a63f00540118258a5531db495450e18f7a214422e90e0872f071c1cb424b8e361c7c125531d87060de298dc5ad037d4c661fc8455086d4c5e27284a7091e1074423885aa62b3f5422453138a121122988c64f25054c3e36886170cb94c36263930b880a128a984c7430f1d4c1e16d80d5208d4c162cd901aa607024c04b8fa1870a3e820b7c58702dd4c060e580f9026d4bfe0e987d2a5fb104c39052fb816602c4202804d00614be60ab813ea5ef16747d352f585ba098a979c04d08614bc60e88136a5df0884292860aa5db0e2c0dd91c525d703f480d521587024852974c9f114a2044c589493f822624fa973c25112a543ee02990faa5cb0154136802701994b8e464889d0c4521fe43f8196a5c30e043ba52df8e821e327f3c7a11fcd44ce242913309114b7639f868b0e994ace3a183ab25654b6e0ed9236a083127426f48a390ca228a458d04111614b661c586bd01220b32884c01922114b5e35a8251060e0aaa04dc049013545ee037806d22f54b5617e86eea5a73c0422b8f029173227c45c52d18e7a1d3e3cf874ea59f0e3c3c752cd8a221bb2965c5210c1d4b0603780690052005c35c92c0a593043c2a252c780d2009400b806b024e06f2962c5b309b94b0e35f877ca57b16a495e52c189be1374290842ea57f01a403692a3058d4ade1c4806900d64ada95dc72525754af6037806b0ba6169295dd06525731a043a452b78b6208640dd52b580d2009400b806b024e06d2959c79b0f214ac631f87209d5f07dc7574e4180d201ac7208de7032a356a957c8c10f661bb2956c387255701a400b806d004e4aa612c82ce917722ec46052a79182228431152a5859a02f4058831ca547005c0138258a54323043d986f0931b1abc356898ca53f1d6c456529d8d5e2372848c03500ba424445e529b84220fba94cc06900d616c410981baa52f06540c78d68a52b02f40588318a5271ecc4605291913a22b43818624a51f0bc4120826ca51b42dc945d027025d4a261759282a50f012404b5285848e09243905283847209b2940d1ff0716025293fc5e724fb02d4297527ba06e124a93cc0ef0a5d468e20191a2a4ef18e421e527581f21f3a939c06709de225a938c27b1e1549be17181d5208d49b606d80dd1da549ae0a68134a4d317b42e7526781ce0abc04b526583c20dcc0c152638e6a1df2930c0eb24bf076c066525d87c60c5a92dc0eb24b3077406652578a12113292ac2e90631494e27d852ca4a30ba4156924f84760a5a926c6ad2419492e29c858aa49312ac2538d3aa48f0c2c7d252458dde490e3d988cea383470421b5241829a34a2830d0610b1548fe07680e51a8148f601a923b895601ea91cc587091d45160219144a46f01b417980cca46b1ae435152338bc634fa918c5430af91f6623585430fb20172917c0f501f234aa3ecc7d9023148b6268852ea45717e40d78228a453042480d52278f4e1ee2912c29d04664212911c04f04b148860278030a43f08c414f9084a43b1e643c6521b8c321d14390521985aa08c414d8282a42f13d43178438886714042195039838a40e409a431f81ce025a18bc31f016e0c5a90ac39f06460dda909c5b3012206fa908c6810cfa2cea907c3f522fe183a906c6130c491c2e309870a82571e7c3ba412582560064092520b8d5a235a904c3910ebe20bc1b45207851e3572902c50b0db9480e074852e86b7) (ReplayFast.packedGroup 6 0x50dc80254d985ea4012a6bc797200a142c9de515f8036457aa6ac5030bc1148e28d85228597015c16554d382f6522aa68c5132401533e206844ea99b0c2437954cb8a2212ca8d7c1b9235e06eaa58d4b1174a157c50353e5a7ca2bd2a59d4b3176a156450654c98f6620faa63c669269153163a0878ea98703b411580c90a5d530635f838f200952fe41d9080a7631ac433986c1276152f60fc942fa85e1d7aa5dc3090ddd52e6811884ca96f0c2c45d52a186164a82a5ad0010b1552ce2aa856f144552c62ad8575143152be2dd932c955b0c2c55654ad86660ddaa4ad4950b4d52ae18586eea95300ac0178540a94f1c5c2d354a58d821bbaa51cb1727662cd2a50c0b90bcd52768ef8b10a7cf07e41e653b1861251a2152c3090549007e035801f29112fce5f993b127ce5272a4fc32906ed50ae5f993b1290a287c9718bea97e72fcca15949e97e72f9c5f985611751527e5e48555181152765f5855b175d526e09f8348a933157458d54978a061414a1254958a06179aa49d493165e16dc59254938b7616e458d5491a91e27bc2b28b1ca91f15dca46c55d13d5522e1c2947b06f2076c0dc548986f20dec0368328a90f01ac036837aa90b15dc2ae85731411520ea4185650af22ed2a41ca0d0ac2288a194c329065600c2a40c06b00d206f2a3fd0d707e151f61d283eea8f706e40de80e5045551e60748530a8ef0c2c1e254758ec61e3aa39c37728e31a6c3904119823240940fe546f8f360e943c8546d842a0fc2a35c6c10a65511e1cf8323288d51a69229062a8cf14247f1540b8a76502aa32c7370ef9518e19183b506f1518619183b506ed517e456945d90760f32a1bc6bf0ddd50963cb94248f270e043c9879b286d516e0228092a8b32214a2bc6b311b92ffe2dc8bfea8ab17042dc8c08a8a709cc783446f88de11a422f8f6ca8a31c741bb544f809a10b2330cfcf0cc1513619183b106ed512e395832328931cfc3905447903e0d4c1aa813e8f631ec43a4544586460dfaa21c6b51159510639488ac91232244429543f8b823012a1ec0e5012550ee08989f6a87334f42a88d42a86f0e949d054358b761dea449c893118d4176309873120b940561c79014a7fb4ff45f85433864650c63a2834ea85f2104840542d8aa62eeaa15c5570ada2ed2a14c59f0e41509e0638222a84b1cec3c64629896e228c314466d8e6219b297ec41125f9508e2ab8569180950860778314a83f0e04191839f06f15076023809494cf1574533541b89f218128efc55716390f263fd884103ee0e0c7f8837702ce0e3c8ef83c900e20bf4166466d8cda1d22a0cc6b31331505e1da87430f21424e84988f0a7434e843c84a6f8aae29baa0ac32307660ddaa09c72f0e6a30caa08cfd10c49503e27c8530a81b1cf4333540b8b8216227ffcfff0b1d2ffe2dd8bfe82570e1c09554098f2e4ef2a03c2f3280b07841df5403805a007409354018056406a291c52301994ffe395879d0ee94ff62ae8be88407080c06653fb8f324b7a9fcc7410ccd31c663888eaa7ef0d349fac1df020606129f9c0ed0a611e4e1d28792a7e319e437753cb8eae4f2a9f7c6130cd61ab4953532d8e6a4cb29f6d24d0dde4fae137863ca7d31cf432e53b98ad64ee29f3c55d0ae62e929f2d3c30aaa2c72603c5c1180d4f8e00e8258a7c31c343ba53df83ae0fc23c9c79b0f2504ae395812aa7bb031c1154b6187222d829edc6670cbe1a147f153d98a421812385c7390e154f5e342865ea7ab013c27053d38a464f4621384e098e3232c8314c6198d631843bc8c70a79f1c943948b16a4c71b0493153cd83ae03329e5c8ad1192418a9e4c30d24014f1e174831ca78b154c5b253c38ace4f062a98af08f271a743c953bf88f6199c34453bd8e761e429ddc0fd02514ee62b3855314114ede0eb8228a76b41ec3be53b38ad2154c59153b18ace15a457d52ed8b624bb29bbc04f086145ce0699172a0ef072483b47d1839a1f4208dc043023526663368998a5531da4954463b8e6a18ea870c0dd21c14c5e1fd9316a60f0184983511d81b2447293fc4fd24fd49a62749268a39b074c8e650bb85be42ea858c50921613e3606e8f8ca6bf143c9af53518d764dda01fc03f26a14d2e230934a82df073c0b750418b564102916c0e9245949de27a9276a2bb035c8ae525381de494a915c1dd245549861769260a39700f48e5519b81ae466a140c2df05014ebe2788492a0af0b8482b48e1806a238246fc72511bd23663aa88d8a75716b49d55385809e4e129c0c4e527014df60f1937ca75b078c9b45353807a4d4a99dc5b326754e6e1778faea58316bc96052f983b24be2926c66b24994a060749280a30f07748c342c181d20b0245ec0d111794dce3cd939aa60b078c98246438c864dca9a4c797269118360f1860c899f011426750058f2e40127cec2f11f391c16382858ea75705ec2d253a98a164e9e17a80cca74b09c41398ed0a7471d5c3ac89baa7431c641bb539f85fa0fc29cec8cb0e91207e191834a854f0a9c35d830912450a9e35586bb0d720a9c4918955127a207c128867d113e4e7431542a78d56018403282a6a73b106c4a042a78d76248c4aa8251054d4e6e1d593088ce319c412886b52419046e2a1811aa73300ac00c82588f971f2c000800b238144960729124a72f1ab431153958e3e))) (q (q (ReplayFast.packedGroup 6 0x57b623b8446abd70ff42768438abd300d402e4aa78d621ab455355e783c6060aaf2c06500c63572873c1c521cd578e0e295e321cf439c09755e3828634da3e4c8490f9157861c586bb2a55577e3ce860ea2ab03848aa55dda8f607640dc555182065542aedc5010816113a995d263061a4caaaecc2ef219e3ea28bcc45922f1575e27b86ccabab12748e9541b8ba2506c2d055d3809e440c12d55d1888a1972557c5030945275e55789db0ad2275a558cab1157a15ac4ef4aaf8aee15c4557488b8b9605b43f6888aab9f08241d483ea914f229c47655cd89421682826d263209a4932ae5c35504220faa9e5c72527955726027954ca407130490155c78f3a1d32ae2c5871ca53e8635c8fa0a077075c03580ed2075570e11282230b5e0f829adc1af26b540b60ed902cab8306840c255bf8c9e468aab9c03701ee063c06c816d2ae60172adec32f0672533aaddc1d30a9642aa98cc4f3263156e6273854f263156de03682f1019956d627683fd086d56ce23b9166ab6303dc0e1816ca33311ac2569198ab5f0a5c12486a0ab5b17bc0e4911c8fb3040c9d643db806e1f621e8c3db07a21dd28a4c1d3229156ae1fc84552b53150c20e55a781d213e42608095003a128a6efc14f0292377aad2c5132011234e06c88d3006e4e42ad1c617137d568627387de91631abc458559f932226844d8559da652550aa69c5ad29a5566e0bd9599870a0de2acbc48b0d4156560b4908c8f271e4c2d0559381b207ec82a805cab23115c7b94fd19fa2269a921d2430e91563e02a80530e3a1c541a7558d8aa223129f6c05700aa014c3a2956b0e3a0d4a8f2c38323c922ae30986ad11d223ac476889d11561ecc9f65589937e0a3ca2851e98d020c243589468937f1aec8f449a1932226842a989beaa33196c9da53d98b5e4f62870c4e721c142ee0e690baaa13050cac4547d8f3651f28dcc09123714d462d7950881ab0e0c9a8403f81aa00fa820c6b92081494e23d9252a457039491551cb81a6472a9dec7972779538e2d69518a5f303ec97c53338e7e1e74a7150c9828e432241ac1c710690fa607483e889b709c499944d989b61dbc26c558b8a861082ac4c1c521554706233803b00b923160a490e108ba3f74462800f0006470293ac06324e9510e3939442a5231c9c948558786260c440665585871e417a9dec73b0f1a0bec9de55838e821b6c3c755818bb2182aabfc0ed20b155f61f6957b85de496a1d7c3af075a0332a3ec38128f955e6aaa8318aaef01a403784deaaeb01ac03785a6a3071c5c38c810c803f0e14035806d017602f48c1801eaae71fb43dc55718cb21c82ab7c38904324712ab6c1e9077d55ae3a28662aad347cc0ed81e103754f7605b93dcaacf06fc0dd80fd20dd559601881772911558e3ad8ad8aac301ac036837caabf1d9c0df555d872251daaadc11f00a15006a008296aa9b01bcaa655598bca4df40f4837886cf0e441b35557a3521692a8cc1792a31555617482ef0d45554e1748296aaa3077c09f515d80824572aa7c1e12035475e01591d6aa9b10140184eb38bda3acaaa5c007112d42ae07a8130882310442514c1da1560d3a601d455180616ec60e554985ee09b2aa3c19d03420592aa2c5070891550e1c883c6aa8305d42d1553f8e8a54d43905533806e0172a42c6b705554c8ea9993231d71520ea429482aa7b0d3ca9dc1070e4154e605b80b5077d28065008f60aa6b0c94a9a551b80aa030ca8d50f1809243c2a9bc1e702c554ce13b9532aa6b0c9c01853b585f209b283dc391200e41ec1b44b9183ca0efa500cf650ef23d224ffc9ff14012e0679882731e152dee04892c496db1c7c1a54a2b87224ed41b44a2397022db45bd856717210d961c883649443288451585c1144552c69dc94b0945b28b42db8a28aa674c8c7775531809a049aa97c1e7069154b639f820eaa5716c49ff552981fe0404390552781720324115420f864e0d2a101c20f0405549613d82751ddd548e1868aeaa37316cc8dc55218b5a1682a8fc359069554761c89262a7cb4f94588551b80a603041df8348a5db02140dd4207840e033404292ec8de7532437955198a7e168a638cc71267d0e8e147921487430e841d14b658d7616c47f34a058716021418982cc940328145bd49ff93fe155c4ff8571140127ee4fd855916c9545e2ac8a14970b0bbc3c74b758a0e121a4ffcb750aca27fa50cd5192a2e15bc2ac8bb8940b2e142ac8a048af315b42bc8a1897cb2f942b6855717652f965f28561174d54665f58a1f0ac62ebaa8bca130aaa289aa8ac6050c1e175c103551384a22aaa3d8c7330f6152d6a5a88d6aa234ca43be550f90b221a2a86c73d0f3a542e342874ca0c31cdc2e0853b20c21deaa84c79d2595541e39b88e4a70723a43be43b9870a0ee40b983789737106c20c8b9a8a3b149428e80cc8c3318649c1550586aa0fbaa81c17b06f154062b28a32a9ff157454254fd8e8a511aa7dc17b283d53e640e883aa9ef41c428c54f58ae2155c51154f3815e223c2e554f1914a227442088b7078a530437754ef8e6e14ec2e09061200d53b63cb93bd29ae1782a75c08d26d953a644f924ca9cf1a149a454e5861a19f43774a218b7216ec51054e386b21d42877d0ef0de953861858f8529920f12a6fc8b90de95376185924729b722b4a1bc38f116e) (ReplayFast.packedGroup 6 0x4a3c69952b1857643c2829c64525613fc623c937e9d3b0e2c04281be97e317c474e4b958ae215dc5f84b6196c22e5270fcb7707222d5a70ece1d0bda387a70cc14d1c3135360a6815302aa37626a4c0d920a52ac61c18ff085372ac414f829b1a992ac66a4829d1c4d275e4eb8ab0ad4b138402885b3024928ee4e88a3b02262a0aaa0c5ad2a813846b528e11095a3502b52c4af094e34fab51c1490269546628495190cb600bc22756a1838a153c09a494380ca250ab4fc1a92d315a766938d130c72333ab4dc54f022142460689090ad330114094566180925982b4bc8692d2b2164248568d809a04a2b30c4052cc12e8e3bc8ba2a207006c8814c8782221cac64385530aba2c5a643c72b2d1a2c42631c54f0a92321a516cc7f18c628b408856938a12113ab48d6910c6218cc68a569199a218bc664568f8aae2edab46c55716695a2e9479289059d5a2602490daad0f1f3c7239685801e10dab41d6811dba09c4785568184ea09e475c4ff19fe207841bb420b841618225c0d525170150eea1d8a56acfb09d47465629acfa58a24e6c9cb0aaa27325a8c7570eb62d42b3fc6b3115945361ac8348935745343e2499d8722590a4cac9950aae15a44d54995932a15744ce43158d020c52ab0c72f11c93e8e2da92b292870b7c3ef4315862a250a4a8c6ab22f5250e4a489510aa6250a4e2c54128950c5618a80bf005227147f1950d089d3b461c095609d8f1af47d14e4d8052113a6bfc7190e3a19723a7c6b1248d0c5605e80b1138a1d3c18a87af863a4afa18ac74f016202f418a827904f601bc034805f002e01b4013806b04aa59fc7648ed11c9a3b3c6bf8ec704da0cdc19984ed07fa118c068862d1c4e3b2c21c81cb05be1ebab3fc0bd0162005c013831504aa59f28bed17d0d491d3e334874eacfb09d413d82791d6d59ee29d858aacf31d6c0fb945e9bd30c8cab04d7580da01ac1918ff0938335d46f449b38bce16a42d349a3936627042a989a2acef06440fe567580da01acb33567380da01ac1c1837aaccf0e041bd49c58cfa2712b1ac7410c2e58d2b2cc31d058d579e016853d23a6579c2d0565387060abc176837d03c20332a44c38329120a2ca4f548980620604a444495892a17442d0551187225444aa156178e4a19cc45d556ba51e190c35153f199be44ac67053918d5a4fc2623cc471a413e662829146988b311458b4d199f324932623c45d1a25311620d8b0882230444b394c3b8c5a1a2261cc59d1f8130de06e80db19c91c8e86e865e822b03d40994111987255acb338213043a082c10f81eb0282594c087872b161a2c7c591894915be292c2a1856d022a044457881610e4630ec356830d28825172391c70f0e1a1cac3918c7d02663f743de805d01ba034406d8d05188a337c28f961721be4efa391c47908fa1c8c63f8d0d026603749c847238e46321409987e91fba21543de95b500ba34640688c47098e4742391c72301ba139c870805d1fba1edc099884b186e59d261cd56b2cce084c0a096530e561c8c0ad8b0d163e2c8c52585430ada04546788af119f630e4b2c847d19e633d427380dd00ba1edc4259675acb610f2ab5d6672ca6043c0b2815f161a150cb3987610ed618240f3860f00a61c3c386872b06aa0cdc58f8b2312922b7c2b68af1259659747c88aff061a5064590956b0cce11f41778cdeace72c34b398569163959ce3958b22ace32cc41288a88a2b3013c8ac842eacdf0aec12b566d8e561a3ab35c84b10ed59a61288a82accf054c4f550f3a1e656d2336d0650cd9599610c8608901f203c31156638bd614bab30c4c70861597e26691d0acbb11dc23d8d06988b312c23e8c44acb71ab430992a6acb333ec23c8cf0acaf03ac168565581ba4702b29c72b0d0219f46074a258ae22892b28c0e7037d593e3b587610a4e56ae10e860e9a23010cad54a338ed61c4405f95750bc128b62a7854b1a2128865108a2d146559363a28352ac971aec30b86a2ac934accabd9372aafb0e94a6b9409200a0e043cd957ca8e70dd43069472aafb55f4a3e56478c2e1b3c351564581fa4eb2b21c75b1f4959061a5834f03ca54f409f563f874a0fb2967c3c50d7e4b3ab1dd63b143558f6390833d0ccd58eea5994f529ce28c2b1cc28b1fe158de35f86ecac6b1b3c32e4ee388c23b8ab19c6cf26e558c63ac87aaaaf7142cabd562f8d9e5092a6fd4df0c554eae24e93aaac5b142c28191c8ac571d04367865eac5358a413982711dad58a676182771df507fe2f881feac4f036c16a80aeac4b00bc013802300360e14a4f56238472473a08cc0f5038a0462b10c5a90b620612b0fc04723fd50a6a14837cac3b1aec147837b06ee1c7408493ad0d4d586e39489e8ac3319ac36087350a6555fe03682f52afd2db638b8b6cac2f0f8c87c5615838e03843ea561389f611326fcc79b075e1e424d3c417134d37c630280ed0c1137a66f48d3c9bcf379c6984de99bf206446f44de79bce06446f8560f8d02583ab08c2511675490e92186f4ac1f19f433b8c32ac1b00e402e560b84da0ce4121560980560482b03c03500f1581607c8130ac0754a4090560181f205b2affc141027d57f61c481baabf74a1414b55f98a06167498555f783c20dcc8d855f58a064c2aaf9c585030957c69428ff8abdf1d1c347502985b240a270bc1c71c2d)) (q (ReplayFast.packedGroup 6 0x16602c86cb08e235020e0d1c11a7501663658d4100b213a46a181e91a72079c69481dd1a5a078c91780dd0be6052cb8790e680b31b2c6a080dd00b234c40e08c3f04c249dc69696e72de234e40f281e103d234a49178d430be2052c2a587cf02620b943f4886f10fa20e428c85810afa49a435794410e5e4e0ab78c6cb1a82037413096e724ee34b402c8d3103820b8c05788032e1a34a40f38d430be25c3cb788200ae1f02d406383c107860c7469a570d80b234c43658d4101ba5b9c0e082e3208e202c131800d02961f7ab73c6cb1a82037402c8d3100c6029c69581df03c2078c6948d391a86152c7bd561790de146293bc6cb1a82037402c8d31038207640eb81db1a5234ac9178d3900c60b8cb7887de91cf5a5c28c426191ce01641308d3091cf18b44738d3d00b234c406492771a76468cb675277ade21b2c6a081c123821edc129889700c6001c695812f03be34a2473d2770d9635044738d2903b234b40f38d430be2181c22c8549176949de3658d4109ce239c69481df1a56018c0e080591a62076469680e103ca34e417180af111e411c82181e71a86032406384510a9249a421e92770eee18b436e8d4691cf1b2c6a084e700b234c42a796171a5a075c0ed8d2b1a72037447356178a9e1b2c6a0845909ce016469881c1187e03842f9814b2d421fa43f1885510de21f421b843d24ee14642c0800b0d5e411c16b9616ad43052cb50537f8a9e34a2847c4f3211e34f2365c0591a621b2c69c8d37234e5b22847c4f709de351c9bf8d3e8d975b9c6a280591a62070406382e30d9634a40ef81e703b234ac6a18d2d00c60364b78970d1a6a5c3cb8887fd211d5c460e09273112e34fc27b84f31a8e34f423d937f88164dfab87c3c123495c3602c96cca11f17bc10046cbade20704365908f026a34ac0f1854b1a851b2e02c8d3105c6070406480c70fce3f7441b87ad04e209cc6978d351a6e46b48d28faf055a0f046968d3307360364032823325ea1ddc365862d1f52351ab84c2ad23595b9e02c923384ea34c28bac69d1a653eb630b869d0cbd1956327826c80b35bc402c464d8fd2215421e40598382031c02c9283251e34bc8ba8d3304ee5b1c6a3806505c234d46948d372e120ccc8d292331a8234b4b7380dd03ae48bc3ef40598caa351431686490c9e19346a38d3d09ea016469481d91a5a03648e18d3b018202ec61e82692d8e0d0409e92211a5d016632a8d450c92351c3278d3d09ea01646a181e903ba3eb2b84cd3704ee34d41f183d31f5b48cc69640599a7a15446a3862d038204d43f488552b7a10fc02c800b001e1f7c17397028cab02d4063827b1a6e34d419b83331a5219547d68d2ca2eb34bc13c82771a8a45d469a56f1a48205540ec8d2cab7b154421e52338caa351406c8d39019230f49198d2f04ee34d469b91751a8e5bc469e864f2b7945d605a80c70c92463c18e928f070e45d2b78c1c105ce13d4b7885511a86078c695922f00c61f7ab78ce4720720194946c00b1a6610fc316928ea46719546a280d9018e08e498892831a7a18b43248d4709ea470c9118d3a8cab036469c81c1018202ec61e86551a8e552c13c8d2f1a6e08e4944970f06720cbc31686531a7a1c84231970d1a86078c695922f1fb64a343f48fdd1a7621543de922100ba14fc00288c3087235042769232aa9709ec69a46558caa5bc2928c2771a5d195606c97091a56078c6a184f724a234e40e080c1017630f413c8d2f1a6e08e4b86928906720cbc69e86550e42042c9108d3b216e4a34aa587b6ae1f031c32d9282ae1b03640e080b5018e118c2a884f30f960b6416f8d351a665c2e1568318ae134944b858d3d09ea5c22b85c0f924a25c2427584f11a8234fc20581c101924a3469d84771fc55c2607c806303821f7a928c2e105ce0b6c6998d391a6a494413c8d2ea4a30ecc928570780ae0c5406682ed2de15c1632d9692ae075ab469c56ff85b20b9cb7f570185aa0b84b7fcd351a8e03bc27f90dcadfb140c6a156fba5125b1c69756f981d64412b7bc4e52deb0fec24856f3800e04bab78c6e71a693dee0e88009208e4144405800d04c5002600380091ef54c0616982eb1a6208cc13187e526015bbe1e188970ffa1f4c41b8337072e4484694835f1a5605243ef8d4901e65b62b76c1c52dd95baeb758d28aa770414a9d56ed9a52071cb75c3431a715ba63728d44adcf13942738d3f2bb634f2b72c3351a6d26ce0f4878b0d3a26cc2f456e390a23f7409a56e18c5a1b72b6fcd2d0276033c0b2833706aa0cd46988d3905c6071c44b827100ca34bc69996dd855a0c5ab6dc35f2db306340c156d7838e0b6444b56d580ca0b7c823413b82765b4e0ad8d36a1cb0b5c16e8d3521ca34ca09dc4e3187a059419b833b066234c409d82751a82351427384eb1a7a351c32394ce827704ecb68c0ef1a6a059419b96cd84e634c209dc13b00a630f40b2833706760cc469896cd1a7a10348ab847b2d9f09d46a256cd89c613b427a8d3f1a8e01bc06696cb85de5b261398d34ad8f09c4b62cd37066e34c2910c40924415ac6b588d36ad87040c09f50b5a16a0802b60d1ab27015afe3748d34ad7b0f4c69b56bba0e65ae61f18d36ad6f1ba46a356b58dd23502b59c6eb1a695ac619b8d28ad5f0cdc69b56ad866634dab55c6e71a895aa61c2936cad4f) (q (ReplayFast.packedGroup 6 0x194c0e08d3d0042009402c84f509e6139c6a38d431a820be487f96c682df5ab40b74d7f8f1620520b7c83302ce460c0b780dd01b6350469a82eb234a0c9c1a683e301b234b20b7c16f1a8a19240e08d3d1a8e116e27a845a8ca7070469e845b906634a403181cb01e602b42a7905082df34e40b381c11a7a20cc010802500b219a46bf82f908b6138c273816f0199116e41981c102ce19a46bf82f91366194c3168d290396018c69e80ad01e600b400c8021004a016461e87d30faa02bc41b88551fba45246a1850b019a05bc22d843907fa34fc85d87772bfe17a285dd0bb22e935fe8c18d7f0cba1c6c086513d89f6350243ec65b10f942de0a48d2c838320cc69480ad01e6070427185070a0213ec6a18d3f1a82074c03380dd0a9641420e0c02d1fc620cc8db8fdd0f7a0704698913d1a6a036c85b8d412482036c8e0827b1a7656fc6a250b788f611dc9208d45216e34ea89ec02b00b244f4175954a838346dc7ee87bd04e6070469a80a32279070641982751a8a11ec23c9241038235028dbc8331a5200b402c8c3d236e34e4ab880ab038a072c6968d2b0212042c227958d0ca2350491f8d4708f65c1c6a2558da27a34d40168c3d089e1944b5b5571906634a40799570a36f20cc69480f3236d55c6920812ea27b20cc69480ad01e600b4ab882ef05d60bb41748d471a6234e469981d100ca44f482380dd1a823f8c23d8d450c624bd43d687e7236f49048db47e58fca4bd2ab8c8331a5202b4079802d0042009402c8c3d019a233406780eb1a8234b40a481c5025e1f7c7ee806300021ef4695805d0212042c22884731f663512aa5d6e71a8e196c136513d901644f497a547185f25b2c69851a7a34e34da816d6e51a7126ce010802500b2033c06e80cd09fe35020b7cd4101de552a056c9b31a8e40b469e816f015a03cc0128059187a0c9cab8862d0c921b3c36887f31a8a041c29f8d290bd2350c8a491cd0fd234fc42a869d2b7a34cc22d94711a8155c60b782d32a7b00ac13649b385ce26cc69c502d82de5c0c0b7802d05ce5c146a349b3ad5a05ba42ed1cd1a511fce329957082df34c416e8d3305c634e4a9e8373205a0b946a3805902de350c3c589b30a7e17a20b7cd3105ba34cc1728d470d3a34fc1718d392a7a0dcc695835f05ae34d4012902d0042498469680ad01e600b42c3816f0fde1fcc3dd885d092600141fe8d3d28ce1144873553d9a620b5c69a8059004a0b4c81682e31a7200849308d2d019a43946a082dd1a660b946a380ad014200b40158c3d1ff20c4c8f983270f161e243678d43020e5a4c694958d1a7940b60108d3121ca350416e8d3305ae34d41718d3905ca351c05082d301e6016461e850b1a865bacb80902d077e0c9c69683c107a61a6c2f8953d068e578c694570185ca351c2828d3f0a1234f41fe850b1a860b7469982e31a7202b4079835f06e634ac2c3816f0fe65bee42e8492add70b9436a8d46a1cb0b946a3805909fe4392a38d70105ba34c23c4c78928e15a5e0ea83351a7149260e981cf039234a46958d2d02060164b69813ea317015c2f684e901ba30f444b88671f06462c252806f081614047d38585089e492432080192bff14fca9f52498bda037402c904729e61eec2a591c12bfe34a230dc4eb0a1e34fc708918b07f65a5a225c02f089e576cb49844b1a7e186c6a3512983a60754b75461b8a0e350c27196e908f234ec92485ed07f65a5c7c142698d7e08bc017802b00360164316861b0e8a09a432f8d31027e0b941318141100e1edcb798d4101ba47048948d3aade711ec8ab56f18d12583c6a256e789d613d42788d411a7a34fc03788ccad8f34d417c827b1a8a19249419250ad4f074406e81492d8e5b9c3db87bb1096094c0978007001e4e0c6a395191a7a139c46196d50c5a5a9ab73c0dd187a470469d840900ba114422e84731a7a3514327844aad8f074406e8001000a000c01c812f1a5e1fa43f1928910aa18b44618d3d0cb6351c9c1c4eb05ce411a93bcd3300ca1edc44b8d3724d334e40e88d29039a34ac08181c71a5a01640ad813e8f4f1edc42587b908a2469c23d847d1a7234f469d82e307f249a469982330f4e03cc93b82ef1a8e13d431c8438a4ef49a469991a71a721ef440187b7102601648d291ad1f5e0f0414c8d2d210a0a040aa81c706be34acb6c81faa4d30ba4b84525d8c8e576a8c5c0dd0a1e34fc70884e50a3141fe1aa8d36a0b30bbc82c4e4787f213d422a862d087221543df803b21ce34b483f8d311c8e5b2283fc03b07f213d422a862d087221543df907f1a6a036c02e8337248141fe22a803b21ce41fc69650e781b242ce0aa805c9c8f1afc69b8faf24ba0ba4b254c3f987e07540e48d391a5a5af48c54c3f88ba037427a82e100ca02bc3ea8fdd10aa30fc72386391a625bec69485512d0a4522723c06505c213d461f80dd0fa61eb43ea885508ba56f469496fb20ae34c261fc0dd0faa215444b87b708ba016431688c32b7a0014694805d028204fc419d6c7273234ba3e8c2e105050e6e316839b1a620bac18e868906ae34da1cdc62d09ce037402c86391a8e142c1778fa922c61ddc69c839b109e0334699806b04661f44695439b85c6014c69481d11a6e4e6c9938d2d078205241cd883321661f8cb7980ae90fb1b9c6a346cb9c8e10da130c7ad25e9) (ReplayFast.packedGroup 6 0x13647088ba290bb090c1364341862a016417780cd0682196613a82791a624a24697434180b20c541308d410a0a34fc2848d3d219621543df850b1a8611cc06e82ef04ea34c432c83412d5e01746948d371f5e42da1a0c0ad187a000c01d80391a7634bc11c922106822172917c3d71a59485e69a8d2f236f0ba4b85513586320a643e85129adfa34fa1cbc3970305448627381c5029611642a7912100165a1a890c14b08b207142a786ca88a7139c2299134a11f410c2a48436a073351c2828d3f0a16350c03380dd09c608e41208d2f1a660b5489487d31036486232ad0390a12351cb74844b0ca940e68db805925c9250e02c850712860bac8db92e49287141c69a844f005e4ed4b5b41c19a6e423c69a82eb05be01948e696ed01b2015402c8337217634a46a081c12072250c917806b220e2334a1c41c181de0bac02c84e32dce43740e08d46a11f0b7c03291cd2dda036402a80ad00b209ec13b8d371a8a34bc19b96ef047234a42719121246601748478d3b009e485a919c4e300aa02b4019803b1a76485eaa695bf1a7e13b469e512187861edc8908831072f0d7c1cb508f88a2115c8478d3d1a86193c8b65121815a01643db87bd1062200c8908d492db234aa8e6c1492d6146de0758d2d01de45266a090f59a6e42ee19b833306720cbc69496a71a71416627a82db01b6416469980652d9a11841998d39066e34a4920854f03a25a1a82cd28f2d9941460778617019613e418c91c905621aa23d3cd33038e5b5209bc7a7026d0d160e383449fe30be432492e49ef7100c7f847a79a8a13fc61e80ef05de3dec3d3852d0f9634dc07791a5233a1af418c47a78c9234c4228847d1a7600ec69b939b1a5a03643d390e69ef70bbc0778d4509fe016461e8fa925ca34c469b939b234a34b418c86bb1fd21f2c228847d1a7603640aa803b00ba1e9e3d38c3984e234ba3e5c52d0b5e14c2329c31501b634d406e8d4100b21f2c4668d3d1a52153c18a80db1a6a03746a080590f96194c6a190ff136701549194653a48234a418a80db1a6a03746a080590f96233469e84630146027cb7186532b7a01543198d3090675ae469647cb81b634d417592328ca7016406780dd1a820c5406d8d3520b2351c46680cd1a7a13e432983fd1a7d1e1e35d82d08ca7118c90b445b839249ca1a2c3c304010986077905882df09840b78d3500ae34f42768d3f00aa34c469b80c30166138c61e82711a5e0c649ae82bd269e17ec25e852e84c3070402c813705de43fa0e0c0ad004e005c014806f062a34fc6a284ed1a7a191c23d931482df0154b6641379a6a09ccb638d30815b016461e8025004200b40e08d3d02de34ac084810b015a138c27a84f309da139c6a38d431a7e35042ce84a30d321c843c3937d28e21472056c2611a8e116c69883451a86008401280ad1a5a55ecb6440ad826e09846a390bb068a350c32989b3106634a405680f3038a46da130c3451a8604dc32989b302de34ac0e08d3d106634a401082611a6a441c6a087cb118a34b23e5c137068a350c1308d35136620cc694845b1a62194c05681c11a7a18e48e6426188b65b3209bc9b308b634c40e08d3d106634a405681370f96351c31c8f7b1a720bb4b6441379366116c69881c11a7a20cc69480f3013e036c69a82ef05d204dc6a38d330fce18e413047cb936620cc69480ad01e60bec17a8d391a66074487a425d84ba4bd222dc8331a52070469e854f0f960bac69a80db106634a417b8d3903a20bc46998065015a116a3e5c9b30f96070469e88331a5203cc22e953d0c5a10f44288fdd25e25c0a4d9c1c11a7a20cc9bf47e58a0630e23e5c3451a86194c0e08d3d106634a401080251a8243f469681c50292153c1a28d4302de34ac0e08d3d106634a405680f30f9e1f2c03384571a7e34ec2ce85e28ca700840128059019e037406684fd1a810d163f28d3113660bdc4198d2903a6070469e855102de34ac0858109015a03cc61e865320a201940338d331a7e1a7c1a287208ca700ac32949b38fca34c401589b301b634d417586538ca618b413649b39a7226cc0e08d3d01e620cc69481d30aa205bc6958109015a414485d8d47069a1d0c3bc89b49367070469e80f3106634a48a487e910aa1f8c3f28d3103a6154405689b320a25b5494649b382de34ac0858c3d01b634d4175960b0c5a194a3f2c2731a6a070469e89b31a8e18e43f288331a52074c2a880ad01e6194c00490508fcb070469e88331a5203cc1748d330fca45228e6cf7b1a7234dc1e99072936709cc69a88331a52074c0e08d3d0aa202b407982ef136642ec82851b782961f3a85dc06500ce34cc34e8d3e88b703cc828416f82de116c6a388331a52072c03181c11a7a02b40798021004a016417789b32176033407580ef1a5a35040a495a0a177116c6a388331a52072c03181c11a7a02b427185050a1613fc3ea8d3f1a86350442a83fd0aa2116421b416f9a6a05bcb66445ba17634d406d845aa17742ec0e08d3d02de34c431c88331a520ba4699854f2601460e8658d3e88b7070422d8d3ca177070469e84f502de34c431c88331a52072c03180ad01e6194c3e987d50fbe1eb442a82630022016c21c4653838234f44198d2901e600840128059019e03740668d4109fa13e46a191cd1a7d05be015816f0ca6036c9b88d348ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x5b6c6a44339818a02cc05880ad187a0ac469a8d37065e0ce4928823924410ac606280eb056104ee0198d291a72074406280cf017204ec138827504e634bc6a28d3501de35041348897208e1f7c3db880b000600348e0805d04c634ec22e862d234634f2134c0c501de35040198d29019e01940038d33025e4e147ee8d3b0f7a470209dd24100675b14b64902d018a00cc69e80ad00b204fc09d8141017202dcb578d3104d218b431c8d472dc25bc41a0c3591f7109a606280cf04e234bc0758d2d038e470c69d9385106634ca019c0ad00b204fc06280331a8248fcb684033815a016409f80c5017230f40198d47068234d40758d2d02ca42ec19d83311a62533c32396ce806700cc1a08d34806711c40568059027e050406280cf017202cc0588c3d01d6059419d83312dbe533c20687b704d200c4019805c8683143c0568059027e031417e96d301e107062288fce826f13e421f40c5818a5b34062813705f2351c0e096b4857317f43f241c1826e0be46a380c52d5607048758d3c84cf08e491141c1838204dc17c8d47018a416469b41c1826e0be46a380c504ce09dc6978d372446391c69d413780aa031406d80590382350481e8d3f00ce0ae469e84ed07fa09ec13b81371a5e34dc6a3928306660cdc16d862d1a7234a40e890472086118421c42b98382350402a805909f6033401483151a8a193c23d91308383031417e81c12d6635120e0c0c50382097632496b68383031417e80592d7e09b481c92e4818b34d41a08d45018a07046a0825d1a620bac327865484bb07046a08d35018a015c02c844b04ba13ac2728d471a7e0bbc03780cc84bb132c15c8d3305ba01940e08d4101ba34d41cd825c899734dc69a918124d1112e15c8d3304660b7469b81c11a82037469a80c50196138c28385091a86351c225969703a634a2225c0650fa6206c89a42b984e2485a0e0cd3500b20d046a280c509f60ae469881c100ae213c6998233026e351c1cd831705324bd440490490fa10ae6175864f25c907061a08d45018a13ec23d81371a8e016402b884f1a661f2c92984a50736194c25f84cb1a7e34ec27883fb09221e5442d40c587360d046a28d3d018a070409b8d470572112c29687cb0c86129427a8653097e132c69f8d3b08ae124481b84388c870ff41fc8d3f087e34ea225c47d1a760fe423e8d3b0076114427a843910aa1efc225461b8d7a3f9a15cc659068235140e080c51a7a186c69f843f1a76115c69e83411a8a03140e0861b1a7e10fc69d83f9026e351c27a839b0872410c8d382b9063a34e469682e901b21e9a21fc47d26c50ae669e8341038204dc6a384f51a8a03141cd8059187a09c48d383171a5e34dc69c82bd0572180c298822b08fa056c69d8d290a9e0fe40e8843f1fbe49aa30dcd3d0682070409b8d4709ea0e6c1fe846108722134824831d062e0ba414c8d3304661f420e0c0c51a7a0e6c02c8d41038234fc3218d3300da213c86e8d311366014c694861b1f1a0b8c471461b838a074430d46439a7a0e6c6a081c11a7e432c42987ad0c864bd4698464384fe070406283411a8a01643218ff10d5119668368d30838334f46a084e701ba031402c806f21ba34c432c89b31a660c7487c8d3705da351c69c9269038126ce02c9327109d1966062805900de43746988d3d073619646a3917509ce037469b83d31a7249a4419d6d50f2b202c97a465989ce03741388d2f1a6e0f8c1e98d2d1a72071c8db8d3303835b544059056818b34f406581c1063a4354271839b0682196469896b91a5a03640628d411066351c28585050f2a350c69f904300ce49bc471d6bd1a7120ce17282711a5e34dc15683d31a6649a461f8f8d22510316b5c8d2d01b2138c06580c5017e02b402c90ff09f243946a18d3f0392019c823904311c634a483f813e8f2b04dc28291831a81196686a87730ede0d046a2968b0c9219648288d408cb3032cb5d82b1a1ea34b20e0c0cb0632032c32c831d05620af46998d2f04e234c469b8faf07a634b40e08d388cb3032c18e8653987a467469b461ba45e34e21cdc3411a8a0e6c87c8d470ca634c431c8d3d0c5a1a2c22883411a8a0e6c87c8d4708f611e469d862d2bb6350427580dd00b234fc708861b07f617ac2f984911a5a216c11587bb028247021cdc6531a6218b41a08d450736463c18c8d4701960b4c17682e90c7234f48d18d3b00761a2c1a08d4508a211ec6a080dd09d649dc225d0e710650e6e3298d310c5a0d046a28059062219646a08795073634f402b844b1a66019416e89b31a86141c72680cc936711e469d84512492462a225c3411a8a11e402b80ad00b20ab442780510882112c7ea439b8682194c69883110cb2350414c8d4509ce0e6c4d98d33055a30e24d9cd4301ba019416e82332d7a34e40ea902e8f2b0d04316868b1a8919663168d4500b204dc6a386391a7a13ec466847b00521122329c62d05d6194c6a091a5201e5bc2329c62d068235149478d3300b219646a382eb25ca194c69e8c3f0736350a32cc2eb231e0c741c386bb2d150d061a0862d0cb1194e175865522790b2e17782ca868326cc18a80ad00b230f41a0827504f219646988d2f1a6e4374175823906720cdc19984e3065e194c9108d3b08da1e5469e91c3239a3ebc69647959a7634e46a385070a0213ec2228d430f2a) (ReplayFast.packedGroup 6 0x3a4b2f534da77e1a3a864c0f521914cf62819558a6530e14ab252a18d624a82314c6b30c51286639e93da803f005c00f45798af22862965c5af25954c569dc94b2a5df1e84977408381064f4a5e2cbb3178a16ec5de44479f9e111c26e53118d421a9c28493a6a60303948e852f18e4a2cb2971c0e526d52e8e2ce8ba2a01b012c80652e181a659da96ac1cb2c094b4610483eaa58713bc25385f12702543c7c1529b853a581a946c4f926c54a2e029806b03be3e421ecc1e1246d0f3e1e783d90ee941de0a59076a4fb1c5c9ca4f6d88c211ac2388f6ca4ef0c34a2f52738d824aba83cc79b20f10b961728262a4df12248a08486a4d71a14968481983ba20627efc3891fbd34fe3578d3ea4d30d5cabe525f8d8222ac99652598e6e0e4483e9329200d494e999813ea41f1e842d88389241e20ca928c5af223d49260b494b4a48b49143a452418d82237a91fc5b12cc948e637183c4a4671af48f8522f8d621eaa90bc4ff087d47d61dd9308a39b1a147df51c18ba65092152c6b1054946de6f8852d0c09469e214842f00923f126a1c3091a852f9e36791c90d521aec7ce4ba58e4e1ca45d548a78d6e22b231dc613265a229c31d4a1b8d4e1a84504c2f50db91f9e36087e68af328242b08578941328242b285711749282650385571411158ea5894b31752286c2b18be6a05f01948174e25809a10ba14dce250536352a8d0c0eb045546763609263114e18f28c7c5b10c1d462e74b81491c59460e77683611dfd41e683c8790a3032a0c2a98a84a0cf1c948335175874a41e4a375149a40222b42f9945ca27b095c65451358f360e04b1f47c9808210743e4807aa253184437e92c30d4543d60f385e68eff0e443bf50ebad4a128a462c4e7118943960e281fca1ab05448aa50bb82a2451285bc14f2ae542be07595c2a0ff1d042eb86d90f1941e63cd83ef07da55ec3c7506d830606240f185a0a0b313c4b7a4e2f809a500c2174e2580e20a6c71282a11c5d415e2068fe2a0a3006cb045039816e509a529ca53162a044c4f9502d81ca0262812c04922e13fc63d092e09fbf0d5494d4fdb89e617bc2a484372cd615f27d7c84d0f7210dc051805c9e3313e42514f1388d63b9ead6905521cd3b160a89155204a4512760c0f707b53afe27792389d37032493e4e95837601140dc4e8d8f561c0c3114e4d81fa0612723c0fd03ae061270cc0e51c23011404a467f980630c2134c67f04d1378635c933c8c371c3430d4d498c3e1e526a3cd4704ee09c474a4d479d1e09cc7464d4586e64c126a1c67d0d621b049c386709a831aec1478383059d34fe28986ec9a7b1abc9e54d3b9a763c641388eea9a7709d413c8ec49a7334e413c967d1a7617c475f4d3b84ea3b0269ccd391d263ba42f88ee69a7334e41388e9b0be23c5269cc2711e2534de5948a870ce22caa69ad41f242a0e7c081928f06a534ce39f87529a631c0c7cd4d2f8e662c6a696c38b037134ae02581609a531af416382d10ee61a7426e4c3f8d5e4aba61ed34d06ed30e6016801d02412f469718bd10ae215dc5f34c1b80de140c92c4c018ec61dc41f64bd1a5c62f446044beb8a4208b25e8d2e30ad62faa518cc010b76306a50fc38107dd238e4718a31143e154c5134ba383c653525bdc1e3203526ce1919228928705340a98de091c75234a7a8a1a90fb1c5c38f834c906b4ed435148338f420e248fa480baaa20d32404c6bd0a591f9e356866b0c261bb445c86228fcb055470c47df81f242ba3e5c6bb2c960b2435f92d48f5b07a42f347a78d760a3c3534795893a465232cc7650ec6135c26f865581d2024a329c6bd16f5190e38e87150695132eaa89444889713a40ea8896887f0bec92f439b81fa57021cbc38907e10ce63b2955e856303848d0426997a24e2212ec6dd0a0a1a9a09dc069070a04ea0b7c0e7055e495209dc08d2ac9031624b80ad8d72472202cc4c7250d00ce01980591a620b5c17182dd04e234d469c8d331a5e34dc1e996dc80b302b46968033018a02c402c96ad1a720b64b7f91491a6902b606280eb1a6a00cc16c8d3905ae5ab46984033806604ec69e80c5017202b4698816f09d613946a38d3f081609d48a88d4482df03146a080ef2d9102b606280ad1a5e0e5c09d8d3d09d213ac6a18d470cb6250a056c0c5016e04ec69e93111a8a08e413680ad10fa34d209dc4e709ea13cc6a08d4702de350a056c0c5016e016407796e71a82351c273865b1a7900ce0198d312d5a02b2019c0331a520314067827304e234d469780ef01d635046968149038a097444b87b70276000c3ef425d806634a406280eb1a5a07140a4826882770314067847100b902b669c80c5016602b409d8d31067201940338d331a7e090412e8d3b2b9234bc15883979a8203bc1cb42b1815a0194699824100ce34fc06280b32b9234bc158839784ee34d212ec339000e00040198d2903a20314067825d1a6a03bc0758d411a5a119c0a4928b00b9097619c80631a5601946998007006634a40e880c5015a016412e923f1a5a05241e1812f20f21f9c0c68837072d097613d8d4504ba4a3a19cc0331a52074406280cf016e225c82387fd20861f8c1cd82b1067234d469d827b04ee35146979311250634f43168452873700cc69481d1018a033c05680591a8248fc0778d2d1a6a3f6c1e188351a56)) (q (ReplayFast.packedGroup 6 0x8c060835500aa014c00a87b10042243410c8127268d01562d888f3123e15c448b40538f62008c1aa805700aa014c98f86bb1fce1c4c386870f1e2e0d4c1c783d507a60eac6a396290d1202cc4848f8f121502ce02a80531bbe05241398c7680471ec43d088f900460e1c05980c38d761dd2059c9b1018216c44a188f28047030c0598055002a008c18c8255264523e602a80530e261c341a740c19dee1ec41aa88f912423bdc3d88355263e0054010818d0242014c49f80c1298a376c1f181491bdd030600a87b106aa00840c68121016601540608de7012a1af47f3827118b1379e00a87b106aa00840c6812101821aec3d8838700aa014c7f382d10e261c3484c40c18f620e1c0c680c10166015401080150ede58842d7809505a20f8c1388de69def26c447c89b1031a250e00a8053004204844a14921818602cc02a8319227e4c8c89f818d018602cc18c87b100a624849738ef706aa389c47c81452661531602a8dff04e638029a3c0c301660c6402a8053002a008c47c82551dee377c6a35331818602cc18c80550042005401182551dee0484993ce0504e2380277bc30912413af69d28ebd04ee3bda47fc30d27211ec63d880c311fe4c7c839934704e609dc99848ff8f62008c99391cf11fd4c9e99387b100aa4fb60aa8d46a68f1ec40a6805500a6409e71382711c550a6e0a6829a8f631ec447c4959870a4d1a4a9c4e7086d25162c2816c91ff014c6a647b18046005447f82590f620d6406180b300aa0c7449cc6892c511ec649c830d11fe0d644ac8055018602cc18e8023002a0964b1486691272254c3d8894492a724e418680550e8a015c029838f2c9a1c7433386bf27da19a447f835912b2254c4a286ad0e6649127e8c38b01221af416849a18f3253124c8d02725a9240e35986131fa123feb56890311fe26844d88990929f07240fe4903ad5a26842b4894f1362155c48149b180a6563a4d0d51b2d5a014c4d8890902c654f410989a0ab1f563c0b156ad80a6008400a8141024e250aac7c2132a79546e02a805324fa563ca258fb92a355aae76c86391dbd4fe630b86cf27f15a1e309866b0c454bb610a92ecab231c7cb2d829506f94fbe19191f6a6bf1c9c9f743758e420dd4afd517587020e94a4391749ef34d7cac88f78ac571a8435382f52bf54b3635792cca92712ac45e4d799af2064c0c88dfa9af300cc0c78d78a79b01ac9e6543fa92650fc59346838cfa1a0a75aceb50be63dfa09ac54f2c5604d2365c1d30aa25b8ca13400bad0e002c3654d6780c2019c6b3503f80c640fab53c7212d4b166428184108c9b1934098445b8be2116ab51c4f5087941c627284ab0a3241c403e569780ca01840338d989e6b153c79a567d87f24112471cbd111c5411627a9044ac7f58fc2f056778a86010c210558b80860fe4ac556658f32560ab2fc7212cb714fc29e8030a5771ccc95d4beb8d7a2faa097c1c5029604bab1fc5e90f321e3a91dc03d032648eab15c4f50c99589e0078420ac3b46940658bc8ac331d6ca6d9642ac13183c0ee8604a42f1e649c68609242e1812b03c7592cb5581626991d0abff1e9c28289be9c8b011c12c4e1b843a03c23c0c7810bcd385e35d861f051a1a8a709ce13039607140e88e449c27384c0e181cd1c35384e70b8e12987b0e0c14790d086ff30f41bf53a980da4ea2827c063209d449e2a592d488b71394070845b224d57a605a80c90a6150fe59b85c1163930aea1f8c2aabcf16e42db8bbaabcb0e941c08376abc70d4c1aa90a89d6317bc2f68eb0952309445485483964a155c58c526397fa15ac618509380ca0b548234bc981de14c2509d4831792157c5094d9780ca01846cb5037a67240dcada4bb9a126498a513d483144e2ee42ba8c08a6df1c6438e865e955713749b784d68d6f2aac5ef86b715812aae35a86b31555573e282930aab871abc46b55c18cde184c4d351ed8e86174c9c644b38b6a47b425955bf893a02b2adec6d70d4556ee3ac875b159d56de39386ad253d56c60f18186a007400c2c655a1aaaa4692ac6c5130de955ce36791c8aae31414251556583d642f2135c26b06a5557e03482c6aab30bec1df50198ee61d9c27d9018a87750ec58c553d802a0084a9e554b8da64722a7ad4f5100144ae027912aaa7b04a40b054f58fc64b52a59c42b2d1937c66f882230c1152c60728222a95727d452a8113162d1c061c8875711ae3f2c413870106cd38860fb95429bfb37f40a28e20a91b395c1398e50a8e34ed41a9546d8d3e1c829d3c2e305be3bb28dbd3a7236d51762559090a0db41b42d3544582120622a1ccc0318494b860e192e0a86b1ac4a554be78c2e2f9a90bc0ed242d18ee335863a9a6b0c9c69a522585ae489285bc1c3216d3c4e01d8f12a84f13ccade512181c24482a0dc1c52d454f6e39b943489331264af353d9870658729e9c38928d94efe3569618a7730194b1353a78b52506a938c27324e14ce62769338a72b129cb7b523f8f4248fa30dc5af0c3534ce1ac8d32a32303bc8c844958b52125286fc06921bd4e2630b962aa70f0344af44a33817628ca901c4f924054e160a395baa633152498c537f831e56c29b8c0552b6d4dae1aa95ce803f00a400f52ef8b5e4bba9b1c79d27b141fe3cc907e9c3306a470c4e478336391a9aec0612bc9062e0ef818aa69f) (q (ReplayFast.packedGroup 6 0xcf202bcaef067a531c19e8057174a2b1c1f68adb154e2a041db94dc88271ae4ab943ed95e61e5c57b84a5174a0fb40b486ad0a720edc46088d724921ecc80088270b6a4774a1294090d7e0e3c95786ef06d20b5456d845b21790fb63958ec7148d0cf65778683174a015c19e8bb112422bcc356879b076e14e446087b307564acc9b985b50d7e492448492af0dde122c28782fd082612cc33683ed07d630041f991d509ba0124892466d86aa50aa259c3ab0b5e12cc1f58c011066088455544b386aa15e2209c653148d0cf619e8aee86c71af404882ce867b0cf45f28bc2867b2ec43568683174a015c5d8833d0a722e941b18b6b0d9e104c51143638a722e941b18bf3082700549bd87430d721e642d792c126121e341dd83bd0b6a1474484848b234e135a1b1c3b711821ecc35f830d0ddd0cf657d83b70cd9015e02b841312161cec395962f0c2e4c140f192290e41015e19e87110e2e1c6c38f84130f2e0d8c259962f0d9e55cc5f38057081a141c50c44b39216104e209868f2c6a4e247d38be688270edc1348af916990d8e38b84112d4a464a19ec3630ede104c25986172ae63e9c19e44b39216104e1b1876b0eca1dbc20987410c2e1b3cab9878f1f4e58f2209c3b704d22d3413483630d5e376c343826908520edc5d8841b1cfe12cc20d892102d2297420944b3a6be2f02209ca630b6214a45e385131ee50d8e1b18fa709661e5ca4b84a308264b7419ec72b0e761c84367940d067a4012259cb9706c63e9c259868f2c6912ce1b183b7173609a435783b7175a14e4357848b174a0edc5df841b116229745e3879911ba242443284b286c71c2c366890b06c5203e36a942486c71c2c36683b714be09a41b18ba115462e7c358889086c71b3421483b706c62e6a366c6170d9e1aa21b1c6af174a0edc1348687177e2eb43bb83b70a72106c7928bb31cfe3dc4246892106c20d8c7b5878b0d523ddc308861d05c2203caa28f6f0c6e1b34af5492192422d3a52fc3b70d7655cc352826914be2d365d08b9d173e1cc4356906694bf0edc5cd86af0d0e09a42148ba5076e297c5d6841b1e4a2ecc73f878b1ed60d846ef4a5f84d20edc5e7889117991c2e5e98baf17321cac3cb873b200a502494286d70d2a1a6c2da82970eea1c841c5832115da0edc5cd86af174a2bdc3858aef0a72106c52e83b724922d3252ec3b726bd1c2e1db8a5f14ba298cae185370e152e666f38b9797422e5c2ab8b989bcf2f4c57c8baf8e821b3ca3a957295f31abc1db8269177e2be45d6cbaf175a224639890668d9b22443664ddfac0e2d325dfcbb117552e6e5df8ba717822e6c9af4ddb975e2eb439883b720cd2f4e5a8872b0e7657c435d957315da2bdc5778af988360edc9af8af8977703a42964bb39eea3dc42c38e7e97632edc2ab8bce96a325f457d4aa5851e51443d34a138d3e0df21dbc757076e2a943ab83b717762ec45098bd32666545a509c757076e284a5a5d55521352d265a383732ba92d1e35c849d0f2a1a9430b9162954b2f2ca168bb094c347ac9d5871b1549284e5dd855717610ede1db8a1314c21cec3cb875106b2158a5a2c7970e761d34b17868a954b16ac24e87952bee1692530c3b714262fca513c0152cb657340184a138b521e642e989170e2e47ac8db49f992fe1c824d8c22f244d25fe00a9118922f00542e992bd242e245a4becaf10aae2bba48fc6cf2b45245e2e9921c921b16ac89143b7876e247c48683b5200924363ac8bc3122e1bec3a488d110821d644d88b6712fa1d6c3ae8757061a0f1448683cc922f1d64a638a2717850ede3ac891f122e2f0c1da83b6922f1d643678bc10d7e19cc50943b78eb21b3c5e0867712fe1d6436b86bf076e2ef44d88b67123e2d1405a81dd03c6245c14789f9154a0c6c1dc830b192e07dc53049178eb2247c1bd8385122e29840fb8ab0968b0edca7649f98646247a4bfc7590d9e1afc4fc940914262f0a1dbc7430f32247c1db897f0bae464a1dbc3b70dae1e3a558d081299250d24bfc75912fe2f0c3ac933314172ecc5d38559141525fe3cc875912fe289e33c8bbe92ff00543ac89b116ce25fc48f86fb0e9223444208a130d7e1e343c781e9071e03341e282fd06162a9435d828f187a26fc35280890c3a2aba509c6fb0eb226c45b3875d061a49124d8c015123e1bec3ae87590f360e041d296751362284c2e985d90bae2ac45e187430f1e1afc36786d717820334339924504424e7a509c75914262ac45e18bbd0aba2eca509c9b1123e176c51383571425289e00a83a52cea45d489a947d0e32496c14995e494270d545098a269563005448f83a52cea49a24fcd4090eb22f0c3398bc09363247c3cd94168f2751bc38b85a90f25258e36792de92870eac9ba493f8ba61e64304491f8eb6247c5a28b4b127e15ac4fc493f8eb62d4449f8341169d247e3ad893f123e2d3a49fc75b168a1d6c490c557168d247e00a87590eb62d242d48b510ba6258c39d92172381245e3ad8759154a0e0c5a4490d838e491492182e709d6038485f490b8d164d22484c7591f3d23e61b9818691e7005435d8c3d051e1e9c352871d156209823d8c0eb278d030607790dc816754ec09f40578c2e1aec3548f9d2819005600a900f0f6101563d0821f07dd014e2538588804717c46d840218d761a8a00ad59f0f62) (ReplayFast.packedGroup 6 0x11bc7bc4ee188d611848df82771dc152c627e8608a94345b492b9424a93f03b4297489391261d22a44d60929612e0e5c18b7697b32f642ab8bd49707155c5c15487876a47b2a3ec32309322be230cc619173d51d63a48e8d9192232c44e8e8ca54b01b403492a4927f16a449f497d80da01a4167456d97f2155c608456192fa15b42b08b0ca8e7037402e4be998562c342ae8b1097572fa45d5546fabb61202a28c30d20f950b6025909e953307cc54c4a9586122a52a11cfd10f620d8aa0bd33b15f6194a53fc25114fd2d665ac8b36a7fb038408c519981a24662930c5a924c14bb61c392eca477035c91d53f78e6a34c294dc0d125351d7637d875c8013029c0044ba181c22e820ffc0e103fd231606c88c491f3078447c53cd8d5a5a1a552c3831549497e2038fc6893316ac24c510d8f3244326b3c0631acd49263ad92489d1b1c9c7464ba580d22e92455c67d1155466602091989117073c44550c9806e4322698c67d24bd1d763ae8d309d83054c7604009814a00228bcc0df2dad0ac60e482b09743139c8bc41ff839207fa1edc15307b52daeb398ba094d7521c5b54a6794d615a453352cf91a2210446787b306164b3ca1a53c78c1e238a9e2c2190b6255bc07e95fca7571d8c3b382c8863f0aec18f53a98a761704924506b8f4241aa9cfc7a1043e4b2a8efc21f02c930ae2b491de980f059407d816297ff2ffc6154b95a8464ff2518ca310b72301a517cb95145d49861069260a0f30e0483c523fa47e0b229c4c8150c15474e5e7817d23a52fa62b0856d17d14dd630c865e936755444d98352a6d75a4c8b7878ca5b74a3c96d534781121372998c7430696578c959532996d208841c383f0a63f041c1a6531b8e662c3298ac047009606fa101c203037d082e10585d717994c4694183529ff716c43d08ffaa61f2f3c2d0443f887e0d4a973c1012a614b763b787630c1d4b6e13682eb05914af617591aca50b02dc065852ea4d31d1c5f952618baa182a5accad107222b8a41ad28f106929be3ad8b5894d729bc535525b83c2556291fd41d059944363a183bd0bb21e42512d10d144a2fa291bd20f155528be51785691439489e2d4877490fb21f442e4c2b98563062910d5af0d4948763b9906ca42f0e2498d520f816a52828ecc049037d47562d0876b0e411366213808f09b147061dd80cca3730ec41d980cca36f0d2c1a783b1233d46c62019466a34f179c0f185a6a3270b2472282cca2ff16ec559502589ae409426e4a29a2fe302c2bb8a28a2ff1574a80517589f6415a6edd07f1bb6082a89fd2b30a164dca89ac50b05de0332892c323073e4fdca0f494386aa250a78bc42509ad082e3cc820b0d9a3c5a48bc5a9122d287e1cf8a1ea23316a430786090baa1b32886c5650aae28725e6c7991799441e1aa8bbea1ff176436650fdaaa20d4a36dc6db0db20332792c3ab1e4923963ab88e4a1bb03ec1a750bf8752033285ec3832b11426607e8122a0f30e845b5466d8b6619b208cc14302312eaeb478baaa07b16bc307503b89421a825dacbc50b7217045da500d87163ff604885b303753fa62dc8fca9f931e8410c83969f3f1ab49e54bbf84324adc5df923e8da71b4436980cc9f231b44987850123913e3e166823f1c893dde9fa83529eeb1c9c9534f718d6a52f27b7c3a507021d0c959937328e64852105c5d9041521fe43f858e9ed70eac9b9835504c20faa792c74306aa2eda78bd5ab01993bde0f89276979b2f343c64e7f8a264aba111c0b90192088a5cec6af0d5a2e726fcc17316d137be80d95fc87730e1419183b50772540ca764de78a3a1c2a6efc67d1dad376e1dd966497831cec5e6942488271274209436387160d8a3c9d10d05910cf6aa895dc80af1e4c19e8057074a59d41ab8bc08ba7174c3a1941f256634d42ec81848f272fcc02b833d0af2087c1aa947c8ba7174c3c9470b8b621c2a60dc73320cd005600a959097cf00549d44be5802a4f325e9c0152cbd2f3e00a965a979b005490b4bc7802a40325e1c01526212f0600a957c87b300541ec4bbf802a483a5dbc01520f12ece00a8c1a8c33005430c413b802a04ea5d8c01520792ebe00a9220975b0054ae44261802a098221fc015087d2e9600a965297430054a444b9f802a54fa5cdc0152c912e6600a8df8972f0054abf4b6b802a527a5b4c0152b0d0ebe00a83ae969f0054abd4b4d802a4ca2101c01504052bee00a954c874300541d0451d802a147257cc0152a69081e00a82068a4700542914329802a0ca2563c01525b5213e00a884e954f005492d4aa3802a48da540c01524c1298e00a91d894bf00547fe4a5d802a43f2523c0151f91288e00a917e93f700548834833802a43fa066c01501991b3600a8f9080630054018433d95de0cf4366833d10664ccc4fd433d867a20cc1a089e50ad62bd2490c1f726690cf6419833d0d5a2e949a4868b12420e3c367900492430edc80548918706224219ed3330679242e0f883cc9213559430548b192fe26fa448c28f28c120ce578855715f51c2e00a87992a29015e02b8aee8d9b4f145b444b3a362169202bc4b300ae1b342e9834126291b365a284b28d0f1af47f4466d802a0244909933b237240ec0de44b397e6015c22dc5a90e86245a095c6bd02550fb606380b506324daa19eca0f0ab22eda02bc057201e)))) (q (q (ReplayFast.packedGroup 6 0x419a5dbc1f70a2643ba5d2c6b32796596437e4b9b8d66106c37e4b7584fe0d9237ec72528ea1bf437d92a696bf1d5c3d54b538d5a2d4a5add1d109012d4e3578b0496931e64ac040bb803202ea336c38b0cd92c1e3d0926094e31d64a5a4a6181624ca2101d481040502ee05d91d294970eac9984a2f9ede507a513c75b26bd26ceb1e8a268d1b2d245304577839640fa1d2c0e7174908167cf96331f3e4dcc2bb82ef227e1a041d283890e8e1a3435d89b317360814531806d059d26ce3cd83ab1fbe4ad4af288e28d1b3e7c2bb937305de0eac34083a525661d0c1c48319252a430c0738bb70d1a26cc6f78fee93671e6c1d58fdf0e860e24191941f295a26ca346cf9f07561a041d283890aee4dcc177831901ce03bc10a879b1fbe4acc3a385ad242e06ec0bc8689280654c45ba868c8aef3e7c9b986cf1f3e1a041d283ab0f364f4c9b98397040a1d1c34495ab0da90e967cf93730aee0e9451783a30d5a1afc39286cf1bd21cc45998ad51cfe2c1a517cf9f256616d49b9913f07560e943cd910d23da4aec9d087252b76419c37f87331a5e2b349248a4a8aef3e7c9b986bf074a0e1c53883a30aee2d4c37d8e9305fa4afc5174b538e92419c467875b0f662d7c69f8b528aef2f744c686af1e4a15da538d2b30b6a44fc9b983ab0f3644348f692bb27422d7439290670dfe1ccc6978b5b249229c29d0c98d2bc94aee6ba921526522f9a6f4c6ad0e4a1d2446495cd0ad22c0c20d8e8c8ba70a3c9ec93a0874b174c1d28aa91bd253fa1d2cf9f0ba60eac8f683a5155256ecabd825125762a12a7fd4ff151137a6128957a8ba73e7c2e993731bd2581a73fc75b1cfd581e55486bf15162b4c18496069bd30e046f48a2f9e4a28ba2e9cf9f0ba62aa41d591ed13422d74b1a45d39f3e0e961d285d313431b3c4d04b5796ae155c5ad565b8f4e57fc2514f9f9f3e520ab2cc41b1631287e1aa8a1e9f3f1d1c9088f9f2cb137e61478aa52cce42f42828df8acb31a04b29cd3d160955ee3ae957b20cd510e9748a3b28862322b26ccb704e2333ab24c2fb07e158f6035806f0b4951861c49324a61f0e14a304afb95f64c3aaadc08b2ab543f619190fd06f11e4e3c992daab2f0c8c0bb811d02723e4c086507181ae41c28ecc11f23b152c6a58860ea9974b34a6586bf2b2d54be2f387ad2a5d58d683387330e622c82b04d1632d4a1a82b03c75b1d25405e0659016a78b4854a0f928f2789580e0948164a78b4fd41a4420f841e42a41a44def843216c49e28deeaac31c94ab055fd84ca540aafbc74506460e7ca0f881f0e4219242cf86a0abcb1e841d59373227e443499486d4abc70eac3a18bb687e754041f955dd88fa1812ae6d29f1595572658d8169149512ce24e8de10b561e9c50d850b019212caad7c77305a14e7637d939ca63b12746f08a1b185e13fc5554793a51e09943c94b878da62e1a7bbcf7726390a461489078a95b4a3ca5652278f42489a237c46f0906015aad5c0bb016202f405f92e52c51567e29184e0957f1ab455f47af816202f43d753a5a74a3952ac8c06d00d202c405e9658a69714747e28a63207944c61de91c0978b2f1402b4a17a50a4692346c68d00ae4d2c8988f7300ad15de2bb8a16ab130c34ac4558f892e0332ac1d5db2d261a9236ac6d70daa033218fc047063d2f763578bdc875b1e6c1d69582ab130c2454f4e938e4a22ea714c6cd0c1d240e20d890294f73a4c0a48e2894e729ec536855314e554d62908f1892c71d0435d861712c65a9cab954e9816e14c2a5bc6b1296d3f1628e8fc48cb31d8c32c95772a6930b6a7487aa96eb2dd493745a385f6168a5b0cb6118692fee6098bfb0aa630b2ac3c743069a42a43c8557f83b61e42abec6a30d4a18742515367830e07840f18790a07710249b34a1194220de22d1d4052ada168a5c3d4c900da25fc81d803096fb2e1c2ab8b7c947f07e451f4c0d8e661cc4606557b8dfa422aabcc50b143551bea3784d6aadf1ae49284a3f83e228faab2c6b10d5a2a6a612c7570eb23092aacc617246a3e7432f553b81de54eaaa6c4970a19551635886ad158154fe23e860e8d23187c348553da41e12caa9dd555063554d697e8030a0334064226540f95f63f124eec6b10d5a277291bd1a9246d3f56a0784de8d2325fc348806d299128e65e785a2946f28dc3608a38985f02dc05c86dc8d2325fc34d8691017a3f523dac7570f6928c65188c2ea98b102c2208a1aa92b1ae48ca94ed0d41521629086b9045950e635786ad17bd50463ce8750a1171c9ca084b5d8eb21d6c5ae4c21a11630824d1c99513453f5630e94c91faa1b72931c5030d493e0630e86a8984752542d14c15a4c628e2554c6b10d5e1ab45544a319462308c2db8c14985f28c46174c039f0219fe601867f287216dc60b4dfd9bfa3dca89bd137268537f6a62842e8a5b13f4296407780ee52126f1cdfd029e05246f14f7388ea3dcaa8dd30b14353dce23584711ee52846aa88348941f5bec3ea49d5941e28545088d4313a910b6027842caa2f053471655159e061174783550384ba1a8aa80c0eb2af153b617a8296a9bb53247d4825d0c3a3f52a64c6a30d4a01bc4bf54c7809a580a14fceb91b0a0a7c7764f0f88c23c3aa62c403268546fe05b80c704492f167f18f6c976b2ed45e295e717953de606c820088df) (ReplayFast.packedGroup 6 0x16542cb83f30e8a185c8ea43f38ed60e8c0cf94fb07021d94486839f0ede485414a8323201e44b42618355143e190c1f944c38d12583c12b81250dfa52ac7018c6f113e2b020cfc765073e0e04a0f84c3033e0fc41d1876f0ed63fec86b8fa124f2403c0bb8fdf27be0c8ca158a2f0e8a185c3908411239234d432494469a6b0e7c1c08765283e4f7ca7e8a378cb6121a517d41f0eca0e7c1c0819f07e2435c80789d58d1249ba49cca371a75130e1c0839f283e0e8c3b293df0ed61dbc90a829306463b4451793c527ea06147268f8706aa00640168de91a6a1c5449c83e30632435c0778a1b089e128c2618f6d090235344ea493987020e7ca0f83a30eca4f7c0c2876b06463b447c38019005a37a490a8295225a475c8078938a7bf430c9ef4ac1ac222b02a5dc6b129755676ace877eac170d541c095f5864652b487e5561969a596aa87c30d2a1d3b8e2388ee2aa1f0c2454d525988c23b3a60ad5f50bc61812539c5bb24b1299e5338a72945328a460a4bad8e4208fc0848bac8fe70be4b05832f0fe530ee03384ed208d30863e290431876114a53fca7f15c93046034806f09b92ffe6108bff182144a63ab9560985b1ab461644b38b561ae4259931c96eb47dc38e87a68e0f1c1c5ba9128a59b23c43bf48b98cf6105c96688b90c55229e39388a6a50358d4a879380858b011c940961f058a17ea156c2ad04ad3eae2578fab08a5495e3239256abfb4a3cafe8834ac6b13942538f82ac4b0dc4914560790864e02af1c25310961544279968526c13a6601d805d2caa036474c5027a95208fa610cbff1841388e184830d13a537768138ebb04ee09cc71144db82a6136c0a68ddcab9b10349b550279d76153c81355978902181428394ceab1f502480285d90da9433e14482ce952b0c3454a4c338196433a0dec1bf186606f2ac3d1a1018e41caa52d2fd094535e61769004938335e422e89c0a8231cfca0850dd89ee13d47aa41219872048457c90dca2db45b492b878c8dbb13fc36e420f8e860eac10792b2a8d716b4611536f8e2e4dbaa09cf0309e63c2246fc68111bd4c7ea1d86c114a527e608689f8a52f47cc84382cc986b2efc4714bdf97be30d22f2c5030bc908ce11982dd205d1ec616787b105a135e66bc8e4b1af24a5c6f6519daa924ed4802512da51e55241bb4b5b8a122d6a095c5ab025530ce0eb91a0823b04741144c298e6a46725efcbdf18512fee3958bfa981f4c7c3904bdfa8262f7c60794391866144c2dd946a982744b499d4bfb8f2e3b1a55acfbd22651ce63ab88c10f661ce455a8c130cee529239cc73917f556062cc85e0a0db16ac24e906ca5271ac433b86c1252555e63589293a52652eaabac5011785557e11c883490171ac451d43798646202c1bc54a586125292aa5c26d29522172a7fc72916255376aaa94dca98b1aec2509217136541aeb0786891dad3dae88695e3043e1dcc7b5906a8d070c5c341868f1dad52d6393967ea78b4f143a29124a90f1d5c6188c170aa62ff21b1c3631fa2105417491a5267552061288a869fab3f54294487d8e7e1cac43e8348a8eb09444e84a4180560c94ac3433d9fda0cf244fc7270d5a1eac44f8b3f188a4f324efcabd13be07cc5205433a27e17849595431aaa2308a9b7c71b0e3e59022d1d43328620d2493e85a326dd508e3938902a7c71cdc2e087b4a7b31c9c3568738a07f0e24108903e94df1d5c53753d186464792939c75724e51ce639c86c127a14f567e7844709bd4f462dd87b4a5bf1d0c96f4c038bbe300a9d0d1eb1bc21e54aea920f03c62f9a7fbc6b923d6127490b4655893a3fdc8209495003619529cec49724414d7e35c849d1fee146c50d871b2baa47ac0f191a89f630c6c7d89650857b1af415e86fca68f0a344d9533180da01a4166428b851658925f5c08f084e2faa994c47d09bd4c6eb2586a70da2104224ac5af2aea125406652df876a207a95dc06d2abd419e2d882130c1d38961c285b320cd10be2178e2529d54ad62d9808d27a944b6048838b0b66484c89681baa54f16cc04693d0a4c31b4c0625217aaf21a828f6c49b0061474e048838b0d7216cca1183631fa2484c0dd8289051a469407e831d258a4bec2705067a07e565c83349b38b5a538c4d951c18886531236cc5db0db24b7a896c0fd2a6137e66fc8c3ca0cf4dec91a8295006140563699014a07f047ca7550158d7248d435082932b1d2d3601793e2940b28141d04a6b94d62d327cfc2570409370e6c686391b852e961268ba49edf023c2174a6b852a29aa749c6170d7216ac3468def093a1264aa580ad0f2a0a3401880bb0da6148c9a34e7fab7622b26f7c08f084e4102552c6bf2b451a3624e87a7154a1c6c3464d3f8eae2f66393912c96bb0a3c1e446fd96ae1bf45ec4b578dfa2e5437e8e7f0d021abc57f8b1f0e661d2483387590eb634fc3cc874316ae2d746f792cf15712d5e37e948716ad39fe10286fd170537be1918ba49a7f4f2c59e4bb78f322eda105c7990e86082c05b8bb7a21a1d0c36a878d2612175c8e04aff8e4a20ec41e939d11591bf637e8afd0aae2bfa5d2d1e5202a035237ecd3f174a1acc34082050dfa106c56e8a49076a1a046f78bb71622521c4d08b0f0eb258d26f7c2fd061603545414ba58d022e926f4c617173d34fe34086b30dfa106c565875b2636)) (q (ReplayFast.packedGroup 6 0x188c12683628e7307748d047178d760e2c168912f01164d1a35bcbcf173d088e12b83171dad0436111903917ca4414086467f95462f9cb1f46598b66194c4fd85a08c771d0c39045d1821251222c9c17b27dd148e3b2876307160214b2b8e9c89871af429192a7282d0fb606c902a87cf45ec36943b78f3a18142d7860703d6403c39f874d24ae0cec2148f6d076e2e7493b8ada87cb44dc7b943a38c920be4941439f8a92115498c885110f616021c0c59d155d0de64f8866b13e50d262ac855313dd0cee39394fe854b2b8c1858a88844301948c4421b8ffe1fb407c816d033f16142ef413baa8a1ed203fcbe1265a2f8a02ad2170b41014602a8681070201440cf83a3073e403c3448257040a1ae403f8cb71dba448c7f883550f3657d434087170e2a1cb47fb87490bbe2324774889d146249345ff407f80aa0e8c12b82050d72403c02886890702485414a8323225a067c1cf813b1fe201fc1a48355291e59c203fc381033e01541d18257040a403c02886890276448c3cd86b9242a0a541918ed1283e0e7c081821b0e2e1c5419d8ff72aa24f1403f903f23d9086ea0f81df020601441c09215052a0c8c8969446827701543408381242a0a541918051225a593202ac0510746403c02a960f0d1202b612b83f3196d01560cf900f00aa02b47f888e2815b0e7c0288381242a0a54191912d00aa02b4b0587430e2e507caa8819f05263b441d1900f0ec61a5434b86b927be086c110813b0b422064a3f85e68443095c344960f27be0a942d085d1019a088449c83f314f50a9612b86892c1e39341f98eeb263e380a10dc39f201e53ec40a813b84ae1a24b078bdf0bbe19fc6018f151dd22cfc54886390c7502b61cf83810646284202ad21505260c8c76883a3073e0d541f6813b00fe0154ae583eb278a086c24f80cc80ab0e041918ed11e4a0e7c1aa805507464854149813b00fe0144aed869d052a44b4321900f0632540486b80ef054a53ec712951b01590a9690a829307460c8c768813b073e0e0414a8051225a0d5432182fd1e4a0154807819f04fe4f1498e86b7054a09349e794871f2e2b1439c8abc854b1a24b41413b86aa0e7c419407f873e0e0490a82950646014489683550c862db47688f25033e0e8c90b8a1b0b42435cae593c480a3485414983230746507c1cf8381201e1d1430b805100fe0d5489280551fbe05dcae58761063203bc390854120761034056c48117e501fe0cf921505260c8c76883a3283e0e7c1c0900f027601fc05687690ec247249ef82570da21b4c10282a507e24f4c26142a582de060607784dc815b0e8c3a2861700fe1a0409d80512c66067c90a829506463b44a0f839f07021c840858257040a1ae405691231fe2177c87e955106f219241f283e70302061405a8aab2bd20a9421384df28b6378c5108ee904ee3d0a152c031081219620c0c0ad0d72042c0b981810da600c4043940326d90606a75808d25ce137a03fd00f2c66014409d86170e8a067c90a827f06460e8ca0f81810ec61d843d0872100fe4b9c09281a109be164a03fd41f0646185c3a281810ec21c843d0900f2c660144612921504fe0e8c1cf807f278a18341f38257279e55143af88250cfe0fcc74882a513bd01fea0f83230c2e1d143b08721021604ec3b191c90f42067c90a82951da20e0480781730da608540df807f01d200c42068409090250aa0c0d00f24220e041cf941f07464f7c09d80510c2e1d14191900f03024fd47268f8706a61c843b494ab239219246364181873e0e8c0289633033e48541498181102b3f2410c831901de4e220c0c381073e507c1d193df0276185c1918ed103021ae4056901527a6021c13092c4830358cc8078051242a09fc1d1859282770144b19819f242a0a4c13f83231da20e8ca0f839f0702403c34b869d02760c6440a877527be0fc40668e471766095c930820503023f242c94815a83e0c8c30b87450ec21c8408592fd00a215022c9cc250d6e4f3c4eb83f306123e5a1f9d611151d04ee90a96330d2e014430b8745033e0a5419183a3283e0e7c1c080b501720fcc3b0872125fa10447c3813b042a3f1c9b643f3a42a1a74a0f839f0702403c3ba82570b2620541f9459381720e040bb93d3042a05bc07781bf2806049ca9890ea87e702e405a81851c9a00b425192ef03021a040c08a290eae418ca218c608303095ca55859280a358cc30b8745242a0a4c1918ed10746507c1cf900f29f606040bf8051093a1a749d6849f0b3e033439082570ec21bf41f994ab024a164e62b8c6115222b02028d21505260e8c1cf805106aa164c419c76318020fcc18c4593a01e01441c0839f06aa01543a283230c2e3b442c9941f030205fca238711239257dc369865b04360fac130848717e501463a2941f030205fc2c9944706463b4490a8295179e53ec3068711033e0a4c1d1839f0702403c02887a111c5014630b81250eea448c34a8257106640b444f9371044a014421495dd2ba1227e11088e290670fc418c859581de4f1a2c9d41f02fe1d14191861729f6067c90a82931da20e8c1cf8381201e168439087690ec2095c8e4962d0da60fcc09284c307e205bc41984dd0dfa52ac62b8c6718d200cc56084ab2a25130e092876901d62e5c53184dd0dfa52ac62b827718b50fce10d8a1e833f507c191819f0b26) (q (ReplayFast.packedGroup 6 0x5543dc87bd0f7e1f0c401886f25c2394c53d8f0115561294255865095572ebc50d8f07019e02d49a9807b0a32381c2728aaa94f700d45d790e70f7e21bc3dc87c314363c1c2f980a9016a12bc8ae963526a62af2518cb9d1c0d28460c88585117b3934729481b9ca61946afc8f048c77039474b80e71dde286c7838f0309ce2ebc067803b2386017431687b70f76210c3748f0d22c63bfc0e396d5272a284477644b18dd63bba054ca1b1e0e3c242f680a885ff1bac78540a994363c1c7848baf01523c0c31d8d8509623a5c0758eef006a19447828be105fe41c2328c0eb1dde194450d8f0709d22ebc067881b0a3221a43e18ac51179206e0758eef00c2286c78384e9175e033c05a84a5095e1a747808eed05aa28c440b904910361eec3e692ff270e073c71681412d86394a518c405145348649bb8eb8943f4be471644b180c2286c78384e9019e072425888e7208d284634e8f048963072432886bf14363c1c2748baf019e02e465f8cc311ce21ac4468519094a12ac25884af1e0a3c04985869d0b0a4e9c2e695070b95239e0f58baf016a28a2328ca1b1e0e13a45d780cf0ca23c141fe84ab11cd194678686511dde03ac50f8a1094531eec5184a1f8ca23bbc0758e970392286c78384e9175e033c05c86c50d923eac7808a1f10d6223428c85cd094a16149854a1f975e02d482187bb284e4e1c7168141143d284674b806114363c1c5d780b505621edc53d465194361ba4783463b81523c0c784863b0ca1223e3748f0c8ca33c1450d8f071e12223c3288f00911f58d443488592729194678283fd01ca3a5c0e480e71dde286c78384e9175e033c3288eed211e424a328c04901ce4284991463b81ca3a5c0e480e71dde286c78384e9019e18ec3dd90930dd2194231dc0e51d2e07240738eef14363c1c27480cf14221ba4786869d1dda424c44790430c75223e0728e97175e0014873463b975e286c78380e71dde1ba478684e9019e1464252869901ca3a5c0e480b91982230c316869d185e3bb43bb93b9111e17342c284110c7528460728e9714363c1c2748baf019e219c60180e7158102a67848a2914223c140548d8501ce2f7c77740a99e1202a45144ac19dde0b6c16a865195823c32054ca111e0a02a45d780cf17be3bbc0758e970ca2381c0a7819522d24e1a328ca111e0a02a450d8f0709d22ebc0678cc11d2e30943db87bd0f7e2224401886f0a3212947d385850b9a1b24aed8f0d0ca2167cad68c3f8322394a612cbaf016a30fc9c34a1194363c1c2748baf016a2f8c43588690f7621643e18c251dde039c0758d851d2e12ac9a98a11270d30fe0a08fed2315309616d82fd17023c3450d8f071ef64e547804be3975e286c78380cf0a3212ac2538d851e02039c77782db17c528a650d8f071e1228a46c280e701ca3bbc61286e90dd62f7c7868f0b1e0a3decb1a8f00984b3a5c50d8f0709d22ebc0678867180730048278141231655447294c0190d6219c3dd82b1000201725efca1b1e0e1ba43758f0d24ba3c2a514ca1b1e0e3c242748baf019e01845148e2d03a6225c3ea88671072146425284ab1e0a3e9c2c2854b0b9528a60308a1b1e0e3c2427480cf017202dc0588bdf1d2e5be47778c01209e112c7298a291dfd2f8e3758f0d1ef63c2a514c103006a3bbc5d78a1b1e0e033c9388c03270e1ee43e18a290dd22f8a601c1412aa130065d78a1b1e0e033c43385190dd249c45f1c4af1e1a3dec7804be1806a3bbc0308a1b1e0e13a45d780cf016e12ac838851905320a7443393231dda413c225924f1ca60dcc77f4bdf80c2286c7838f0905622ebc06787b7006a42ca5d7ca1b1e0e02e4228846508b23c048a58f02957b381c555cb9d1e09286e06780e91b0a00d450d8f0d157a2aac5cf805c9557286c7868aab173f11ac23a84611e023c2c7bd8f02973b06340c88e5301fa4da2555c0ef1dde03a46c28a1b1e1a2af45558adb197e330c5c0850f0cd230fa56dd091158b0a74560c69d1dd92aae7828ac115563c0a560c7b71096286c78680e91b0a01840768e9701de3bbc27695b52bd645e42a4862d1dfe458c7844aab9e0a1ee43e18a1b1e1a03a46c280ef1dde49c47bd8aab1e012af60768a2f9d2e02d45174aab8612471a53dce9714634e1c517c1412316287e0a789fa9437286c78080ef1dde0b6c0748d85006a01840768e97019e11ac87387b7143e3c2427b81c9112d287e06780ef01d236140768e9714363c0401a846b21ce4c8c3dc87c31dde287c7298191253601e47608eed053250b47034a1f8f721f0c3db8a1b1e0203bc77782db01d2361401a806101da3a5c0678a1f22f2225c77f81c51c5a040c51484ad1e0a16743ec818b031a4a6c1b98eec945301f403d829d031a49947764a1f816a02dc05884f509e23c0c78292f70b3a14747f74a1b81de3bbc16d80e91b0a00d403080ed1d2e033c66095ed1e0613d423090e70f6e45e444b8eff0392070c0e28f091ca638b4991810301620cfc1a38baf047e166ca544a118282462c4fdcfed1c0d277e393920a93af1ff406d85f312730c34100489f98da1dd2419c72b0f2e3e8240ac83b2ab91e1e3a1940906a6188c85446598122410440a849d0d7a378470b86a50e361c7438787150512575432c8baf0f0d20663878de0902b05e429f95d48c471cfca8f43638c4a) (ReplayFast.packedGroup 6 0x13ac2748f0d169e3c220a5c4af0f9104862558518802b02c400a8719047a3a5c0a58d8503fe063414b8141029e381c0228120852f052c6c280e71dde0a84784823d1d2e286c78380cf05fe3bb414b82b526450bfe0e485f109d24ee44018938852f052c6c280e71dde0a84784823d1d2e072450d8f070be213a400a871d0e321c7c06780b71982091c14b837506de394c77f8063078640a20ffc14b03fe36120a5c2a11e1208f474b8a1b1e0e17c42748baf019e0bfc28c88690f86052c01a807a82970d14703823d1d2e052c05a818d032222f217fca1b1e0e12bc17f8f00868b286c78382a11e1208f474b85f109d22ebc067803d032a112c78082ff29ee01ea17fc14b14363c1c05c84a509564c2c782423d85423c2400a80b9016a02dc53180eb1b0a3bbc11e8e0705fe1fbc1a28299053a2aac7768e53039e091c14b819301ee44ea1a2c2ff0f8a02d405b80b914c6361401a814b14363c1c06791b3292601f47808f05094a4c2a17fc23d1c0e02d405b80b914c636145d787bb02a64e1a11ec01505fe0d1411e8258868b03ac99142ff81d618ea0a5c58502960bfc72983451b0a06440c98e971c0e03ac2e6863b80964c8a2e6c0150b0a052c17f8e53068a36140c98e0701fe450a1a2c0150b0a0bfc729814b031a039474b818f1c0e03fcb4c42ff8296063400a80b502120c8c0c1414b94363c1c1508f090bda033c50d8f07175e0a8478484e903fe36140a58e9701d6112c17f8f008297286c78382a11e1213a400a80cf0be207241a28eff067e38b42e685cb107220140a581fc8b9b0a842a58f08889712bca7b915c868b0a8478481c914363c1c2f881eb03fe361400a80cf016a0d140fe81412316041409f434585423c240e48a1b1e0e17c403084e9175e033c3fe8805111221bc2e685190ef212ac7868f050d3a4e9c44b41ff94363c1c1508f09002a033c07380e51dde3a5c2f88345067e3bfc1f583c305b207fc3fe844b0c0e25da1a2ca1b1e0e0a8478480e51d2e17c40738eef175e033c05c8e2d2316439440087fd0f76578c74c888f1e061ba478091a30c8e3c32150c015175e286c78380cf05423a5c51786511e020d1474c803b0f6e1ee43de87eb0f86200c53d8e530c764574ac981fd1b0a17ac0738fef1dde16141e1816d1dfe03e4473463b946236141508e9714f6394c0c78e07002a03fc31d969894f719447808baf14360a841a28e990f6e210c31d80151e0e02d40848185275a2f7a518c6511e022ebc50d82a1068a3a643db88430c763a5c00a8f07016a06445188e531e0a04240c28585270118ee31d8e53031a1944780801505423a5c5178baf14363c1c06783451d3200ec8cd87b70f7a564c6c287eb1006039c0fe8eef0bd60f0c7f78eff0b0a0cfc0b680f91c5918ee0c686511e0200541508e97145e1c7438c871f175e286c78380cf016e33041a28e9923361eec6c280e70c7602140438eef06ea4bdc7768f0509ca424a517c1c7038a3bfc473c33f1c5919461508e9714363c1c05c80b5068a239c71681c50be6231478184031fc611e444787b70f7a1efc401886f223a28bc7828651146306545184a2f94363c1c067806709ca2f8c44b48c58a9e23124ebd0b71ca5239e1508015020a42a40b28015020a0c9419f8eff068a0a8474b8a1b1e0e4bec782806709ca239c0c6968c91cf071c50d8f0722aa275c4008eef11ce039c6c24345945e0a8600a871d0e3202d46608c03068a3c0405880b9016e2a9c77780b514c6361400a87190e3e2ebc50d8f0719824e1c3db881314f612942558f05080a0e0472982a111c2064c70380ff009a00c45e382471d72486477642a1802a02dc058829905420a7475c8eed047a013c194829694f72ebc5604345816202e405b8aa71dde02d45318d85002a1c6438f8baf14363c1c66084af068a394c53d919b2122064c14c82a11c0e3ae40259138980705040599516868b02d405b80b914c6361450d8f07095e02c45538eef002a2ebc555834521212f7e2c28bde9557005438e87190e3e02dc6608299053a2aaa5f0ce470b0a16745efd3811e092aae1ba8eec911f2ebc9c386519b0a039c5c0434582a6381c19191b485ff0054991823d244502a62f9815521b2439a00ac6511b0a286c78380e71dde223c50d8f0705fe3c0c27386511b0a2aac780804901ca3a5c0738eef01522ebc660834521ce000493889d7002a3bfa4ebc155038e45e44eb434594363c1c3288d8515563c0402480e51d2e05542f980e71dde02a40678cc10f7a200c3758f0b002a0d1477f4015817202d4058878b1afe1eb48a385a90c1e414c3b387a10f06166c00a42ff95563c043288d8514363c1c0738eef0172100c7f1847905fd2aae3288d8501ca3a5c0aa8a1b1e0e17cc0738eef01522ebc20a863b1d321efc43786e92c6a3c34782840b1f9e27ee8b786470911194605a89fb17be3c0455580b1017202a405b86511d2e2a9c7778baf14363c1c9c390910f6e0a744218eed0dd23c3434e93951e092f7e55580b1017202a405b86511d2e2a9c7778baf14f62b06848829905420a7475c8eed009e427a55ec4e51e0927ee0a0951702a627ea53dc1412a2e054c53d8e06955712940548a1b1e0e12ac78284af1e02101405880b9016e194474b8aa726ee4c8a53dc0b51fd9194601a80a9175e286c78385f321ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f941d68ab4896330e44718fbf089d0a4678280a91e02000c11e818d2332361426781a90342058c47188d9294e1d4a0abce2d1e0a0e7c228823d023a048c3db825325aa2f7a091c23d270e2e04b41904b1b0904760548f0100760e7c228823d031a46646c281a903423a5c729899121cd02a6001839f08a208f423b8f03015238b42a7811d1e0a112cada8d8510a24d3c7ee81a10ca104767818e2d0a9e2ebc49c40a98006005405484bb117902a600a839f000621b474b84771e06114411e8f05023a077c091818d034202a46c28f09270e13f43db85e11086161487193388247077c11e934f2376361422585491e124b7c8d4411d873e000c23e886d1d2e03ec0268e53023a4d3c0918d85032234cc533411d802a0e7c001847d1e160c544368e9708ee3c0c7828451031a02a478484fd03ce03342f085e7077616b45b685a6815315245a795ac80073c1c4468f01009a000c2f98e9702ae2234780839f08a208f471680a900d201bc18a8d851e0a3c2c23c85cd1e0502a67168f07000617cc74b80a91e120e7c228823d023a3c0c2a78a3121c216147ee92d51ca61674782903708961294447411d873e3c1c4468f01000617cc74b80a91e120774026801508f2141c0668fe522823ee43a086db075a04744714003911a3c04783839f000621b4716829109ce13947818f0508f201bc78581ff096121b6026815781f6055a148c0a91e12000c0ee888d1e0201341cf823d002a0a442a78f03080611e4283916f1e163f943a083152c76033436d83ad023b04749ba429180062234780804d05223c0c43681cb1ca6066c9dd487189563612148c0a91e1207744468f01009a3c1c1cf823d002a100c23c85071e160c5406e80cd05a649d472980fd033646d49db8291006121b6783839f08a208f47f081210f6e51ca090c84b04a610dc007813080073c1c74b80e101523c244468f01009a0e7c228823d0006086c6c2886d270e206c0b187bf03ce21bc5ce8f0509ca048210dc0e1002a384425284c71e0a139428c886b10d21eec42c90e7000b001424840039e0e3a5c07080a91e122234780839f08a208f40c6881b1b0a068472981c322aa200c3de960d1d72000c7168163118a086c781963b080645ba40dc0e1047a00d49c387b90f7a1f0c401807b247a4b84252881a800706340548f09111a3c04783839f08a208f400a8cc1034206c482d8e530386455440087ff100a1eec3f6886f21ce000c0b685851fae3fac7818ba1094a428c12b9027063e464a054c88d1e023c1c1cf8451047a17b427480a9031a03744388e972b5a21e440088050a921eec4378f03270e583428c84791b0a3ae4252831f170121c64388e2d01f62234780804d02af055c09348798bda114411e95ad1002200c43c90e10b023c0c3408ba890e302a40c68f0709d217b44468f01073e114411e81d30a9621c412989cf02623a5c0018ee681533c1c27485ed111a3c04026839f01523a5c7dd8e2d139e21c62a58451047a26044388f03175311e478549cf8a96074c11e82531112449c2e58e530b0a391a438c5ed10e1260606e81d31fc2578c9c9487190ee1a042c0486d847a426461f89ce8153072478380e109d217b44468f01073e114411e801510da146425291d11b0a018401a938701521edc1e08871056121b60e480e1047a21ac4368c010f76200c9c3960d1ef236141808eb920963bba446cf07047a2ea478485ed09d2223474b96551e261efc0c6886f15823e0a446cf0717523c2427485ed047a2604716854b1796074c7298e470b0a172c44687bb2ca92f2e5d48f091e0e2604716823d224e3f743de9654930300540ab81d9130208925d4cba91d2e4be47168f07047a59543db825310862f846014ba9882a3c1c1cf823d198217cc5e58e2d03ce120424496551fd6141c3db87bd0b0a179c421880325023ee45d48f051346394c20595db0b324b847ec8d85008a2be2601d0311ca52f2e0e28f070be603841cf8451047a005401d965501521ef43df83c1100621bc872818d15823e0c275830d1e1a43e47774ba98a0e2e8c0f196c11e092b0600a84a5095e38446c24aaba0d25a0a4c0c23d031a06a48cd8d8490e30b4c182831d1ddd0e7e5f988711e023ee41cf856317c63c1c2ef8585047a59543db884327023c142818fe52a6e179a1cfcf091f721d1c4388f0113020e7c74b4981a5f238b4235854b15e10e7e4388f01047a00542f7839f1e063f3c78283fb09de00ec23580d900ba2ed43db858510864b0c2478f07094a453a438caab1e0621c47848549158121c65f98fb90ac62aac7818415021e16d45f18f0708b22bc42a7854d0a8e38b406e815703ce3a5c2f385f30a06142c5d4898117963c14786854507fa21c47c486c10d92401c0e3904497c73ee427e91a91fca54da5efd3bb1ca52ebe11e84cd097636143e48f04969f40ccada4ac188c22bc2555c04d21b529ee2a591651e1128be11e96550f7e21bcb1a8a2e946308f487088c51fba3a5c96a8e471ca528be7e78f049437595425383fb1efa1ee249cc0151179239e11e85df14423c2245ec4f90a5d223e70c8d84907359ac2bf47c988c2112a328d2d51ca518ee23085cd8a9e112e879938686df153c578423d82aa08f474b4345abda3c0a17fc2f51dd90a8682196a2852f1b94786423d82a6381c97c951683ff) (ReplayFast.packedGroup 6 0x17ac11e90430f7656d42a78e2d25f24e1c74b821b1b09001600295ed1e0d00160028d85004a100c00180f3094a12ac782806f0a023e9c0988f0d0dca454c78541318a1e00547bd8f0b0dd63bbc17780cd160e41d2079c23d08e24e1c3df886f0f7a200c068803f000617ac28c84e909d613947848f0d1e0a4eb40378adb1ca63bbc97081ff1d2d001601f823d002a38449a784c7094a3c1c78284e501ba11c40c8886b10d21eec42c800500b90096201803f000617ac11e801501e603ec07e8e2d1ca6018c0e580251b0a38449a78f07008229ec09887e910de064601f934f1e0e005470880030bd60374238819a8083131c78284e508a211e478580dd0336219c44b82d315565492012c0fb1c5a03f472981cb00c60094201823d002a330414b845108f211dc7858f0701a24e1c02087b70322094c74b91271e12077428390b1019a3c341699184852f03ec71680fd1ca6072c08080ff01e608f46608a7b02623f743de938708e211d40d5cf071e1613ec7d9407b807e000c2f5823d158259548608f82807f01ec780803f1b0a06a474b81a11ca6070c001818d0bd608f401d80d903fa20043dd846b00b901ee01f8d8503523a5c0d08e5303860634001807b2bda3c0c2f5823d01b207f440088030f7606ac75c84612c1906ae87884cd19824ac415a82c51dde3bb4a0993b880f700fc6c281a91d2e068472981c300c6063400185eb047a3c1c07081fd100220143dd886f00f63c0c273902b2a2a58340cd83031d720c7c777407b807e36140d48e970342394c0e180030bd608f40c68f0701c207f4402886f10021eec0d885b1002a01ecb068eb920b64ffc0cd831f170211e4347419b894a131c55e851880f711c4783403f800616c40c685eb00e200fc780819b1d2e01ec78381ab08a2463ca8a87630806111ca2741ab81a208f49c3881b0f7a3c24401894e80f701ec729819b1d2e00fc780800300d603440c685eb047a0054af68f0308c24e1c3dc87bd0f86200c0fe95ad038e3c2477f84fd07b2288c0d1ceed25363bba03dc19b1d2e00d40688071000616c40c685eb047a00540b392e1037620043ff87670f761f0c9c3807b08a212948c7852d0c11066e01f8f01031a000c0cd8e53143e08f40e581a30bfa3c2489387e10fda58042c285870bc63c120d1c1a31e0e034411e87c10f6e48f49c38f0508a23f3ca8a41a3847a4402020c1cb006a08f423984cf270e129425587b71e0a1facb0085852b9e0a5a01fc0d1007e38b402080a99ca6000c2f5823d08d64e1c3de880325c24be474b4041807e38b407d818d002a077c0cd81a31d2e02a47818455008212bc2568f071e0a2ec47898f090b3a406c08ec29328990106020823d099d02a60cd8e9700d600fc71680fb0082063400185eb047a005466080a9094a01ec3e3880303fa07240e38f091dfe141c8b5833f068e46e408f94cf081a4c1430c40a983363a5c020818d000617ac11e80a900f61f043e38843100607f405581c91e124bdcb7a8f04815312b408e8f04807f01040c680030bd608f401f854f0a963c0c78480a903363a5c87287ff0f8601ec25284ad25ee3c12054c5070082063400185eb047a330472981cb01f202a4252807b0f821f1c3f5880302da43942c28e97222606acab740a99ca6000c020818d047a02a44d5807a815304b45df85b1095e12b47838f050bfa102c7d395db127e5bcc2d1403f80062efc020818d047a02a442887c7007e01ec78184a5095a3c147d38585023a394c0e587de823b063497b819b1e123c4c74b40a9831a000c2f5823d1fba200c96a90e51ca6066c74b403f87f2115402085eb047a56e498c84372b6a3c1c78480ab09ea3c142fe8f0d1d2e45cc14c9191158a3bba001c23d073e114400180a91e02047401f818d096212942608d850082133e9c380d1232d12c600189390239055e5f494a2807f04740018015007e1304708403f873e3614001811d09f200fc1cf8451047a000c08e84f9002a14bc25290910532443a01fc4511b0a08f49c387b90f86005475c852f094a424401f8299053e3bbc861884e823b02a4780803b073e11440ab84b11b0a0474873812303523a5a08ec4b11b0a005408e80a91e023c141fd87b70f7a210c40184cf03ce07640ef8f091d2e394cad68ebf031a129470844cf8f6e12c46c2811d0c42055c7858315002a000c054839f090a13ec06682d30962361491684cf1e0a3c04660818d035206c40d08e970eea394c06c8f130386476c78487811e19188607d96988963055c7858315023a02a41cf84851e023c141fd800308a208f48cc938701a212b40c687b721224cdc42182990c423ae40258fbb213e3a5c7768191053a41647298eef1e1a077c17788cc82af04740548f011e0a0fec001839f08a208f423d8f0309da055c6c29387095a112c3db854910863c2424784fd03ce46aa0abcf05073e000c23d8f0309da02a47808015023a00ec033845100d2055c0c681a903423a5c72980d921ce3c4c0e187b71e12225c27e81e705230b4c0664157808a431408ecf0501523c04001839f08a208f400a8e2d02ae11ec781854f0076047422595b51b0a214442a8e111fba1efc25292d521ce40dc7298e970b0a075c1cd415782ae012cb4141579e160c5471680a900060e7c0ab854b0a9e3c2478184fd052212c40b18a5d230e)) (q (ReplayFast.packedGroup 6 0x2b6c0ea83990ef23c32080c50f0006381c01b823d0bd604042528521098212ec6c28f0108d6150c02e84cf2122281c3dc87bd032a1ac48ef884510f62d8c2118583061619e48774101802a0a7c09b928d17025a0c23b831f1e06361408d81011ca50a7e2f580031c0e00dc11e8f0108d6150c02e87b70f7a212c43d93190b063c0c20596f30d023c2a14ec0031c0e00dc11e84f909f63c1478184610a92052e879805c81af000c703803d047a3c1c06b814b053a238414c84cf094a574c14c8071002a4c8c92a829e853b11640e08f0282973c1c0018e07007a08f478284ab08e2133a06bcf071e0211947838f01047a000c703915d0f8a1f6c06b8543228a003c0a541cd80de000c703803d047a4e1c26784a51f4e0e042c28e530347000c703819301ee1edc3dc87eb0f8605b40018e07032600540e781cd1e123bfc2818ac71502068a14bd3f52d52062a0ffc0031c0e063c0ff40df802a2ec427c80031c0e1fbc88d80df1dde213c176918281bf000c70380f703861fbc0b68585047a037c0fe85eb09f217bc2f08f08843708f417782fb1dde04c477f41ff8006381c0e190d51e0e0364ad68ec11e123c04ad985e31e06161423090b68357070c0018e0701ee38b406c90c91d821fbc780816d032316142f1413181be43da08ec0f50aa2173c9b0411b89f217ac03780031c0e005401e811b1d2e075c5f282d3023a027c0ea81d31dfe38b41798a8102063bb4777829d026201e40c691b9030504c677687c50f82410c40993191e02101425d8a28823b0184068854909e6411ca7990430b0a4c642f18f008237018427980031c0e08f400a81c901a6065481581fd05a620045d887e303be38b42a890aa8203000c70385eb032603fe0018e0701ee13cc11e8549111616142f18f01263252e48a24005800a01ee201807b1fc6141c78494671e1a138c0648fcf1e0a407c78380dd0006381c01b85eb047a0054660860708e2017457886e50f7e152c785886f1c5a192c320851901661294255821323a2361203dcf0701ba000c7038037047a114423c805d1e161edc3de8253100601ec079c315002a1bac3728eef05963c3203dc5eb0006381c0228f090c0e4e140ec8e2c808b000c703823d03ce07740f18e2d1d2e394c0c790e4807f59548609634800b000c70380051c5a03d47808f07004b08f4b2a87b92046046a002c00503b23c0478380030bd608f400a8cc12caa28bc3df848910de58d4782806f0a02576c882864b0c8e190478680b30dd2477c77782e92c960c5a002cf011e0e11940018e070a86010c303850703ce00142d8860f0ece1e640dc85e90b0a167498b8f04800b3a5c78080031c0e150c0b280031c0e08f4aa889cb031e394a001c03f000a3c040228e2d01f6000c7838ac101e604c2001c003008a38b407d80051e0211ac0c84003804a3c0c27d80031fc600fc7de40038f7221140128f03000a3c0401f8003002a1144290847b1c223c2c3aa803b1b0a01ec1fb840b08863c142568ff3083d01ee0128f0308f63c2c18a80451c5a03ec660807b0e3e1c645e3968280f700947818015007e000c2908e111b0a11ec78583150f7a200c27d80451c5a17ac11e92f91d2e4b8472991bb00f645bc3a291b680f701147168003251603ec0ef9621007e46ec97c86090ece0472022c0251e0600fc00185eb047a00546608045005a03fc08080fd1ca606ac03d8f0703fe048c3db87bd04a6200c96a912714f63c2429085fd1c223a5c9708d8483ff13ec23d8fb280f701140128f03000a3c04660807b09d642c478641ab820203fc01680251e0600147808cc108a2119423481aa808b0014780846b025a011472981ff1d2e0014780803f000617ac11e80a902c61ef440192e1222e36120ffc0051e0200fc00181ff1e1217f47838ac101e65a7c6c241ff808a394c11e91271fba1ef40c8c03f047a4e1c098d6991b0901160028f0102623c242a581d30322011478384e900f5011601f91b51c8e0d7c2c280251e06005427d8be502520b4c00185eb047a01140258d851d7201849c380d10f6e53cc40984f7243e0bfc7864191825a00fc0b18124826304b401f81e3275a39347828585024a058c0028f01000617ac2fe92811e0d02a601d90e6804b00fc0128d850152188471640a98322000c0028f0108aa10d42a78af10a421202012c191000a3c0422a800302623c1c29080250322000c00280710b5e02a435c84de832300147808455007e08f400a8e111b0a064478284ad03fe38b48cc93870f921edc2a4884325f23c2499c8e9703ce28420ffc1911e0a005401f8e111b0a00147808455047a17320c8c015007e38446c281311e0e10d400185eb047a02a4716854f0322504c2fe8e9703fe591472941ffa9ea4b82054c0051e02115401f823d270e1edc42593191e121f640544191807e00147808455000617ac11e854f22ee21447ee887b25aa160472986fd01fa4e2a098c0051e02139c03d402586de38b2002c0051e0611840128f07007e4d3c6c280051e06013411e93870f6e094c09480fb01fa38b4729854f25a900960028f03007e08f400a8459026221ac3dd80251e0a06449c38d848323131c7084131800a3c0c098845909ce013400185eb01ba146425284308263116427384051e0a009443580030bd603740c888710a31009622c803f0006) (q (ReplayFast.packedGroup 6 0x37c8e5813103f60a6477783c1232100f60068eff038e001478280670006381c17381011b0a00f4069819102c23c04784845108c203fa080c1611e023c2400a8cc1033611440808f0709fa43c49a784cd030d066e0068eff05ce071c0028f0500ce000c703803701b2064681090e6830f0e2c40485fb0a5505ae0c6819b23a105860068eff05ce071c0028f050213019c04bc46b01b24084054400d9e12001478280031c0e00540f4809709fa2a8c776800d1e02010c2a183fb08d6036405487b70f721eec4218845083a12b46c28069148e3c3411093af038607142c28e531c5a46e40c5407981ee394a006c097001a11841a2400d81b2000c70380371e1207a400a809709fa2a8c77690e70f721f0c0068d85032a01e494d82991dde0bb48d6400d8f72408c3db88130006381c01b81e9002a13f45518eed047a01a4878934f148e0a640c68f0d0fa2003408b40979e12001478280031c0e08f400a8f0701be03842f98d8500d2291c7868037007e11c48738f010f6e1efc3748049102621bc777819b012e499c18f82991dda3ae411887d08203114423284591e0203fe8b38f0281bf000c703819501ad026642c93810b0a015c2ef4095862a005437586e51dde44d47864025a34e177a005d3610aa21fa442a9176800b009478481091ca6002c6c2848b002a00140b080db1e0e3bbc27c84c102020c7c7818461012a0634b3180fe812b15240018e07047a4d3c37e8f010a8620e498c40258006002c6c28095098e3c0470381091ca603dc2608f070006009470340958a06000c70381091ca603dc0058d85047a00540c38f01012a026404b818d003a451476084a30fae027c2c29160812b000c70381871e02010c28181091ca603dc031800b1b0a08f400a8299012a007402384a31d72161423590b71d2e2ecc16982891dda08c414188170f761ea4b2a805d07f23c1c0808f02812b061c78080031c0e042472980f70016361411e8015012a06348a287d701be3a5c0d7816a81bf000c70381091ca603dc11e91450fb6070c7628f0701be079c0d5416b8d760e2c0c696a50a06394c0378003002a330469680c3176607742ff82891dda05ac77f8a470f0a308cabe41878016361402484050861060e2fe852e821b006419591f7012504260058d8500de00540c18f090a0616740f180cd021a06349d6818700560064084809501264794264828707060bb48c9410d821a3c1c0058d8503063c24281859d261a3c0423280031c0e150c02181e3002a01bc066823d032238b407a91450fae1f74409884b109256e47818fa7094a107400881a32b62067474b85f327f9068e169835f05260a14776419183063c240f1859d0a06002c6c2806f002a1f64081818b2a8e46e4a4d4183821a3c1c245816181ba0012086c00b1b0a122c00a8cc10982043478481610b2e060c0c6938f000a036c06c8eef1d2e1aec1f082bf0c064eda0c1c1610b3e330400a800b1b0a043478481832a82075c9a78e971e263c020c1c1610b2e000c6608015001636140868f09098213e42458e07032202549c7934f283a001400c8f010dfa036c0c1854314da3bbc1c186bb27fe49e20c8ccc1002a002c6c2810d1e12122c0ce8e9701b200120b0ccc1002a002c6c2810d1e12130427c80031c0e08f4ad3930d1f4e128c0ce8f011e060fdc74b854308aa3f6a086c4c100de16740f183812b4e00b400e861d034a406c04b86bb137e17ec36a880c8017000c703801500e200f40058e9701a6065416280d71e120434729859d03c6178c5d88f010a86058471681190bd62e8a0b0c59d0fb20a5c0c58385238a4a12086c00b1d2e0b1478480031c0e065406b80f7038606ac0f380df0fb642ec0ff8f010ffe178c3f6894481bf200406f400b80de000c703823d01a204347818461270e002c72981931d82068c06b81911e01002e245829f1e1216747e1848b053e3c242ce810d1e06118428180d11e0e035c0c687d91f82002c716410d89160a7c78481dd002a2ecc281806f0006102c0e08e530b3a0ae406b818d1f0e06140c387d900320424149816120f204320e0c40b0006381c0c981c1039904767db8f088017153c27380031c0e08f400a8cc10bd60474784859d176617fc9d685f92b620b4c016800b155e0744891836d1dfd04762a780f509ce074caf1864d023a219c43b85190b0219cc69e42c589160a7e0688004820313047e7847b1e16036c777831f2d010016782806f0006381c01b823d002a040478384710bda13a402e87b70f7a1efc425825310ae21ec43793850a3238b425282c5053e3c042a193190afa3c0c7d38a2f2bb61614244862d0c8e046c78680cd05a6575c2e380051336225a162c889109613a42f68f05047a14042828f031e1a152437296a30c6e1b044a985810d8a1d242e483ff209e3ffa14fc1011e0e17b423884e9047a000c703803700ba1efc4378519094a4c2c2c28429026f3c1c23880031c0e08f401b805d0f6e094c9c28e2d0236222442585ed09d204dc78184870a9219a44a9843d0b96172420081d5185104de0798ba88237000c70381d903be275c74b4101802a13e4080852f09f2000c7038037047a005466084a5098212f425d84bf1b0a3c04235805d099e1edc0c68195032620c41298e971ca64e145f293b71c5a0b4c1e083e107a246ec7778eff06be) (ReplayFast.packedGroup 6 0xfc02e8f010f7e21bc28c84a509564c046c24029831a003474b800b1e0611842a48f090052006485482130422010c5b680408087005c0068e970016076402180451b0a3c1c02480131e0100a678185491e12003474b802900d6084ca08857880d73c0c230800d1d2e002c0ec806b0016041c0018e07006e06340068e9703b200147828f0307fa019c11e8b6d00863614034819d008a394c78380f701ba004c02e8f010f6e101c3d2822f006101ae0c6800d1d2e2fcc2b18fb917c6177c06b946b033a3612014cf030a923c240068e9700160764660802900d60844aa8936f041e51ac473406b801a3a5c00581d9002a3c0c2a48f09005208ac23080031c0e00dc0c680051e0a0ff4033823d027201045b680431b0a01a40ce8e5301ee0114783848101ba101c02e89b1006101168d483bb14b9010e0068e97000a3c1478183fd09da08f406b93871f861edc2c288430925010678185491e1211840018e07006e063411e80150082361406b84cf09fa438a020c00d1d2e3c0c2a48f09000a067491585a70bbe3ee40ab4029831a003474b800b03b2330410985fd0bfe04fc06b8481005a36149ad84d50861002e7818e2d0a9e002c0028f051e060ff427680292d2a1f82014ce2d0006381c11e811480270014782823d2caa1edc42193948017000c7038e2d01ea00147828f0309da003474b823d002a12940098f0700523c04969800b1e1213f40c140299c5a3c0c0148d85000a3c1411e863a805338b40098f07000a3c1478184ed001a3a5c0018e07047a33049a7819d1ca6072c0148eef006e036c230854f00ba04843db4029a69e012416083e8802712940018e0701ea00147828f0307fa003474b8067047a005425584a71b0a3c040249301250e4b8c0c68e53039600a40718eef055e0aec7768eb90a9e3f8411880128053072c0018e0701ea3c0c0068e97000a3c1401487e10fc61fb461d816d05a6161c78481dd14c6142c78682db05c23bbc1578eec8053072c0018e071e0608f42a790aa801b00340148f070be203840028f0509de072403380031c0e08f402090470f9a40ac3f19049031a063c729806b00863c0400680031c0e100c02293851c59011600a802901be36140218f010092024c14c806902064fd48dd803116d60d7c1b9822f210a3bb2020c0431e0201040228e2d015601ac8d88f0d05b602bc777406b80523c1c7818459000a3c141fe904300523c1c0358952815700a406f8d8500863c040248069001a3c1c2f880e1039216d400280031c0e08f400a880103fa08040c6818f060a024cb028e531dde0abc15d810327ea2bec12585a0808b0b4c014800d1e0e17c407081c9047a00540228eef015e3c3405587e3100242d2055c0031c0e03d40218f010082003411e80aa815f0b4c01480df1b0a010c7808049002a330417382e11dfe3bb493382af09aa134c1e7831a808b00a478386e9008a3c32055d36123623c0a022c0031c0e03d40218f01001a00a478385f101c2072411e86eb060a3c2c1008f7b10023c0c3f19360808700a40068f070be20014782823d007d010600680291e0e17c407080051e0a13bc0018e0708a20104780804307f6129c28c886b108e56a2020c0af1e06114401480df1b0a003478385f10392001478280670006381c00a8045008202aa057c4510052037c6c2800d1e0e17c407081c9000a3c1411e801507fa02bc780854912a62144821880310d605ac8aa40af800a3c141fe800d00523c1c2f880e109de129c28c886b00d6410c4a940ab831a474201ec4d1101247fa014c029000a3c1401e8f01001a13bc0e48108814313ec874406b8a920032014c02905a6003403580ab0142152478140a188a2000c703801509f611ec7859385062a38b405080cc815700f406940a1800a3c140ef95c5023500a605080031c0e00f47808043000a3c1411e80ab1c5a02bc0148f0325a6052a014c2d3002a13ec8ab844d15e200a4236919f1e163bfc32382e71e19034e78081eb0006381c11e81650a8611ac50340af8006381c01e8f010086003411e845100ba1ef443d85ef246102ae0018e072a1201ae7ee87bd0fc6200405082d30006381c01e8f01008600340e4823d002a0174969845109f614c42f580ab040100f600681c90006381c11e803d00d638b405795090fc6200407f82d30142034a07fc00d00d638b405780031c0e03d40028f0509de0724033823d01b21f3a057c551068901ae01e80af1ca601ac0ef80d9000a3c1400684ef0392019c11e80150bde0a7414883ec815f03640018e07007a0014782800d09de0724033823d0b0e4dfc81a87eb015e1ff416980d383f602ae1e08301234a3bba022c03721ce415488e403d8006381c0c68195269e3612006c0051e0a3c2400684ed09ca3c0c783803d2b663c0201ecf09000a3c1400684ed1e06139478384f11e1a00f40018e07006e439c3de88030f7221143db88130156138c00a854307f6107425284ad091a361485b80691ca6078c5f380cd04c23bb410d8eef031a4864a0e8eb8807b11448b38f0108d20112006c03d1e1a2e7c0064045a4ae3c2a006c03d1e1a003477f81c71e12001478280670006381c00a803701b2439c0c887b90f7a0b649d387c310063bbc5f380d3008a078c6c285f31ca60abc783818f1d8243c478040d3838e000c703823d032a)))) (q (q (ReplayFast.packedGroup 6 0xf61398f32806f1ab4235847129bd00a646f906311a2210491c401188f2407a007c011001e00a400a86ad2af5004653f830d002200dc0074011802a1ccc00780110aca51d201bc2511509004601480150e92003c35688cb279e0c5c0088689007900463569243248a095c01b8010807b33b43d540378aae59a2008c749119222740a08ed70c563e6c30a862d09d603748e196551d9e1edc327880705ca3ada007c0150052095c18b950f007e1a24347862d001e00440a08043007a3a3c84a815b1c02389c01b87330e92234442083cd170500de07a803708a204547ee87bd00ba027c051926d0c9a11ec767403da79e0054014803f0d1e003c18b950f0d12004412b8a7f079a20f446590630e921bec0209671007a517c4a886b11bb62b0a021d50f04ae0c5c7648a7f079a20f446587490e662c7a020c569162500461ae8ea113e205340a98e3125f23822007c00f02aa27c2007c03f0d1e1144344862d2a1e00a400a8257062e010c020804521ce1edc3dc884b100e21140078e27066e056419a8eb71c023b2c1718263002259dc766847d08f23b4c4618ece801f114487387b9108a1edc129812f2d42506c0078ecf0aae11e42108ecc808b00ec01b8ecd1c0211f423c81591da63b3c4628e268083093c228804303d601040af8337066a036487382710f721ef43df8e051de22114401886f038e011477c847d08f63bccac58ef4808b05040f5845104ae143c2f991552ce206340c78e41007a181c37e8ddb0b6a129459e8f8b0a31010606c845100860564020804521ce09c43db82530092192479f96a11c71012671596a11de90116323864f04e23bf2020c451008605640a084510c5a439c13887b70f76094c0208049008a11ec3278cbd1c563be4a0d86e11835012627a96a1238638ca022d0e70f7221143db82531e7238d4a0d812f0aae589a020c25308a209c40ac847d08f2010477a8f3b1c6a0ccc0e2941b025e3cd400393828083212c3168040808718b412b8ec90072439c13887b70006212c324864f1e663ca4020c0492d4500fea878029002a095c18b8ed71e6229fc1ae803f0082095c79880431c6e3b5c1279629065e03640a0804500ba1edc129941b0093155c58940458e8a33ac228847108c23d048ba8f3c80870cdcb14404180520c5ca878f3106ba3a940ad8e37002a095c76b8a7f02820f3441e88cb0e921ccc84a8e0b01ea04cc1388efb06663cdc0e887e3107e1ecc5598ab11f0a255406e9382807f00fc1e6883d119630343a4403f9e62095c76b803901b200fc71b81c52c520ccc9478f371e36019416f8a8b16721ac4398924524861b0c2388190807f0cdc1388efa807b16bc2d886fc80531a0400ad21104ae56241f986832a8a4f3c00a9589062e2a3c764835d0bd605042288ae912b632a43af8f97248e55e49008841104a0b7c275850f21020aac93681c707da01cc0c8401596760c5c12b958907e63b241ae8141195255149e7875f11823f4c5748841104a1ecc5478b3521020aac7c281f72335004e1dd8790801b1e6c18c83af1709002e7588eb4800b02dc17787228007000c0148f0880070054780800b002611dc78380051e0a000c2558d85009212940068e9725c6394c06e8587026d00a60068e97002a3c04005801308ee3c1c23c8f0b03ba03ca001c23d002611440018e07006e002c00a8f0108ee3c1c06e805d0f7e21bc0028f0509ca11e4785800d1d2e14642f68f0903ba025200ac01308a2000c70380370016003474b80051e0a08f4660854314363c1c27d847b1e1609e475c80150f724e1c0918d85170206b41f4831f036e48b200ac0031c0e150c11e80051e0a0fec0058013006e114450d8f0708f63c2c13c8eb9001a3a5c00a88452046107425284ad1b0a50740c6819d00f24512009c00d1d2e00fc783801300520472009c01308d63c02014c03f1e0e002c0148fe3003a000c703800d1d2e08f400a8cc1008254cc9c380db1b0a3bbc01e83e906a250f2020caf1000a3c142778041001600a47f1802d00263c041fd800d1d2e08f43db8843091e3afc2c285c11ca6015c0eb8185176a084c50a4041807e3c1c0058015014100fe0028f0500263c0411e84672caa00fc3db87b90bd6210c04c80572702579c784402980263c0400580051e0a08f427d85071e0e3c242339655007e2bc43db85b72c0d004e005800d1d2e08f420195ed1fc6519c78380cb09c6141c7868f0900f611c42f68041141a1ba410890731ddd002e78184610006381c01b8013031a002c0028f051e060ff40068e97047a112c7d78d852046067472980f7022d004e0058f03000a3c140018e07047a004c7839515006e03740a54013801600147828f0307fa000c703823d002a00dc3e484611b0a56d47d7934f10a22114780887b1a22150c252857f283a2d5a005c00d1d2e002c0ec8f03000a005401485491e12010c114822500263c1c27e8fc323523ee44d183af02724b7c7928b6d2439004e781800b001a3a5c014804308c20014782823d0006381c01b80dd00ba1edc3dc87c3108613b40098f01002a076411283fd027201146c29301094a1242022c00d1d2e002c0ec8f03000a3c140018e07247612ac72995f32671010e78185491e1200a40068e97000a3c1427685eb0bfa3c1c22c8041801a3a5c0028f050006381c11e803701ba) (ReplayFast.packedGroup 6 0x1d5c3bf855311d22f645fa40c5830e04ec0c486850e7a084435c917b0c2e06341af8757018a127474995bf0f2a3e7432a86bf04fe198c23b93db0e9a4d5c474879f00e220745ec95651536543c15440c582760624342873d0422031430b85bb0eee1d5c2f585df038205a4aca9061110e400435f882f26f648d450c827f05e20dac37c88d70e9a1b8437186df0f3e3d0c8d28f7e83831a1439e855f1f7e1d343cf83591405062609d85bb0e6e062410d87270d5a07047e583910ab6403c5b3421b8ab62bda109c7270d5a07042a98bee831304ec39582110d7206341af87770bd616ac24e818909661c6c38e871523d6483c7da9024831312742d5872b0d72185c062873d27421c7c81285312bd254f209dc5eb17e60844012855d167e185c0c685bb0e6e1ddc2f5813b0bbe084c474855f200e062439386ad03822cb20c4c38f031a0d7c60f8a3516c205a43a283551cea33e40c49445181d084e2ae875711022f64aca8c1e82771ae48bd95bf1d261afc9e7813a804b08442ae862d0d8252bc9ec88e9110256542af855317ee0d7c5f6818d0eee17ac2d5849d0966287438d871523d65754012835b241e4edc28590131c3e3abc5bb42118426403c10d8211042608843bf8b730d0a34cc2af89fc84431d5c47488f117b221047108b708437156c57642138aba154c5eb4211a7b2154c5ea420f8e7a542a105c38b01850806392851329a21bec92141ff893a00948f540538a7617049df932d11d222744408053279907f63b187b1067107ee0a288d2807f0e2c01f41d98d76433a0d1c7a1034502a623580a8817700ac05d41d383c25892062c6d10189073638d9608839755dcacf41c18eb24ea20dbc32f295906be35891ee835b18748e041ab8c2e1a420d1c0b514c1066e2ac8af0832b0e44383418783ee56720a5c16b201e052a0b0c6af0f66218c45089a7082e1844a65414b82da2c0c357818715a2058459a8725253e23240a54161832a061c5688ae3008a2ccc0b08b312b6e20ea0cac18716b22b443ad816d16061abc5718b110e52402a0c3c16d008a2ccc30b8b030d5e00dc48f8383137e1e9c14795ff166e1afc0c39129166a1cac39e8323289650a4208418fa3724f420b6c16d0cfa2cc20b6cae3031e2cc43568be9166a0c340b680451666247c01b418f966e061c0c786bf15c60c3482f883f0f661bbc3568b30831f0114599861715c600dcad180211bc22b4413f8b27031e20a441d905e831f1d5c571803706d20d940b381690df2293c1c58ffd166207ac8634045808a2cdc571932b030f00dc1c793d116b105b6568875b16221ca4a2094372c850116022816b97d22cd2022c341008900de0b5803716662cdc5448d43166105ae0b58ae3054a2a2435880371666527459a867729e219c4598416ba93a403c59a4037a93a2cd40b5803702da2bd201bc16b166219ec1529671006d060e2ef943f1da905b634282a516620c5cb3882571bbd05aea4e8b3506ae527459a926b27c9052e340814b0e91059635c8ff501d241020b0c6cf2b0a40120a5c733163904e62ac8b10826f1ab45ee41338eb21d7c417870106ce47ec2e18237205d04763b387651f61045e360867328d102866e18dd68133344c22b8d0680f71444ae08417114612e2035c07913e2045c4fa806b00f60de2049d44b076a0c8c9b281070f0d01e604989f1022e27d44fb80792a1a27cc39a86c11156350c3be89d1201e02644f1409393ca27c408b89f513ee27a404989e7083614443f389f30d5e586c05089e1012a403c4f14095861a2672049c11d13d201e404989f713d61cdca86936313e616d44f88d3113ed01ae08b89f5012a01e4035811713ea278c2d78137061a04ca09bc7570eb227dc4f6873b122d04ce08b89f50d5a1c9c098c75f2402210428783cd03d6577a097c6ad0e4e048e3ac88ac823b045c4fa406b80d601ec4f9406b8e4e01ac4e8811d0e76245c4f682510eb230b208ec11d13cd01ae4f3806b023b04744fa406b824627944f3889100d62782091c9e30cde279c35995c1113a22dc288830d0de902561ab9373012a1e5c1d5820f14824ed204ac09529ce279204ac451012904862d79232823b506420d89e8814304744f289f10cfa01444f1830d0d660484ac686ef13de1afca8680a082431d5ca5a88b6823b27c433e805113c60c3435984170a22537c12680d31a82035435d861702375554885411793d6155c4f4411583d64cd2084c027002e4afc12a41019b0209c46c640ff86463dda07bcf3304ee3b7a079c2712d55037e5488b3c81af0fcc65540d3a8ea27c2057c3f31db902ae3b6872081471b4cad140a1ab46003a04fc3b506460dfa04cc38f07224f444f0409593d2024e4f5855513c901ee4f5807b13ca15544f4407baa1a01e64f4834913d501ae39f900f2b8e543433486af067601e4035830d2c32267459e407986762b745728ae70eb6240a035c75b061a58644ce8b1928462d02022cb1113de156458e40298d5a0114035802880e70e1c9558f2480530114356802900e6267c5d58b950b5e082a039c6ad008a00a45d58b950aae16bc4d7820a80530124356807316ee2fe4014838f27a2387a039c6ad0aae2c7a035cbab273e2e52024c6b10d5a2a2a006d0d7001901163568a2480871cc4449863c80531a040144041a682214a01fc08b0599)) (q (ReplayFast.packedGroup 6 0x6740d0809105320634031806700c20194131818b00020c1442f84b512de263c18fc965130e400c8fd430580c60194413811912ea26ec8fd89688233209c800806300ce01942c6858f0e1225b2000c09d00020294053806300ce25dc4c489c3136e2b4435781330e523274640811918c9098e029831b0f2e1d8c0458177026f06ac3d340a380c6019c03089bb136a12d4441908c80a7098c18d879726fa022c39580530b3e26cc39f823e80a704dc18d879704c606740d0809100ce01849d180a300a6263c4e382c5896a1c9c162405380c6014c4bc896b137226b41c894ee80a7062c7d382b524061d8c395805312ae1cf430b931b175a0c14342847e860b057c2b14053849a1cd40318065060a014c2dd896f20f62592051c0850116017c0b98177014622c47cc93d080a7019c03086130c52106c4c98053132d04de18d879704c60ad49be8763010a022c04882990e56027405280a700be018c4bb8989138604dc4de8727063e26dc0998ad102e6028c4ab805313510c7e4bb806300ca538c0bd859f13665324568823f0d7e1cb4515426386361e5c3b1809100be018c032828304c625dc14ec9c3026e26f456887570e4e4822141c085011602442c9817302ee0a3c06a80a3050606aca6e426380be0c6c3cb937d0ec6022c048829d04c61e5c9018763035a1014240429d86361e5c9be92030ec606740d0838b063e00bc016861d0942102c80d818b06561a7414e92db0d1634e214ed3e90e96057c14e432ba0ea4eaa18fc05f06361e5c9be876301160244131c31f2756098c4d98c330945098e042809104c6385c0ba849f07ce3ea218fc19d034e022c1c5872b051a1a7c0188f930ba10c6e0d3872b04150c56153877485c757841714305935a259c4c189930836289a181cd8b1baa18e46e042e385a60b8a180c15f04350bfe4ab806300c201946ae8d671f3a1a746ad8d6f0c7218c46b2847b1ad90b963bc8935061625ea171c93b054e248ca958385126e25043ad872900c201940d786b11f290b864158821035d0b7e0d794f921010b4e807895a8333018c03081990227044c03542cb8d760a3c50240a192ae018403280a105a6360c6c3869d0c5e363a050c957059601840328d9f0d3a0282169c0610c6218cc6e2869d1b2d0b2e033806122b63622162c86525390b0632493b4857f0a9c99241c38386072473a42b98e8e003a155c38b0b5a1c5c98a89b28553032c9ce42a5962e1564591429f874e42fa05ec06d00de02f405f917c853b1f94035429781de14a435e8fd485233e3c16442879dc609c47874285a14a0b42141c02f04c71aec30f828d04c509fe01883292c71098e35195710d4d0956027848084a74ba41288a3a849f425c1fa424b98be1dd211ecc21236508de11c8e44846335542a78dc0844b12045e2415182a24592080c10104f209d46bd42218e561cecae641518a0e45bc34288da8277054409d421b9a9a01aa109c6170c8e3e9c3504211a686407c7b941f58eae4a4a0f9d39920dd07be3a1938c8383430c968419186aa3daa0c4c679167d020e3a185af0a421144252879908b617ac0c4871301061e443c693630c16074c8c6832d05f6583c3448e771e623d8c7b3954b01c613a4001851905ae413c4334083831216bc2908799207a06440728325064e1ae4a428083281d06460c4871d0b5e14842eb81c108b619fc3cc903d232a576c5d98481098a56f20c4c5af0a4206243b88c110eda07043cc845b03223ee4ae3935126c619a40f583df0b6a175ca378415084e07d481c81f32a964d2c52992e909161ab433281ef113622941c78335076a4004420936713f214d41e3858915c107d62d787711822379c10b83bb2b1d07ce0c88fb903124d441ef85af0a421dc4a37842726c6175c3cc876d1822070422d90af2072552c9a581ef0f160ed41c68e1704b204ea0f7d00506a61a6405941918b5e14843cc81890eda5734b078689032207bc20a81f31c1e0d741ef860e83e752ac52992e9005226620f7c52108dd06463b6877107163fec0074189831206420e0c7990bb255fc5a441918a4216bc3cc86050bae27520c4c72b2add061e75d8ddd0af621dc42595b51d7904ee993827704e637fa095c64722ca5092062c2771db102ee1778d7880eb01d44e489d303ee276a03aca3f153228f2012c5bb004a1abc289873701761b1c3648757018a3f2c804839511ba21948f1812b0b76009435785130e6e02ec36386c90eae03147e59009072a237443281f523c6156c03a81908257025c25c40c5804a1294357851301761b2436385eb0eee03142ef927f0b0a04ac0f981f503de04ec2f381e303ce323c2bb8c828277140c2838d171a16019c1fe8a0e82571ddc2f580c50bbe161401284a524fe1abc28980bb0d8e1b0464f8fe50a06141c68b8d0b07fa124c42d90430ab610e2062c025094a1abc28980bb0d921b1c36085eb0b76347c2948451018a32842fa949f112a13ec27c88811a1e346caca83fd24f657aa062c5eb0a5211440f981f503de031427d84f91a1e346c1fe80672089031629484510a5e49e40748ce718924e1c3dd9306817716ec39b93db0a6623b43d9827b0de100960128211031a04ec0c480c5030e02ec109900f172502ee35c87770bd616ac24e935f0966109c38d81ab23d602ec91b812b0aa62de20c3c0c5004a) (q (ReplayFast.packedGroup 6 0x3724b178dad2b9a0cd46df83171aa6154454a8da480031cac033806100ca00040108053004602946cc8d6701fa5024a12954f03a6042c3c440fd81fa00040528d6700c2019c0328d9900a6047c6dc953907b1047e03380a500c2000408f8dcd0042014c01180a31b91047e000806100ce02940298d6724b636e4010818b1aa6008c6e4854b00a9046608c89de81fb00840298001014a008c407806100ce032c6b3818b1aa63724a028db901fa14240d58dbe81fb019c0308dc901463732052c05300421cac05280cb0192525c28283bf0266047c91493550d3e5122052c02300a60084000872b014a4d7409980fd0e762feca0481d3294903f61c5935d02f20184032925b1b2a06f496c907501f906f6032806126ba062c6a58d9d1f4e365c0d5c55100a903f680d802d01fa41cc90984a282f30bbc868413380024d74011805307165094099908921a104ce030800100ca368401194251b3a014c01080a31b29029639f802300a6008434e94250e5602948f9811f24524d54a36411f8046509402980210002018c0308d6b1ade028c6b140a58046014c34e942500020e2c0318061014a16ccab4811f1ad635bc6b1877912bd047e1c5937b1c2e000402f81d702e24db4018804b23a50296011942500a60084000872b00c23e9c25194a5005a02940c5954f014e0154118805500c2028c6e285511aad029e0308dbd1b6e35442a889a9136a16e44d240a58046509402980210002018c0308d6b1ade028c6b1832d1ac1028e3bc8055138616dc4dd402380420004031806100ca008c0f181e91ace357434e90050bbd008e01080530002535401140a1865a4012011cfcd0e56359c80d9229260a00ac39085e100c2019c065850b0a0e185c011895680a7008400080531066028c05285e501410296031806100ca05cc90340a18002018c0308065240e014c000818d013a001c0308065014a0dcc96c8d9d0142364c8d083351ae241dc6a540a58516014c052829325b20bbc85e40a582ee0004029838b0e563e8435c80a52676505c95a804d03f9029602f81770986028c2d984bb052e30f2051c6b900be23cc9624053851e014c00080a180c201941ac8d9280a70084000872b00a6028439d9497294a0a3c051837126b90286029802100021cac030806501420294147935d1b3a074c053873f2949029e000806100ca13e4a938d9b1ae217c40a540a58002008402980a39a8242f434c95608143018c030806526fa481a029c00100c2019c032828f1b31008e8de826d1b1100862c980210002008c0ba81790d7a0e2c02f806700c2019424e90410cb24b146cc82f5172e098414684c305a22d342174023893a359a010c38b0e5600843cb82be804316b4000838b00c60184032893b004600840dd8d5d2ad2358c18d8d6700c60184289849f293e35a2011c06300ca0a72010c6bb02f216b4000805f004202dc05c920f00461c6ca9080530d3e0292011c021241e02e405b872b0b5a1aec0bc817500020e2c02f806101465484250805328620294146869d0062029c8da804d055603bc050873d14321c841978daf1ae6353c0a48023120d028635d95db2d160282053c4a1000216b435d80a50d3a02e4395820b0716018474e81bd0a46530c9bb80a72bb6557c050c0a109021a2a053c72b0e7a2864390832f1b5e36d43748da2814b0e2c16782cd20de06f2029d52109421aec2d6838b0e56080c08f89b3050a0a3470b8fa900a60b3a051c38b000205d435d92970b5a017c033806100ca167c6cc8db91b920a345e7805501460cf408f82028147019c030854b1aa501564b989b50722259a010c38b000205d435d929700be019c0308065014a006c010871b0e3e166c2cf8d991b922f0c35082891b7e0f9c36e8dc700aa55441158d531aee154485c4055906a188a010c05f000216b4052801d0d7605d41c580a3023e015405380210d420a2424f8202814f1aec1c5806100ca185c4ab80a7059e0b34ac18d971b424a2431c8d82814f185c4ab872b0b5a082c1c5806700c20a2434f82030b4237342838dbf0c5e372c3a58dac80ab1aec033806100ca0f9c0538d990d360152053c6bb093e1a747d482cc814b1aec0bc8175071606ac0528031050a0a3470b955507ce540a052c6bb02f206ac0ba802f170e5312051c17902ea16b4000838b045606fc83786bb05a2076418e40538e7a2f1a000c38b0e5600043cb82bf012225544a0894b00c6019c3ac91dd0e4e2214a2b893c8003024414c809d014a029c031806700ca014c051800104c625dc4c489b715a21abc8fd8133105a1bdc8f3426380c6019c0308065060a217c25a831f12dd028e4e180a3131d000600093ee80a7000404885ad00a6098c048806300ca164c49d82b70656398473d82b5055e0bccab687168657018c0328513131e25948fd882f11e21dfc4c142b781220adc289831b931e0e444b242b787161cac031806700ca3a0473082b7055e1a749928e6b1d121b9c739874b1d0d098e9018e9b2aad014e000808b01221cac4c486af0b2616b44e180530eae25dc02f806300ca2b448fd882f11e254744ab84a10c2e1adc0318065051a322c3af405392ee017c0318067191a169c2d2853f0a7a16d413f870115a1000618d87630f2e014c000817502f2021404581ab0d421a9c1468be713650006029831b0f2e) (ReplayFast.packedGroup 6 0x1cac02f806300ce018400c802d02ee29aca3183b300a61c6c04683591ce2358434e811f1cf239cc5a586e91ccd02362ef817700be018c033948b0eca16cc04694a5019a37ac6b38e8301ca28840a78e48811b05dc00c80b92a4e4c0c0da40538032017c1c2802d14d605dc191873f0e56018c033944b13f21a7c19a8e70804700040048007052a008401188b3052624ec033806100a6359c1b98e471b7235dc02cc3c3062e3692029c06300ce068484d8e6904ee393a011c009000e0c8c39f80210e564bf434f944b2a521502003c009064600840008385031a0274003806100ca0df4987941506ee008c19a80530736391cb4b8d4b1ae24cf483b8d9c80a7000412b805280ab054c099405380120e14191837700020084011833506b250541be806100ca014c6a58d7d00aa468413b8d9080ab018401980651ae2050c069405386b2067410d402386460e141be930f0e7e1cac033806100ca3c7c6c992fd267a06747918053011a3c64011405380ca019c78f80611b26047c011c0a302950086004817b00020e14395873f06462564010837d06660d6414a94d311661cac031806700c2002c3a59325062e1a5c9d2400bac52002c080402186460e1402f806300ce01842d6959b02f60ecc1d88e711ac20df424f8a63052a1a7c74a8bd2801324ec00480210002018c032893700460d644af91fb072220a441d83c52a860c1c49881f911ed008e031806700ca39c478f94071e8e0e444af400b85d2426a004c021001616d4000893b00b2014c031806500122b448fd882910290026029800100123e74010800b0a06015441d955d060e51dc9f3838f004623ea02ac06100ca20740d740538042257a011d0f522990026010895f12760084005937d000203f4004892500c6019472c835900d607e41838e430e72395a004c5b500c6019483d83910e6a1cdc72d81e9077e0bdc72c8e51066a002470a400b80420004029802112be01940058055004601846ce819d1d3e02944b081f911f60d6479140a580aa019403180a50e6e41ec49d40a592e60084000805500b20e44052405980c601944938925126a41ec39b892a80ab0084000805500b2029c49885bb1255029e000802100aa01640538ad10b76259a053c0210002014c000802100aa01642dc806300ca0da44158863014a25d424e91e312dd0296031806506d220ac4108061035d0166031806100ca25ec49a805912d90156010800100aa257c2dd805281472fc4790405985c20da2005c0210046000434e8f9d0d3e002c02c80530146029408c80a712ae576c78841198cc2255c2198f10814b069434b872b034e1dd40ce874b1d5a17cc7b040a380021a74005805900c237546e786e9062e36a202cc00b0d3e1a5c34e802309f2480c0308dd500023e7408c953b1b521b9c6e980590a520294298405980c2029c23d830312ad002e34f80010d3a3e74011802100b2002c0a380a302330004010805302ea57a49d180a712ae1b044dd8119138d029e39e93d6814713e434f869d1f3a1cac9aa80a30e7a197c34294e92bf5028e34f94070d3a05e46f0818b0146576c0534179a6aa1a7c39592850e7e0dd20a3c00b00b2000401183170002008402994070bda01846d382e51b75002e02c869f0d2e000401180210e5606940d3819d24061dd40298b4b0bde051c2f68ea32a8e1d2c373800a828f06740d085ed1bf63a8c09981472aa23872099c8f7061623f202cc0590045029605b8de12801016603080010042014c34e805918a23134052850f026616ec49592a112e504ce4bd92a11269029634e80610bda374202cc0010042014c34e819d240617bc759402380461a74011800100c6018434b869f00b235ac74592031d0a2d2c3748e6c80b3008c0008059014a0ba4a10411f898247fa052c0a52406018c0308d6f1ada1b9c6af40a580c6018405292031ab217bc07e40a5800213e490193f30d0a0bfa02cc0230d3e1a5c000806300c202946b480fd169639ac2f78e4b01ca06a402c8ded1cfa150c8c0830b12e103f6010800100a50296011869f0002008402985f10a2603f4052897b12de16e46f0897481fb24a449a8de10b7224ba052c06100ca0b7a011c0210002018c030806526ba398c9018e610bda008a029c06300c20194011c97713862b4449882e123f5008601094970046014ca049425277a1a741de805f019a018c032935d1cb2039c199948c80a7008c010800100c60194029935d014a39641ac80fd1c8603949ee8bb281fb01940318e5b00c6019418b8e5707860c2449340a58042000401180530f1601940318e65014a0a9c35140a580c6019430b861f12ae576c72e86392a923942029d4970e761cac34e900503d25604af8402380421cec000872b00461a74a1290051a8a57c2011c02100a62e8c39d872b00c20194a04942503c24d546c9832d0d321c82010c79700021cac0108023014a0004031806700ca397c17980fd054e488207ec06700c6019472f8001014a3fe411d8e4f04923e7472a80210d2a2d2c07e40a580020084031806700ca40140528e5f1f3a53b434a869b1caa08ec5a58e4f01fb09bc73440a580020084029c7970e56008e0d281a70629008639d872b00ce01840328d991ace0084a049005260a1a5434d962a80431e5c39d806100ce01946cc8d670e563fe4af882471a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2369b5846e810f301cb0140578e4a015a039c1bb25d606fa006d399040900260048389014a1e6c3a1913f07564acc9b98073256e08647e48051221a025c5b4800d1f3d01ce0048943292100362d983892186003452f808721062dea004c009011a059435c83ab014a50cc0c0835500e607020c0c009011a52440b2d633273e019a046c179119202943bb800908a201143ac872516a622b202bd06502f100269b996332bde002402b86fd011a2d34989842d08dd023627f911080af0024b19874704d202341c395ef0d7a015c1f18cfb24a22fca02bc08d0d7a00241c3933100ae3edc27f80ed27e6186c5cc40098012015eb1995ef07ca015a004c79b011a0e1c004809785de5922004c4ff011a0594046838717924afc004408d8e8e060404b819128560eac89f83550119002695983ab0f363c9400483f0832357bc0c8801d1bfa015a0c8c0572bde44fcb1984492685025e0c080a5012d0606b1995ef0302009c00b825b252a56aa0c0d633221a4dccaf780571f3e084436b851c82cb0eac88681a3019a4afc15e92ac814b116c3a38165014a1af403988e2814b4dcc1d58165070e029495985dd0bb6116c3cd86fd169a4a8c5b48f2507e200249bb8bc513f608920b2cf9f256617749b9845b132a1b540b28415005205e43408e8d172902962d68389256617742ed8181014a1e6c35d92ad27c21b541d7878e814b4acc0528f9e83034acc05281810d763e7a0c0d2b30f3608540528181072e1e2c2d6845b28c21c3c3508ba325da3e7a0c0c3131f3d02962d683890bba176c22d879b014a127435c91230dae042451980cd27a6021c0c04117ac7a28e2021c6c10cd6184c3568043022e09bc82e418b82f223243408725115a4f2c3ac8b2e82f34ae43998b1f02f24ae439887330e8e1ab4590818b25721ccc0bc8731164258cc36789490dfe1d1c3928acd001e2fa45db910d08b64fec69780652b9216d4538418bac66247c00741798d024ae43999063164905d68ec955a822b20dc08a4097a18650ca000c001012d05ce000967c82db00048bc414780020ac20a1c001270504ce0009614823f00043ea411d8002225a08cc001208d045600087d28213142c3c587ac82030c241868aa081fb1ab43938ef6814f175c33f40a590322432051d00f0d1102762dd814a811b4fcc1f540778eee2c3c03b806b0ab22c6a03bc0450ace4ccc0a54067824a020a032c0b70172081a02ccd290df90116597804515e62cb4978868100b22b84186806516021abc033814b1a5e1e6495c92431192234440e8841011a1bf4526824d253e01dc82f8acf150e0e3c1c185d2811b143c3cc8b1b20ce01ac2ac8b0e80cf1abc570830d0d020802032cb2d29322cb402c8ae11a5e4ae44688841022a01640b68799165a0194526852120ce34bc95c8ae10d02304c5438743259d0196570830d00ca05b469787992572234442083cd03d64b2a032c68103ee4cd457f86ad165101862b28b1a80b325345968b0f00b201ac0c8856902d501665878571165901160308045201e2b82022cb290cfa1ab418683c1161e1ca49a486851656016444895bb159e508c5808bfb149a59e402285af0261018ea40822280c32e9c505933315e2154c5de405f86120c3454b40599a6e53c457040558d6207dca174053a35e049201bc1092c5100ce3cd83ad0db20332011c14d18a5002e394875e801346fc52e40018002002446492b90e66251a004c033001624f4011868d00122552005c037103a002c03092d7124500de40e800b00c2019401b40338066255201bc1af126500ce43080331281002e000800b2572000439889570e5e1ccc49d9633136900ce03380610d6647f2011c88100c6019c011400b927623244aa8051001356dc49b40018016000400489228047014c4a54009801200044ad806100ca0c2c0d7882310421fe441f91e1079a07c4003c023006d0006019800700020b4c031806700c2252c49d890f0296250429c81f710fd00ce031806700aa1fd4800805300650156005800100c6018402a8059032e06640f8890080b3246447a855912350156999895a80a747742c7853b132500ce003894a80474ccc03540098002243a003c009000e116c0a54007800e257a004c9410aa6251a003c00b00c60194004800723c21fd441391fb0fee218c3fd875700ce018425a802113161a344b540218e4e4d62003c0090eae00040338061000e1a3448a82c51239001e00080091222001c48d882f2599002e169893a80130b4c49d86bb0eae256c00483830d1a002c4c489bd0d661c9c03380611182218c25b841b1621002e2d493fe801324dc031806523f620a441d9450800f0004169806300ca24448fd89128003256c16982e300420024395873f0646001c029800125fa017a000c007001202341b98173004624ec000806700c2002c0198dad1b720d6402c8d77234201546d2405980ce018402c400b800e00240468373054e008c1498021127600041c2872b00ce069c0ce87750f2e04749d1809d06b2002a04ecf471d520f0c795400b80c21d2c851833b013a353419b800a813b019447b80d3026627747cb408d800e0024191806300ce56640468d671ce20ccc8518e5504e2393a046c0530e560024191873f25fa0084003805f8d3e2712029c2a700460024003829306461cfc0108001070a) (ReplayFast.packedGroup 6 0x3400280fb2c4602b463b827318f103ee00680fb18a6001462d833704e6316207dc0fb026b054c03540fb8e560034344862d254600140548c7f18fa31e40af8543022203b463184fd0bfa07747e18b110bce00cc18693788153001419b80a9198e09cc66f40a9866e056c12b8299000a150c06b8c95197602a43db87b9100e1f0c97a91cb19a6428c62140d782b60d5419b833504e62b7466283c3192502b60ac81f280a70614b36805309f62d347f1400d801a33c400bc04f000a1db43b48257169a096421884cd05090036002872b19b2003467d868f0d1211ec3168cf3002e02661398002802f001466c80db0ed61db43b087690746588c67e824b09ea054c8e1400d800a09ec66c4005815a0014006966d030a57b404c400d800a02b47e7876b0ed2003400b93d4801b0034002818508523dca056c0052cda00140c280ad08c2344a056c005014711d40c2409988ea11ac6834073807600e465640538132118c6814017ad12135a006d66d000b001400b806d004e01a49549294800b014c039800d06aa3264056876d0ec20fbc1a18c7b038a00140a08451014618b4324864f19fa04d467940ad815a01cc0518004815b035c03980ad016a02e40d0800304e232aa056c00d00a6035c056876d00e61d841f7870f0e1a1da40b181e5233e11141f3866681af01cc1aa800c815b01cc029800d0eda1d84176950480e70034039831d2c9e0052039c70f0ed25552029c00d00a641cc17682eb0e1a1c4c876834a80a7003410f80158e56055a006c00d002a01cc1f1805280e703ac2074015801a0054395835d00a701ac3b5876d0ec21da40a6815318f64be412540158e560f8c61a400d80a61cac03582a5002a1cac006835d00d608143b0872b25962f42006c00d00d500563b5876d2cde559a006c0150019014e029806b024a1dac3b687610ed201cc62a824b02920cdc6294073828a053c0cb8c9880a701ac39588e30ed61d84092860f000a1dac387870d0ec21cac3048d4d03ce09849a6401599321dac3b687610ed206640a781df049603ec029400d99321dac3b687610ed206640a78fed0495001600a872b001a42740568004801b0014056800d000a00543408ca301ae0cdc09f8ccf273209c465b400d800a016400a845105fa1dac3b687610ed241d403980ad07a61a040bc8d011946233c3d9800d024a227c974943b027a079c6928779272104f60fd8c88801b1a04651876b0eda00348d781df01af32240a4806a801b1a046519075001a4e640b8813d201a32dc644814901a502b63408cfa80e70324063870d0e2602b2002c70d0e26001406380c920ea01cc056c3e307ae5be41a64073802a00140a1872b00d61dac3b687610ed2328c0a48c8903be04f48d781252956227a002c72b002a01cc00280ad063a035c1f1921119f5035e00a8073000a02b4066872b00d61dac3b094b117a102b639582eb06220d740cd4005802a0014039c72b0ed61d840758594802b005403980d7028602b206bc70f0ed2555418e407381de121a00ac14108a21c3c39587692aaa035c83a8c33119a0334073801500b2003c0d6829900e605d49bb8681189634840d484af1a0d05d6395800f053211442528681035101ce02c80eb01ce1cac007964f241e41d4387871100e61bf49d08029031501ce3b4876d059e0a346a0876b00e605d44d940158e1e1da4aaa80d720ea30cc066964f119a050422880e701d6033c3878769034e0054aed82ad0d46591ca8c920f0286328c6258d2119aa333c692938705ba051c3db41438e56484200ac72b24221cac00a87690eda0b3c14c870d194606946258cfb1a422ba49c395db1f5a1a7447081ed0f760ccc69381431a01035e0d587690e1a1cac056960f1f221db43b0835501ae0c4c5b4829f04120fba0d5c681015b0d5467d40058e1e1c3439590c321ae0c6405680052c1d06a68488c4a834f1cac00a8299242206966908d1d28ba312a0d1c1cb040906869518b6904ad06660cc8c7a81af1cac12b80d683371c3438990ac815b1cac0564199829232620cbc33718e50646144955521a106165a88185266601ac0cd8aee830b052c9e08aee83034cd45ec883a8157536c7d2409f8e9e5304a5b4085810a022c9e88323237247dcaff817712fd02367fc8f9d26c90196036806f23290166004874700b22244007405982f2232402c8acb0eb62f64589405980b230aa02bc6ad00ad016602c808d071601942d89299258d0196448910d08b601945db408d80120ae202cc08d005205e4464845b0e4a016445687591651016602c868102f223243cc845b0e4a027c35f9309076a39fa04fc0091192233c3d987250eee22b47468759008a10643778aad15b9023637e8059011a116c0bc88c915520602046d10d0f32116c3a183b50f1e0c8c3a191d7203a027c0c285410d3602aca31405988b605e4464889100b202344c68180811b2edc04685270ac102365db80b908b6016437e87990e861aec3a38b4d26ee128cab98689011901669608bb70a4a1e6481e879900124b045db852501121d0c0bc88d110821aec116910d016e3f142028191071e1e3c3c8869d0d32268405c8aa7043a0b3402c876d009e02cc57c931083231d1c0c881eb043a0f1c4ff41918a4a40f20c0c7251cfd05962d8820a815f1abcad240a58c723d4a04bc257015d)) (q (ReplayFast.packedGroup 6 0x1b0401b8a590722239201bcb2d00e6014c02a8185008a543453b8a750cd61e743ab803714ca508c53440738066014c02a81852a1a01145708b2b03e21cd43608bb92a220e3c56783830e7e50440db80fe80ab15bc58740538296014c5268acf163600942ad804480a729340298055165e1d5c019832302962a1c570828f0d762ca41e4802080ab2cbc3ab803302962b8402a8729161d014e0a5805300e601f40fb8b2d0eee011428a83b5006650242da85f5113221041e6889100bd01f603b8a7880e700cc570405380a62244029835f0eee011401980730ae62ada039c777008a01cc2b98b8880e701140bc88d11082233c3d986811f0a50d4840947709d6145c17381c7022a0e72029c179119623243928b2f0eae014c5ec922f1571014e0bc88c9165e1d5c02988d10646062c355803317b22e2c5ae8c1880a72f6453a403980a21d142d787a10d021ae48bd95590d7e31c42da92ef0da608343044037800a0482019cb29201e2cb40bc88c9001234fc59740238ce6490200bc86f023d00362849150800b00dc0198017001a008c01c8769000a1db412b919300360b345a693990e5630dc13d8273199a333c3478053028207cc0a98c5880a71144667862d00a6331cb2a87b71096114c66486470dd23342029d12b2cc24ddc6648ccb0122432c094885500e6316201cc0370ed200143b680170046095c8c9801b059a2d349cc80330c5a00343958ce519a632ec61b827519d61a3c228805319be4fc4b30937719c6024401c90cb0252215462d80738f7e54ca029c03b08a218b401c805d0f6e201c97a4039800a05040a981f318b500de0068005006e095c11d90a305320964027804b00a633946218cdf0072316a029c03704760964025804f04ae0a648518017001a09cc6668c41198e316401cc4af08ce054c8484037802e008a019c017000a1cac344960f006633aa00bc0050e5600dc344960f251e33ac00b80050eda1da411c80ac806f014c03e8073006e003412b80390c92005a01cc257007101f601b8053001a193c32d8d210dd2349a039c03700a600340398d0d1a2619243748d1480e700dc029800d00e6192462381850906099c00b4073853200dc316800d0e1e1c34395865d0d1e1144039807d01523424229884d0f8646cc13b8c4f046e32e2054c6e9006d01f60028c371a46341416d817319ea0ccc19b8cff03a23212039c267007300e413b8cb280731ba413b8cb8806f014c316800d000a33ac672864f0c9203746708cef08ba00e46218cd906660cdc66e8c7905ce07440b98f8d006e337a01cc00519d6339406e8073194e00e422e876d0e561da403882d1001e0fcc02c820501be129403e82a3279501f603e90910f8a15941504073800a1cac133823704ae337c62182990479014e002827b001a339423981850cd21b9451b8cee806f598467140158cd60622006c00d002a001413d8279194d005638787690212003400a8023800a008c0968ca68047001413b827119750056006813d01f6005409a80d708fa01cc228803700da0ccc02980a90f6e212c64c80d902aa33cc67891c3263213d467c802319f902a600290e7192a09dc648405381da2b1a01bc2f708fa1144002876d0ed20b2401b87b70222114487380050ed61cac3b48277192a076c53183f30346003a01bc2f708fa212c01b8451195e32b41fc95eb263210e46588cb509ea01bc52e8023197100de4258451000a09dc6708cdf0876153c1a18c78802b04f40068005002a11ec0544015827a03d4242862d01f600143b5870d002a14848819549006e014c8a39163179903d631680f4821313e427f86a081f703ec316800d000a04d409e84510212329c65b8caf08fa01cc65683f902221edc425843909ea32e4324812d84e63292088c005194e036c139805d194a0534655833718e9042609a8005027e04f4002810908fa04b2084c0fb026a04f40028485021209dc66f410980721144316800507f209dc66e827119b232ec3248cef09ea10e442a87bf21ce32540a18109028a316c64381110bfa1524674414582ba44520a1c2e7000a05cc0e8833718f104f609a800d030a04f40c2800508c204fe13b8ce0827b11846574135801a035c395847b0d1d04b613b8cea8213001406d80d1188503ee0068005015203d6395868881af0014054cceb002f09dc65b400d802e0032029d6912d3900360a1800c80471dac3b082fb03d238a4084400d80a600143b5876d0ec21da4011847b19d6003444f9623006709cc667400d84ae04d4029802308f600340198b4d226500ce3b680050ed24cc423d81112cba150c0878ceb01b613ec31680a907b6063406b8c8902be152c0768d250bfa461c0ee8fc300663f9206bc00501ae33aa054c0f501523222011c05300461212056d19304ad008e0298451001a0014387870d0e261db43b0872b25464e64344862d015a04b407d835d20de008c09e824f07e2199c52583a70752042488c90d2827b1c3438983d504d62972011c12d145a5a6c01186cb18d503ee096862d04ae4a8c00680050eda1da40a080fb02be04fc11c919305e2297451686cb027904fe096815f01da1c3c38687130cce13fc21f413dad3631aa07dd39904ae4a8c002876b0e1e1c34389876d0ec21da4b1191cf27160574333828504764b6427f80e90a5e18245238352815b) (q (ReplayFast.packedGroup 6 0x388c069925880cf4fb46a6925f02f901367dc800d201e4d240618317003a11f439d832d01ba0ccc1ac8335014e019c05a804d0335019e0068fb926920074061900f062e0d6419a8333014e377454a8adf08fa114405094250bae0eec1c7910d082a116c019879d0e8e17ac0f585f914c60f2c41d887300da1c2c0338c15030e066c29c92c880db01b4482829b1259030e05094251f720ccc9a48359066a0e3c053900f001a0614334831708b60a1c6ee850f1f862b7c9f694e113b10286006900f1f720ccc9a48335071e029c33486bf0f1602840cb850f2322377456f8a950de6417a050c78b001a403c00e873b1f720cb406e833306b20cd40539363062e4bcc0cd401d9f724d2439d879d01860074050916c803b030c006900f062e3ee499980a70e761e74107822126d60c9c1978331003a049c0cd40c3801a403c18b9333221a029c9a486690f3a1d1c0588ee1030a083c293851f016e030c36b91f48187061428f85270a42443422d80330eb217ac36690fb176237740c38b21130a508c4d740a1a0fe191c0508120816f467413292e4814f095c006c00d014e3ee49a4845b0f3a02dc8029425066617dc5a680cd27f21aec061868b056654d435240b7a69202dc367868a816f003405392a3016e1b5c87f40b7816e003427f900f0e761e749c686090ede1dcc9528b450a4e44c205bc00d014e17f430092a31781003605b80a726922d34066800d284903363ce8150816f02c4053804f04b2116c39d8174816b1e7481e843081633db42408184814f029c05b80e701de03ac05c80b5016202ec39d879d1f721c2c81e80cd041e03949b5848122124bcc1ac9253043503960168fbd24a60c02066d2dd0f3a40f406694a122960692066c1852bbe1e7481e8f6d085652ccb1092531382057c6a689cc816f029c05d900f0639029e39d92bb019a0b1c0d080b7179a116c2ec80a6816f02dc29393491f720394345879d029e0cb44d040b78d764aec05b870b019a386c0cc8fb901ca0684163873b0f3a047c0d2928f020a12040b8936b0662500c0cd4105830a40647b640e5819a3f4435e8525045a386c0cc40cd83461dbc3b982c90b6216bc95d81a9221a039406685d7284a2d6c0cb40e5a576068c0d4910d0ede16bc3b982c90b62069c39d80e5010206bc0b990050356494c08281070d36035a0d5c1a30b6203940d7830082e7181c7dc845b0e7623e40d58172835f4ccc09241ab866a3ee20b9c32d039a05ca066c0cd154653620d4c73b01d217dc9c6942509fe44c20d3d50d20fe10a45dd81a5aa1a06149a4845b04263db20d1c79d000a4ccc95d879d201e068c0748bb6834752243074199a21a403c3ce81a11be206640c2820f00ce068c88490a883470b1c9478125033506863b795ae8337136c035419988a2065c2eb914b1f72066430b86cf200a0ccca064199a69211443454197876e50920c7c6e927d5059622d8032800b00140b24189800a0a420c1c005041505f600287f282eb00148134173800a27e20b8c0052b2d05ae002885c82c70014aa5415d800a37a2061c0050185056e002922682b30014ab7414f800a258a0a4c00525f90516002912282870014a6340b3800a02ca09fc0050d0d04f6002962a826b00147d0412d800a48ca094c005079d04860029056823f001488f4117800a50a208ac0051d8d04460029170821300148f840ff800a3f9a07dc005048503d6002921a81bb001420440d9800a08fa06bc0050e4102b63938f7080cf543403340a98296295456b9595164501e60aa8eac80ef1aec6ba93d1051e063c523926280c74f5427d947880b716ac0194045800a2d92021c5d502fa045a019c043201e00cc02d8185008601145c49333140615bc56e40458066061402d856715b900ce03b80630086403c02d950d171a114402280331a86578454b407780c61144022805b008601dc807835916fe2e248e685bb27ee2e3203bc06300d611440228777287e1144022805b008601dc5bf835724d64fdc5904077961e154c09c406380b6010c8078b8a80b72ca40218077165e1ab402d94e5116a3e24031814b27b62c6a031c005061a010c03b8b2f0d5a016ca7288bf108241f456780330f3a3e8458095e10d5a016ca7288b7008601dc5978757114e2a1a02dc04300ee2cbc3608b2b00c61a140c280a92666016c03c40a9808601dc59786c11656018c34281850d7e19f418686ad0782052c28a86f5117e210483e8acf2b460c5c12b94810305018e0218077165e1b0459586bf0cfa0c341e0803300c65784ad1814b159e29cc58d407d8cea0612039c0851a8101862ba818480bf016c0c24053861a3cb2021cb2900a6003c02f8b2d00b22cbc5968043049a1ab4019838b02f2233c3d9868100a61c945708b2b0f9602541478ace80bf2cb40bc88cf0f662044464889d0d02014c019800f0d76017c5708b2b0e8a185c18688ff0d5a1bd413e86bf0c56143c12f86a10cce105499d8fa680bf2cb468c817880a7014c0028b2d00663e7c35c8ffb17d1014e002803316ca2cb4a4c816a806f14440c24033806e2cb4019933300a500ce019806a80ab10640c2403796520164356818a806701840198ae100aa29340f88037030a014c596950d0066017c1e6883b113a34da01bc055030a014c596950d008a00cc0398a7514b629dc35687270e6a) (ReplayFast.packedGroup 6 0x1ee07f803300864f3c3ab807311ae400435d807b0d8203ac05e91c881ff1afc03dc03300864f3c039807a81eb010c35f86c12b7e03aa073c04502ad01c69d9808e802f2a941c18043279e1d5c03986bb002e22b40ad88e9014202dc0389464817b122ca0580b681030254050407ba7c602da012c025029501ce3568008804b009405b4071871e0e449e8809a802f02046a086bb070625f42c980d5051e01c4aff801700e501c605380e700e20374004828f0d761c7430b91e501d60e9403d849f030a1a9427f8b5a810322442c980ff0d7602f41268009051e029c3578383137e1e9c35f84a111724ddc0c280f5247e43440408c2f01d20ca408b86450cae120a07fc24d00121c7430b91e501d60e3c826804281eb1aec05e828f0f4e57fc00b87a30212165c9f740f1951652f457240ad95ba02b454140ef9dca3b0c31c8eea8013002459d40a9801202a204bc009012d03ae0048b3e81cb00241f9407f801201fa070c00918890376004943881af0024a5540d380125152066c00912b9030e0048c08816f002459140b580122f5a053c009161102860048ae88137002456b408f80122c5a046c009153d020e0048c1680cf0024618406580122ff202cc0091525010e0048b428073002454740238012295200cc373280d002600c8059167a1d5c0048b3902f2234442088cb00861c94011838f27a200e48fc8b05003a2e52021c05900120064a418a8b27622ce2014c309061a2a7200bc38306262da41d0817f06f5002602c8029002e00a40048b5300cd00265f4800906461aec0bc88d1108216a407f803980322cf4572945115a500a60048be90c2e019401485610d722fac0218af88053002419183250c2e525424e8049031500260418009002f1d1c7cf800e8013002402c86b90106185c3a280d702f2231c7c488cf0f661a0400c87470136010c01486bf011e005c99f40298c2e48d4adf94a90a82041c08580390119005e004809b0bd6016400c8451010605e446787b30d02023c46f81d5094a05e446787b30d0200648f4802915661bbc37685c5061e0b6400b409b80b200640418179118e3e2446787b30d02185c04d8de10d7e023c99f91e922fe2aea04dc0590106185c3a280d70a6a05e4464888100321d1c01994a917fe16242c5848b02ce525401cd41f001d0026934808302f2233c3d987450d0200643a3800f0d1e0024028955900721afc047d4bb1585020e5f4808f003a006425285eb02f2234442088cf0f661a0402c8bab170615b42288029061a1cbc92186ef079a417c36486c701c2020a047c68100320164b29856c8113035caff87a708220e0c3d3828f022d01ce35d82c902360b3a02bc0f502b900663408073173601cc00c86ad0eae05e4a2088c880330164053805700e605e4468884111921a0400c86ad16aa0224191944101362e943ae4017802e1462044c05916f9015e3ad805680e701cc00c8afc80e702240478323013635d4356805902f22324440889d0d021aec02891f700e6164c0b3802d049a00cc24587050c49023e356805902f223243928a6f1159022600c86fd049a1a043ae817911921c94b3f406d8d7a13747b784d6808714842d7849b1e2d00660bc88cb0136029c06980430d5a1ebc05a80cd006616ac06c8019011e185c209853f2741006604d80d90b561ab405a808f003201642d5947d179e57548f593a103fe46ec8098715019605ac1a940438b5e05e4464889d0d02026c35e86ad01ba0e0c021824d25460b0c315841500da13842928bb68087029c04d80dd0706034c356817911921c94ac8804301b20282021c72502f2232435680890b5e026c35e808f00320c9c05b853f00861274aea91eb02ba0a248dd8b47018651c435240dd8d5a16bc04d86bd023e02d403640d9851a3522069c0a702f2232444e868101361af41c5809123a61ab412683630c56184420a8191267619b48d2804b214d029e004805102f2232434086ad2796029a036c17911921a0403640cd8e4a58c2061c7150e8612ca05bc72502f2232435680b51cfd023e39281791192022446787b30d021af4018808f1cfe127483684dd0e36143cb1b8de08113126473f404380321af424e8bcf00863f140448494816b05e4464809b0d1a04bc01940b38dd23cba053d5b715b1026e15c86ad013605e4464872500a24a7c53e409b81361afc15c868102f2232435a889d0e4a3e7c12886250c223784050c1230065026e0bc88cf0f661a04a5d4083ac2e04ca036c725115a4f2cab1406780b2062a026c0d904b100fe2aa8184805b05dc14781370f4e1a9401f86172bb1007635e85af01fd003600e9349001a00442018479025500367dc9349003a44341ac873b009a40140068fed24a602cc1988019005a18fc088808308610036006900f1f72013418b9409003a0d6488680a7014202d403385af0bee026c0928fb906b24d24078806d033502d6050804d200a3ee49a48359201e116c39d9039016a19240b140b59f720d64050804d200a4e6c00e80a70e760d4c38e81430335028602690051f724d2400e8359221a029c39d85b100ce07ac9cd821700da0d4c6ee8327014254c426d40a19f724d248078adf200a1afc1ac8669001a2ac44ec406da00a535c32480b680cf01348028fb9269200741ac80a7201e003422d879d0c1e54fc8c8818500ce)))) (q (q (ReplayFast.packedGroup 6 0x1205fc023280902dea788004816b008ca3d40a9a8120012053c0232349029601187828147401400240a19f7e001204dc74b0009025e3cb800481231e74002408f8e7a0012046c02315b902260118b6e8107008c114407f8046089a039c02315cd01c60118aea80df1a14002406d80460c5a032c7530009014e3a88004809f0d64002404da6920012025c02315bd011e0108a4880630014011804f00ca011c0188edb1f72013406f868515d60c3479686bb2ad6012a027c005004601340328fb9008e1a14aec95231e590136002802300ca3ee4023868500623b6c02780531eca576435d8f2d04de0134001404f804600c40278eda80a7001401886bf1f72385c025800500ca011c342954904da01640048a00809b0b0412295fc808f3d8c01882791db500c60028065239a00147dc800500ca2d349cc8031008e077c929873f00a63d848b7819f04aa03fc026405380462d3402985491ea6113c0658c332506514c79640539642014c796806380460c3456f405380462d34aec928918663d94001844f0149011e002873f008e34ac0268259047249f2023c06300d500c601180311db6011c027c31700a629fa023c031008e012e9a28002808f00140188065239a00e43a887630ece008c3c940398e7e0012018d2a3169a4e6412b803904fe00c4117823b04723c840028023053201947dc8e7300c6514c79690750576421c6d78f4901a200d414090cd00b900e6739804f008e012c7a78daf007238340688ec080d30014011832700561cfc136834f172254b2033cfb900090196002806700ca3efa033c0671ea6048c3458f6280cf049c80f8f4e80cb049c0958f4f1ea6193c00191592689018609080611621018e03181551d55018e03192f902a63832031c14d1c750166a0880048087008c12b80df02020c5c654400f81461abc00740218042010c03540218046001456e830d26660d6458881f7266a210402c8021162501660118c9b11aa336a021c02315ba0c34485883b162603f4356867d2b6e1d5c9488acb16322244b3440378e6a1cdc5904023a01e001200bd32b209a2e3a00ac8e9104e0652000c0011d4d004e2af8138801f00dc9e4400b976600260639010800b0014021808f279e002c03980b70a6e2d7c00781570ab221d4011806b0a8a4e7c004400f807e023a004c0e10011002e04787290016004c007400b800a010c005801700e64f3c00a806300b1005600280148017028400b809b011e5574420875700e6002a031c0950119007608884dc800b01c40a58799003a0014053401d801e052cb19801c80af161c7374051a32608e49d5404580c614a201ccdaf1ce6064c706402d8256047c7a94017802e0144007401f8e361c745098032802f22441c28017008a16c400f93ef01ea05dc9e8801906e21aec0168039076201a461e9073262a25fca81874500ae052408b40398d76007c1418d40802f005c07380f5070a0a3c5ba818306f601bc08582cb0f45005e9f7803902ce0194004801701864fdc8308aa501d50196004806500ce00e43ab872728b1019e0b380390b1a122c35d8051005901960b3803900ca0c8c2dc80b524962214477807f0e8a185c0444065851e1aec04885b3026a4b643d1812900d900e603380650aa6020a012c0c9017202fcaba401d804a007400480eb012e00e46a18042812f583c344802501ca095c01c8309012e41ac1ee8158804b02a407580d3001203ac06e960f01ca4834344889d116e095c01c8309299a41ac066802481a71afc9b986c10085033680780eb2c1e0334069848701ca4af407740d3a1864a5486b826124dd0336861929521ae450406682610911033686b844f005e03340289552819b435c22795db1f0102a602280a7a79e004a011c023021e0d548ef4023a01e008c06b4025806e029a011c10f220e08642d88389037201acaa88d4c802f034c03385b70105004e0118073002e005404d80a901424a7c41d8013019a56140f74013802a004c0538023002e026c3ad80a90142570c80085b5004a052c0b281692cf602da066c921029502a6054801502ca055a054c015019a579400b809b0eb601cc46b90010151004e00b809b0eb60054011807311ae4004009813f00b6023c0b48fa32495004e00b809b00e6004c011929f1076052c49080a08027005400b809b0eb6008c03980cd0b5e1e640b2801d014202dc29d92490b6a1d0c0f7910d00260e3c28e890880bb114402e413388a210e2097c451086d04ae2308184824f11ac0c2412388be0612090c56f0309047e23881848237156c0c241178b0a1502019c5a70065044624e80328217127c01941098b3200ca083c5dd006504162c8803281ff166c01940f582f600ca073c5ad00650216342812a80d301a404240d98d5a539205ec6b9055102be00683b881031c9c616407b8d5a537a036d6751bf100960fb80ae802f224400ac07300861d5c9e788c100f6002435d8081002a061433d8161014e16ac07a868d093a1264957850f00d9005600a808100461aec9e7804300e601ec05e801701360254050838702b6009200ac07300861d5c9e788ad116e22a400480eb002a1cd430986c124e630b40c786ee817b020403980430eae4f3c45688e900f6033434680d9093237bc5e791eb0b6a057499680ea810301ec2c9809b00864f3c07380730101) (ReplayFast.packedGroup 6 0x32c01c80530ec60164000806d0006488405e848b0015000e03381310072014c3b18065000204fc2828b6d0c8604f2000c0570eae00b401c80590006014c0328669007e01f401b80150192138c07780110d7e13fc284850b0062006c005800107fa00ec3bd8cf71e5e23a447582d7113a00942a38033014a0d2c19088af0c6a08d40208132806757fc06a861f00b9009607182d707fa00dc0258b21025e18d4426904310b204649ca8491092609bc1c9862709523fa4602401b8072014c033803f00fa004400a850509fe032405c80cb0ec61d9c955876500b200b426b865309ba13642128083010e2be460e834f00d2040c08640118072014c00a8065007e01f43b2876300a216d400d851b28de0044aa6401b80a216d400a80ef00b200b40018025001600cc2458f3300361432012c015007e110403e803900a61d8c01680672b06009414781310c85014600a80ef00a213ec283803101663da2028c0150172019c028813100e601dc7b44073807e01440338015026202e4039851b00ee5532039c01501de02e402c802d0006006c01880770165014601c8053002a03bc3b18059005a190c35080358916125c00540158072014c3b1802d002a00d405382ed0c86033201ac03900ca00fc00a847b005a000c990802d000600fc03e803900ca005423d807300a201e42a48035164101e61398f2e80e700fc03e8067018e01ca028c059005a019ca974015802a0144039c039007e01f402987670ec600b4033914714122db40c44051802a014401f802d1c2e4c8c02ec25504b1014601c803f00fa005e029876300ce005a00ac039007e01f4029876300ce005400bc1ad089d005602c80670072014c07085e7007e01f406380310ec61d9c955802d0006015c0588415002a4cbc2f680f304e22d3412a8af906960e3c00b4015807e01f402c8b21002a309c2a98bf4802b00fc03e8b2100b200e40298057006e1d8c0328669005a00e400a881f071e1ab4393809d1f950056356875717b2277c7ba8073002a2b5201fc05900a200fa022c08f014201bc0298091008a014606e811a805b00b402880e101de437a028c02d00ba00e402987670ec6014202ec03900ca0164947816f00de00fa016c03900b2014c03287630ece4aac02e928f00de193c01f80e101de0304016405da5560b3c16680e101de0304944803100de047a02bc06700b2052c59285531631011604780a100de014c01ec091007d00d6001803d0c724c8200dc52900fa0344000800b0c72122c00d85491641006e01f807d00ce49fc9428f2f0dba026494781428017000401f807d00ce011402b800b24fe4a1474d8f5b01ae2ec490190dd05b6033c0768db100f2022401a805d0f6e204c08e816d038a070c7a58e3d003202fc1a18f2306be4894001400b80ce00fc03e8001008a015c018808b0036000c16b80c501ae483c09c8f5f0016140c04485e72242079c71f40d79ed23d6c34986990d3a0972062c067007e01f402b801b00123da467b8f5b0d261a747cc806700720d2c02983250ece464c5548129020215343da401b80ce006c00482f91ed1006e03e928f04da006c015803900a601943b1813f2991022e0188067007e01f400080450dd2015a044c0671d5a3aa4004850300c71eb406b85e680af3cac7978503241e49fc00581390f5a179c0188ea11e663c9c0f382e7224238c2022c001007e01f40338549164200cc795803b00624a1427c86dd293e3ccc75085ef0d82302a01dc5ed029500ce000854900c5000601f807d00ce3ca4019803124fe4a1474d8f550dba3d6486e82db00023d449018bb11b56033c0768ea7006a07240aa805d0f760462000c07d00ce4a1436e8f5900ae019c93f8f5500fa011494286dd1eb20b6c86e847d00763d3406d80010b7e16f45ed407d80de0282022c045250a019c36e8f5905b600ec02bc6e71ead00ee2778e9b08fa3d3406d84ad1b5603a400081c9039e3a9c737819d0105000601d811d00021edc085814100b900ce794803f00ce038c37586e91eae3d64037813f185e04e40018f5505ae13a42f680450612015c7a884ab094e00cc6d58f4d1d4e47440e48147031a1ff488e40578d3a3e6478e8f4503aa08ca019c48b0956129c6d58f4d23a2067402b80e71ea212ac2538dab1e9a4a1c045819d0066101c2184045861a022201fc0450236584c29481270976133401f8061164201f43458f5d1b661f247ab4045811e014c3b28763018a011408d40c5824e456409580c51e5105262a4812882871a9435487630e2a014a06bc1e701ad04fe033928f05820be401c824504ba1d8c029413980124812093c12b024e3d3208dc11f006100fe01f811b162104de01c8064804f00ac013801b12fe0a5435141358e52011a011c12702563ce200ec05b0039005e011801681e3008c52240ad804602b2006c02301e100160068004817702ec0024029804600a204fc09f000902ae0558004800f001c00241318046405a094c023152900660118018810b02140024123841e0012080c023020101d601180748127024c002410f82620012085c023298503fe011958681fb008c88540f58046088a077c023186503ae5fd800481cb008c71140e1804641d206ec0232c39035e43e800481a7008c8e940d18046285a057c0af0009033601195a0818f008caec40c3ab8e)) (q (ReplayFast.packedGroup 5 0x42f45138ad880170034008800b1632106c585801f003201bc5a086130d5a006c334801d2116295c12680d2803f1d643ad805b025a2b6200ec6ad001a00443348727001248040c0850f03d607dc00e4019801600640908b18803b40f40a540098002002200dc30d00e1000e0008002802f45240a54015800a4f0c0a540138cd2027c185913c801b00040358039018600340a54001809e0002008c09b00010036009856b1619002e000804f00d6002c00281eb002a052c2b58b13011a2b2c3ad81808017005c00f8017001a00446a6801b0016007409d401f801a00446a6801b0016351c00ec001066a02a402793992151006e000804f2aa10066000804f00d5005e000804f000a01ac0a5856b008d00560008011009e00e419183b50126028c1a9869b09950036000804f024a02bc0008017000a00540a5804f024a013404b800d0b6605140d8801b0092006200dc6b902224ca400e400d8002013c0358017000a052c006875b0ad62b2a006c0011552013c035833b00190066000804f00d60cec3ac800d801a15ac05640178002013c09280eb012e060ca01801503e606cc0d0803902464bcc1c581d9014e4dac05840158002013ca018125000a025c7178015016203742948023022a01840724015809a025c01c808526d50046000804d009e0ccc05182c122be000401c804d0666028c16080fb015200440579305048a0904017802b000a013c08b8109020e04143538771016900460008333066e00e402680a3058203ec054860d009e001403f8e1320a20914120822f005e00ac08b800302121a9c35d806d00ea28ec6f28df31bea37646fb80f906c20b543f8400b8002001402780ff017603f40da4003824a0a64001800900d601b41858c5d0022002c010401184ae2944700400b8d6207c4a2094be801301ac04685590095000e0018009060e0a6409a8a5300d601b440586770016001403f814b015607e464b400b94a604d40fa943a801301ac184829925d2094c33e80f500de017a001c0f102260232000c009008a000409b866904ae005409f80f700120114001850f0002015c3ab86c10052335c90086b1157d0026000806c80070004001808f014201bc029806d0079000e01f80030012110400082570072014c3b1806d2b064a3c99140098072005a001c00100b201b4018800300160024797800100220c248c0400980b2019c0048062802301640a5400b8002095c03685ed2ce23b640a48ec88007000403680030016004401c8065027e0056000825700da4c8a008c323019600e402987670eca1d8c02c8067004e09b41a5850d0d42050c0cf8019003d002e02c80348007) (q (ReplayFast.packedGroup 3 0x1c9c45d80110d8216c40018a8c800f4f0c0908006802f1d5c3568009061a00343348727021e004600487570d5a0c3400686690e4e005a007c00b0d5a01b412b8009061a003400886690e4e59a465480170bd6020458a812300be001a005c6ad00120c340058757001a19a439388bb0d5a002c39380090d7e1b0400c80950d5a0024186800b0eae003400887271f4a0e3c85e8ac915aa048c007401980161afc3568009061a1d5c00680110e4e045404a8fa5003a0e3c85e8a4280170064006800b0cd20024393830d0d5a02dc0558703272d0066005800d003201bc0048b41279a229444e8841116e036435f905f071e) (ReplayFast.packedGroup 2 0x3162600040358559163d000e006800b0006001c03780050086037c0408b40800b002c036800d0e4e0024002814b230209440094007801e005400780550012000c005830d001a19a406f811f00f5000e00686690016002418686ad001e005c003806f0eae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34472 : (runProg 6 (evenMask 217) (s34472,get4 s34472 0) p34472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R Z4829 u107 107),Z783,Z783⟩,⟨(R u1 Z1675 1),(R Z5791 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2495,Z7084,Z2495,Z2495⟩⟩,⟨⟨Z285,Z3735,Z285,Z285⟩,⟨Z1044,(R (R Z5196 u26 26) u90 90),Z1044,Z1044⟩,⟨(R (R Z1866 u68 68) u108 108),Z6209,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7383,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4011 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1187 20),(R (R Z5365 u26 26) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2016 71),Z6594,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z644,Z4487,Z644,Z644⟩,⟨(R u126 Z1530 126),(R Z5618 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2267 44),Z6957,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3245,Z7852,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z4868 u107 107),Z804,Z804⟩,⟨Z1736,(R Z5827 u114 114),Z1736,Z1736⟩,⟨Z2576,Z7200,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3780,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5246,Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z6337,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7434 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4190 u26 26) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1235,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1235,Z1235⟩,⟨Z2067,Z6682,Z2067,Z2067⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7647 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z683,(R Z4582 u106 106),Z683,Z683⟩,⟨Z1581,Z5661,Z1581,Z1581⟩,⟨(R Z2342 u125 125),Z6981,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,Z6050,Z1792,Z1792⟩,⟨Z2642,Z7294,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),Z3833,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R Z5301 u114 114),Z1118,Z1118⟩,⟨Z1954,(R Z6410 u28 28),Z1954,Z1954⟩,⟨(R u56 Z2830 56),Z7498,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z546,(R (R (R Z4275 u26 26) u90 90) u106 106),Z546,Z546⟩,⟨(R u91 Z1381 91),(R (R Z5411 u26 26) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6896,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z3055 121),Z7725,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨Z2413,Z7019,Z2413,Z2413⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3672,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z924 20),Z4994,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z6134,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2662,Z7338,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1976,Z6506,Z1976,Z1976⟩,⟨(R u56 Z2881 56),Z7539,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),Z4371,(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1461,(R Z5575 u114 114),Z1461,Z1461⟩,⟨(R u44 Z2250 44),(R Z6922 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3200 126),(R Z7760 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4785 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,Z5745,Z1646,Z1646⟩,⟨(R Z2449 u107 107),(R Z7043 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z790,(R Z4840 u107 107),Z790,Z790⟩,⟨(R u65 Z1695 65),(R Z5800 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u108 108),(R Z7118 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z289,Z3750,Z289,Z289⟩,⟨(R u117 Z1053 117),(R (R Z5201 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6226,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7391,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4042,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5371 u26 26) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2022 71),Z6626,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4527,Z650,Z650⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2316 u46 46),Z6965,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z808,(R Z4875 u107 107),Z808,Z808⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5841 u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2585,Z7213,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z314 7),Z3786,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1100 u30 30),(R Z5262 u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1927,Z6359,Z1927,Z1927⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7447 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4211,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1279 121),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z6884,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z689,(R Z4595 u107 107),Z689,Z689⟩,⟨(R u91 Z1585 91),(R Z5665 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2377 126),Z6989,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z6089,Z1814,Z1814⟩,⟨Z2646,Z7301,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z5329 u26 26) u90 90),Z1124,Z1124⟩,⟨Z1960,Z6422,Z1960,Z1960⟩,⟨(R u56 Z2834 56),(R Z7512 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),Z5524,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2194 44),Z6903,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7736 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4734,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5691,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2422,Z7024,Z2422,Z2422⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3690,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z958 91),(R Z5013 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 Z1832 44),Z6150,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2666,Z7347,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z3882,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z6522,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2888 56),Z7564,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨(R Z1471 u30 30),Z5591,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2254 44),Z6927,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3204 126),(R Z7767 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4789 u26 26) u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1652,Z1652⟩,⟨(R Z2453 u107 107),Z7061,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z796,Z4844,Z796,Z796⟩,⟨(R u65 Z1703 65),(R (R Z5806 u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7158,Z2507,Z2507⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨Z1060,(R (R Z5207 u26 26) u90 90),Z1060,Z1060⟩,⟨(R Z1894 u53 53),Z6294,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2746 117),Z7408,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z447,Z4067,Z447,Z447⟩,⟨Z1210,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1210,Z1210⟩,⟨(R u56 Z2042 56),Z6642,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2952 121),Z7615,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,(R (R Z4554 u106 106) u107 107),Z654,Z654⟩,⟨Z1557,Z5636,Z1557,Z1557⟩,⟨Z2322,Z6971,Z2322,Z2322⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5852,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2620,(R Z7238 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3823,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1106,(R Z5275 u106 106),Z1106,Z1106⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7481,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R Z515 u3 3),Z4227,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u91 Z1370 91),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2081 u120 120),Z6888,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),(R Z7695 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z695,(R Z4614 u107 107),Z695,Z695⟩,⟨(R u91 Z1590 91),(R Z5671 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2390 126),(R Z6998 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3333⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3647,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z877 20),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1818,Z6099,Z1818,Z1818⟩,⟨Z2651,Z7320,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3864,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1128,(R (R Z5333 u26 26) u90 90),Z1128,Z1128⟩,⟨Z1966,Z6446,Z1966,Z1966⟩,⟨(R u117 Z2863 117),Z7516,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4288 u26 26) u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1392 91),Z5531,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z6908,Z2207,Z2207⟩,⟨(R Z3120 u108 108),(R Z7748 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4768 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z5700,Z1635,Z1635⟩,⟨Z2429,Z7030,Z2429,Z2429⟩,Z3386⟩⟩,⟨⟨⟨Z247,Z3707,Z247,Z247⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R Z5023 u107 107) u114 114),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z6166,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u20 Z2670 20),(R Z7356 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z386 u68 68),Z3886,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1167 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7579,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z626,(R Z4431 u106 106),Z626,Z626⟩,⟨Z1485,(R Z5602 u114 114),Z1485,Z1485⟩,⟨(R u44 Z2258 44),Z6934,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3208 126),Z7806,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z770,(R (R (R Z4793 u26 26) u90 90) u114 114),Z770,Z770⟩,⟨Z1656,(R (R Z5768 u106 106) u114 114),Z1656,Z1656⟩,⟨Z2463,Z7069,Z2463,Z2463⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R (R Z4859 u106 106) u107 107),Z800,Z800⟩,⟨Z1726,(R Z5817 u114 114),Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z3764,Z297,Z297⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1902,(R Z6310 u28 28),Z1902,Z1902⟩,⟨(R u117 Z2757 117),Z7418,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z462,(R Z4083 u106 106),Z462,Z462⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5381 u26 26) u90 90) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2052,Z6654,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z7632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4562 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1577,(R Z5654 u107 107),Z1577,Z1577⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z840 65),Z4903,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u3 3),(R Z5915 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2632,Z7247,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3828,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R Z5286 u114 114),Z1113,Z1113⟩,⟨(R Z1950 u46 46),Z6398,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7491 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4262 u26 26) u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1376 91),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7705,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z701,(R Z4627 u114 114),Z701,Z701⟩,⟨Z1595,(R Z5678 u107 107),Z1595,Z1595⟩,⟨Z2404,Z7003,Z2404,Z2404⟩,Z3352⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3663,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4971,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1823 44),Z6118,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2657,(R Z7333 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3874,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1972,(R Z6494 u28 28),Z1972,Z1972⟩,⟨Z2868,(R Z7524 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z575,(R (R Z4306 u26 26) u90 90),Z575,Z575⟩,⟨(R u91 Z1430 91),(R Z5550 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2246 44),Z6917,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4775 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R (R Z5719 u107 107) u114 114),Z1641,Z1641⟩,⟨Z2437,Z7038,Z2437,Z2437⟩,Z3413⟩⟩,⟨⟨⟨Z268,Z3727,Z268,Z268⟩,⟨(R u20 (R u4 Z986 4) 20),Z5034,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1847,Z6190,Z1847,Z1847⟩,⟨(R u56 Z2677 56),(R Z7361 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3986 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z6558 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2937 57),Z7583,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z632,(R Z4447 u114 114),Z632,Z632⟩,⟨(R Z1496 u125 125),(R Z5612 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2262 44),Z6941,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3231,Z7825,Z3231,Z3231⟩⟩,⟨⟨Z777,Z4814,Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R Z5778 u106 106) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z7075,Z2484,Z2484⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z4830,Z785,Z785⟩,⟨(R u65 Z1689 65),(R Z5794 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,Z7093,Z2500,Z2500⟩⟩,⟨⟨Z286,Z3738,Z286,Z286⟩,⟨(R Z1046 u53 53),(R (R (R Z5198 u26 26) u90 90) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1867 u68 68),Z6213,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7385,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4014 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5366 u26 26) u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u71 Z2018 71),Z6602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z7590 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z646,(R Z4519 u107 107),Z646,Z646⟩,⟨(R u126 Z1535 126),(R (R Z5619 u107 107) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2268 44),Z6959,(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,(R Z4869 u107 107),Z805,Z805⟩,⟨Z1738,Z5831,Z1738,Z1738⟩,⟨Z2581,Z7202,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z306 7),Z3782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1919,Z6342,Z1919,Z1919⟩,⟨(R (R u117 Z2767 117) u125 125),Z7439,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4191 u26 26) u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2069,Z6686,Z2069,Z2069⟩,⟨Z2965,(R Z7649 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z684,(R Z4584 u106 106),Z684,Z684⟩,⟨Z1582,Z5662,Z1582,Z1582⟩,⟨(R Z2344 u125 125),(R Z6982 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z4938 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,Z6058,Z1794,Z1794⟩,⟨Z2643,Z7295,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R Z5302 u114 114),Z1119,Z1119⟩,⟨Z1955,(R Z6411 u28 28),Z1955,Z1955⟩,⟨(R u56 Z2831 56),Z7499,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z547,(R (R (R Z4276 u26 26) u90 90) u106 106),Z547,Z547⟩,⟨(R u91 Z1384 91),(R (R Z5417 u26 26) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2151 44),Z6898,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7730,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4671,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5685,Z1614,Z1614⟩,⟨Z2415,Z7020,Z2415,Z2415⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3675,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z943 u3 3) u27 27),Z4997,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u4 Z1828 4),Z6142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,Z7340,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z6510,Z1977,Z1977⟩,⟨(R u56 Z2882 56),Z7547,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),Z4376,(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨Z1464,(R Z5588 u106 106),Z1464,Z1464⟩,⟨(R u44 Z2251 44),Z6923,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3201 126),(R Z7761 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4786 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5752,Z1649,Z1649⟩,⟨(R Z2450 u107 107),Z7051,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z791,Z4841,Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z5801 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,Z7126,Z2504,Z2504⟩⟩,⟨⟨Z290,Z3752,Z290,Z290⟩,⟨Z1054,(R (R (R Z5202 u26 26) u90 90) u114 114),Z1054,Z1054⟩,⟨Z1871,Z6245,Z1871,Z1871⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7396,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4046,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1197 56),(R (R Z5372 u26 26) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2023 71),Z6633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z7595 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,(R Z4531 u114 114),Z651,Z651⟩,⟨(R u126 Z1546 126),(R Z5626 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2318 u46 46),Z6968,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4876,Z809,Z809⟩,⟨(R Z1760 u106 106),(R Z5842 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2586,Z7216,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),Z5266,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1928,(R Z6362 u28 28),Z1928,Z1928⟩,⟨Z2772,(R Z7448 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4219 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5392 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z6885,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7691 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z690,(R Z4596 u107 107),Z690,Z690⟩,⟨(R u91 Z1586 91),(R (R Z5666 u106 106) u114 114),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2382 126),(R Z6994 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R (R (R Z4943 u26 26) u90 90) u107 107),Z859,Z859⟩,⟨(R Z1815 u107 107),Z6094,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2647,Z7302,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R (R (R Z5330 u26 26) u90 90) u106 106),Z1125,Z1125⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨Z2842,Z7513,Z2842,Z2842⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4283 u26 26) u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1389 91),Z5525,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2196 44),Z6905,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3115,(R Z7738 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z716 7),(R Z4741 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5692,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2423,Z7025,Z2423,Z2423⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3691,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z961 91),(R Z5014 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z6158,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u56 Z2667 56),Z7348,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z368 71),Z3883,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5351 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6526,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2897 56),Z7566,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z620,(R Z4399 u114 114),Z620,Z620⟩,⟨(R Z1472 u30 30),Z5593,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 Z2255 44),Z6929,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3205 126),Z7774,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z758,(R (R (R Z4790 u26 26) u90 90) u107 107),Z758,Z758⟩,⟨Z1653,(R (R Z5759 u106 106) u107 107),Z1653,Z1653⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3517,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z797,Z4847,Z797,Z797⟩,⟨(R u65 Z1704 65),(R Z5809 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7173,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z294,Z3757,Z294,Z294⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),Z6298,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2748 117),Z7409,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,⟨Z1222,(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),Z1222,Z1222⟩,⟨(R u56 Z2044 56),Z6646,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2953 121),Z7625,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z657,(R (R Z4555 u106 106) u107 107),Z657,Z657⟩,⟨Z1563,(R Z5638 u114 114),Z1563,Z1563⟩,⟨Z2325,(R Z6972 u28 28),Z2325,Z2325⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨(R u1 Z823 1),Z4888,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5855 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2623,Z7240,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3824,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R (R Z5279 u107 107) u114 114),Z1107,Z1107⟩,⟨(R Z1945 u46 46),Z6382,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2789 62),Z7482,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R Z4231 u114 114),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z5398 u26 26) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2082 u120 120),Z6889,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),(R Z7696 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,(R Z4616 u107 107),Z696,Z696⟩,⟨(R u91 Z1591 91),(R Z5672 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2394 126),(R Z6999 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z880 20),(R (R Z4947 u26 26) u90 90),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨Z2652,(R Z7322 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R (R (R Z5334 u26 26) u90 90) u114 114),Z1129,Z1129⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u117 Z2864 117),Z7517,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R u91 Z1393 91),(R Z5536 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2243 44),Z6911,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3121 u108 108),(R Z7749 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z723 7),Z4771,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5707,Z1637,Z1637⟩,⟨Z2430,Z7034,Z2430,Z2430⟩,Z3388⟩⟩,⟨⟨⟨Z264,Z3708,Z264,Z264⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5027 u107 107),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u4 Z1837 4),Z6174,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2671 56),(R Z7357 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z387,Z3974,Z387,Z387⟩,⟨(R u71 Z1169 71),(R (R Z5355 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z6542 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7580,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z628,(R Z4435 u107 107),Z628,Z628⟩,⟨Z1487,Z5603,Z1487,Z1487⟩,⟨(R u44 Z2259 44),(R Z6936 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3209 126),Z7810,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z771,(R (R Z4794 u26 26) u90 90),Z771,Z771⟩,⟨Z1657,(R Z5772 u106 106),Z1657,Z1657⟩,⟨(R u44 Z2472 44),Z7070,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,(R Z4861 u106 106),Z801,Z801⟩,⟨Z1729,Z5818,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z7193,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,Z3775,Z298,Z298⟩,⟨Z1077,(R Z5241 u114 114),Z1077,Z1077⟩,⟨(R u117 Z1903 117),(R Z6311 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),Z7421,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4087 u107 107),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1232 u120 120),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2057,Z6661,Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z7641,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z679,(R Z4563 u106 106),Z679,Z679⟩,⟨(R Z1578 u27 27),Z5655,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2334,Z6977,Z2334,Z2334⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4921 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u3 3),Z5947,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2634,(R Z7252 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3829,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5292 u114 114),Z1114,Z1114⟩,⟨Z1951,Z6406,Z1951,Z1951⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7494,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4263 u26 26) u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1377 91),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),Z7713,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z702,Z4647,Z702,Z702⟩,⟨(R u91 Z1597 91),(R Z5679 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2407,Z7004,Z2407,Z2407⟩,Z3353⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3665,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R (R Z915 u90 90) u114 114),Z4983,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1824,Z6126,Z1824,Z1824⟩,⟨Z2658,Z7334,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3875,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1973,(R Z6495 u28 28),Z1973,Z1973⟩,⟨Z2869,(R Z7526 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z578,(R (R Z4307 u26 26) u90 90),Z578,Z578⟩,⟨Z1439,(R (R Z5553 u107 107) u114 114),Z1439,Z1439⟩,⟨(R u44 Z2247 44),Z6919,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7756 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4777,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,(R Z5724 u107 107),Z1642,Z1642⟩,⟨Z2441,Z7039,Z2441,Z2441⟩,Z3415⟩⟩,⟨⟨⟨Z269,Z3729,Z269,Z269⟩,⟨(R u20 (R u4 Z989 4) 20),Z5040,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1850,(R Z6194 u28 28),Z1850,Z1850⟩,⟨(R u56 Z2678 56),Z7365,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R Z6562 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z7586,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z635,Z4467,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5615 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2263 44),Z6946,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3232 u64 64),Z7830,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z779,Z4826,Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z5781 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z7077,Z2488,Z2488⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z4836,Z787,Z787⟩,⟨(R u65 Z1692 65),(R (R Z5796 u107 107) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),Z7096,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨(R Z1049 u53 53),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6214,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2700,Z7389,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z427 65),(R Z4016 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2019 71),Z6610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R Z4520 u107 107),Z647,Z647⟩,⟨(R u126 Z1536 126),(R Z5623 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,(R Z6961 u28 28),Z2295,Z2295⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,(R (R Z4870 u107 107) u114 114),Z806,Z806⟩,⟨Z1739,Z5837,Z1739,Z1739⟩,⟨Z2582,Z7203,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z308 7),Z3783,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),Z5250,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R (R u117 Z2769 117) u125 125),Z7442,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4199,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2071,Z6702,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7665,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z686,(R Z4591 u107 107),Z686,Z686⟩,⟨Z1583,(R (R Z5663 u106 106) u107 107),Z1583,Z1583⟩,⟨(R Z2345 u125 125),Z6986,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R (R Z4939 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z6070,Z1797,Z1797⟩,⟨Z2644,Z7298,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5312,Z1121,Z1121⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R u56 Z2832 56),Z7500,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1385 91),(R Z5522 u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2161 u46 46),Z6899,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7734 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4688 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5686,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2418,Z7021,Z2418,Z2418⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3677,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z954 91),Z5004,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u44 Z1829 44),Z6145,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2664,Z7342,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),Z3880,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6514,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2884 56),Z7550,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4379,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R Z1469 u30 30),(R Z5589 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2252 44),Z6925,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3202 126),(R Z7762 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4787 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R (R Z5753 u106 106) u107 107),Z1650,Z1650⟩,⟨Z2451,Z7053,Z2451,Z2451⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,Z4842,Z794,Z794⟩,⟨(R u65 Z1700 65),(R (R Z5802 u107 107) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u108 108),(R Z7132 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z291,Z3753,Z291,Z291⟩,⟨(R u117 Z1056 117),(R (R Z5203 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1873,Z6269,Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u120 120),Z7398,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z436,(R (R Z4058 u26 26) u90 90),Z436,Z436⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2024,Z6634,Z2024,Z2024⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z652,(R Z4532 u114 114),Z652,Z652⟩,⟨(R Z1547 u90 90),Z5627,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2319 u46 46),Z6969,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4882,Z810,Z810⟩,⟨(R Z1761 u114 114),Z5845,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,(R Z7217 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5269 u106 106),Z1103,Z1103⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7450 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z493,(R Z4220 u107 107),Z493,Z493⟩,⟨(R u91 Z1368 91),(R (R Z5395 u26 26) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2079 u120 120),Z6886,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z692,(R (R Z4599 u107 107) u114 114),Z692,Z692⟩,⟨Z1588,(R Z5667 u106 106),Z1588,Z1588⟩,⟨(R u126 Z2384 126),(R Z6995 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R Z4944 u26 26) u90 90),Z864,Z864⟩,⟨(R Z1816 u107 107),Z6097,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2648,Z7309,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z333 71),Z3861,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1126,Z1126⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R Z2851 u53 53),Z7514,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R (R Z4284 u26 26) u90 90),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R u91 Z1390 91),Z5527,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2197 44),Z6906,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3118 u108 108),(R Z7741 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4742 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5693 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z7026,Z2425,Z2425⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3692,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R Z5019 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1834 4),Z6162,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z7350,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z369 71),Z3884,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6527,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7568 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z621,Z4419,Z621,Z621⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨(R u44 Z2256 44),Z6930,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3206 126),Z7798,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z761,(R (R Z4791 u26 26) u90 90),Z761,Z761⟩,⟨Z1654,(R (R Z5762 u106 106) u114 114),Z1654,Z1654⟩,⟨(R u44 Z2459 44),Z7063,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,Z4848,Z798,Z798⟩,⟨Z1712,(R Z5810 u107 107),Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z7176,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z295,Z3759,Z295,Z295⟩,⟨(R u117 Z1067 117),(R Z5238 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1899,Z6306,Z1899,Z1899⟩,⟨(R u117 Z2749 117),Z7412,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z458,Z4079,Z458,Z458⟩,⟨(R Z1229 u84 84),(R (R (R Z5377 u26 26) u90 90) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),Z6650,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2955 121),Z7630,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,(R (R Z4556 u106 106) u107 107),Z663,Z663⟩,⟨Z1569,(R Z5641 u114 114),Z1569,Z1569⟩,⟨Z2328,Z6973,Z2328,Z2328⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3610,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z827 1),(R Z4892 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R Z5862 u114 114),Z1765,Z1765⟩,⟨Z2629,Z7241,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3826,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨(R Z1948 u46 46),Z6390,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2790 62),Z7486,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4251,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R u91 Z1373 91),(R (R Z5401 u26 26) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z7698,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z699,(R Z4619 u107 107),Z699,Z699⟩,⟨(R u91 Z1592 91),(R Z5673 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,(R Z7000 u28 28),Z2401,Z2401⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4950 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1820 44),Z6110,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2655,Z7326,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,Z6486,Z1969,Z1969⟩,⟨(R u117 Z2865 117),Z7519,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨(R u91 Z1426 91),Z5541,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2244 44),Z6914,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3123 u108 108),(R Z7751 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z725 7),Z4772,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R (R Z5711 u106 106) u114 114),Z1638,Z1638⟩,⟨Z2431,Z7035,Z2431,Z2431⟩,Z3390⟩⟩,⟨⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z5030 u114 114),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u44 (R u4 Z1838 4) 44),Z6178,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u56 Z2672 56),(R Z7359 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3975,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R (R Z5356 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z6550 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7581,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z629,Z4439,Z629,Z629⟩,⟨Z1490,(R (R Z5608 u106 106) u107 107),Z1490,Z1490⟩,⟨(R u44 Z2260 44),Z6939,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7815,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z773,(R (R Z4797 u26 26) u90 90),Z773,Z773⟩,⟨Z1658,(R (R Z5774 u106 106) u114 114),Z1658,Z1658⟩,⟨(R (R Z2478 u46 46) u64 64),Z7071,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,(R (R Z4862 u106 106) u114 114),Z802,Z802⟩,⟨Z1734,Z5821,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7197,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3776,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z5242,Z1079,Z1079⟩,⟨(R u117 Z1905 117),Z6325,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),(R Z7424 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z467,(R Z4099 u114 114),Z467,Z467⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5383 u26 26) u90 90) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,Z6666,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7645 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,(R Z4564 u106 106),Z680,Z680⟩,⟨(R Z1579 u27 27),(R Z5657 u114 114),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2336,Z6979,Z2336,Z2336⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4924,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u3 3),Z6030,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2635,(R Z7254 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z325 71),Z3830,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨Z1952,Z6407,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z7495,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4271 u26 26) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1378 91),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z7716,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z703,(R Z4651 u114 114),Z703,Z703⟩,⟨(R u91 Z1598 91),Z5680,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2408,Z7006,Z2408,Z2408⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3670,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4992 u106 106),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1825 4),Z6127,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z7336,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3876,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1974,Z6498,Z1974,Z1974⟩,⟨(R Z2876 u120 120),(R Z7529 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z584,(R (R Z4308 u26 26) u90 90),Z584,Z584⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5560 u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2248 44),Z6920,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 Z3181 62),(R Z7757 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4778 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z5732 u114 114),Z1643,Z1643⟩,⟨Z2443,Z7040,Z2443,Z2443⟩,Z3420⟩⟩,⟨⟨⟨Z270,Z3732,Z270,Z270⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5194 u26 26) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1856,Z6202,Z1856,Z1856⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7372,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3999,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z6566 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7587,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z638,Z4483,Z638,Z638⟩,⟨(R Z1498 u125 125),(R Z5616 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2264 44),Z6947,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3233 u64 64),Z7831,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z780,Z4827,Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5788 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z7080,Z2489,Z2489⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R Z4839 u106 106),Z788,Z788⟩,⟨(R u65 Z1694 65),(R Z5797 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u108 108),(R Z7097 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z288,Z3741,Z288,Z288⟩,⟨Z1051,(R (R Z5200 u26 26) u90 90),Z1051,Z1051⟩,⟨(R (R Z1869 u68 68) u108 108),Z6222,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7390,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4023,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1193 20),(R (R Z5368 u26 26) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2021 71),Z6622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z7592 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z649,Z4523,Z649,Z649⟩,⟨(R u126 Z1541 126),(R Z5624 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6964,Z2310,Z2310⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z807,(R Z4874 u107 107),Z807,Z807⟩,⟨Z1751,(R Z5838 u114 114),Z1751,Z1751⟩,⟨Z2584,Z7204,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1099,(R Z5252 u114 114),Z1099,Z1099⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7446 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4203,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5390 u26 26) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2074,Z6710,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z687,(R Z4594 u107 107),Z687,Z687⟩,⟨(R u91 Z1584 91),(R Z5664 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2346 u125 125),Z6987,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z4940 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),Z6082,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2645,Z7300,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R (R Z5328 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1957,Z6418,Z1957,Z1957⟩,⟨(R u56 Z2833 56),Z7501,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u44 Z550 44),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1386 91),(R Z5523 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2191 44),Z6900,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z713 7),(R Z4691 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5688,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2420,Z7022,Z2420,Z2420⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3689,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z956,(R (R Z5012 u106 106) u107 107),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6146,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,(R Z7343 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z3881,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z6521,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2885 56),Z7559,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z599,(R Z4387 u107 107),Z599,Z599⟩,⟨(R Z1470 u30 30),Z5590,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2253 44),Z6926,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3203 126),(R Z7766 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4788 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R (R Z5754 u106 106) u107 107),Z1651,Z1651⟩,⟨(R Z2452 u107 107),Z7055,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,(R Z4843 u114 114),Z795,Z795⟩,⟨(R u65 Z1701 65),(R (R Z5805 u107 107) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2506 u108 108),(R Z7135 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z292,Z3754,Z292,Z292⟩,⟨(R u117 Z1058 117),(R (R Z5206 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,Z6273,Z1893,Z1893⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7400,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z440,(R (R Z4059 u26 26) u90 90),Z440,Z440⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2030,Z6641,Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z7613,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4551,Z653,Z653⟩,⟨Z1553,(R Z5632 u114 114),Z1553,Z1553⟩,⟨(R Z2320 u46 46),Z6970,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4883 u114 114),Z811,Z811⟩,⟨(R (R Z1762 u106 106) u114 114),Z5846,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2619,Z7227,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3818,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1105,(R Z5270 u106 106),Z1105,Z1105⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7460,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4223,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R u91 Z1369 91),(R (R Z5396 u26 26) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2080 u120 120),Z6887,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3019 57),(R Z7694 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z693,(R (R Z4600 u107 107) u114 114),Z693,Z693⟩,⟨Z1589,(R Z5670 u106 106),Z1589,Z1589⟩,⟨(R u126 Z2388 126),(R Z6996 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z876 20),(R (R Z4945 u26 26) u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1817 u107 107),Z6098,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2649,Z7314,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1127,(R (R Z5332 u26 26) u90 90),Z1127,Z1127⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,⟨(R u117 Z2862 117),Z7515,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4286 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),Z5530,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2198 44),(R Z6907 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3119,(R Z7743 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z720 7),Z4744,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,(R Z5696 u114 114),Z1634,Z1634⟩,⟨Z2426,Z7028,Z2426,Z2426⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z971 20),(R Z5022 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u44 Z1835 44),Z6163,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,(R Z7355 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z370 71),Z3885,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z6530,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7578 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z625,Z4427,Z625,Z625⟩,⟨Z1484,Z5601,Z1484,Z1484⟩,⟨(R u44 Z2257 44),Z6931,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3207 126),Z7801,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z762,(R (R Z4792 u26 26) u90 90),Z762,Z762⟩,⟨Z1655,(R Z5763 u106 106),Z1655,Z1655⟩,⟨(R u44 Z2461 44),Z7068,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,(R Z4853 u114 114),Z799,Z799⟩,⟨Z1724,(R Z5816 u107 107),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7179,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z296,Z3763,Z296,Z296⟩,⟨Z1070,Z5239,Z1070,Z1070⟩,⟨(R u117 Z1900 117),Z6307,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),(R Z7413 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4082 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5380 u26 26) u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z6653,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2956 121),Z7631,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4559 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),(R Z5653 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2330,Z6975,Z2330,Z2330⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3611,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z828 1),Z4896,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1787 u3 3),Z5887,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2630,Z7246,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,Z5285,Z1112,Z1112⟩,⟨(R Z1949 u46 46),Z6394,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2792 62),Z7490,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z4259 u26 26) u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1375 91),(R (R Z5402 u26 26) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z7703,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z700,Z4623,Z700,Z700⟩,⟨Z1594,(R (R Z5674 u107 107) u114 114),Z1594,Z1594⟩,⟨Z2402,Z7002,Z2402,Z2402⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4951 u26 26) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u4 Z1822 4),Z6114,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2656,Z7332,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1971,(R Z6493 u28 28),Z1971,Z1971⟩,⟨(R u117 Z2866 117),Z7520,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z573,(R (R Z4295 u26 26) u90 90),Z573,Z573⟩,⟨(R u91 Z1427 91),(R (R Z5545 u106 106) u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2245 44),Z6916,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4774 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5715 u106 106),Z1640,Z1640⟩,⟨Z2435,Z7036,Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨Z267,Z3725,Z267,Z267⟩,⟨(R u20 (R u4 Z982 4) 20),Z5031,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1845,Z6182,Z1845,Z1845⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7360 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3983,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z6557 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2936 57),Z7582,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z631,Z4443,Z631,Z631⟩,⟨(R Z1495 u125 125),(R (R Z5611 u106 106) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2261 44),Z6940,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3211,Z7817,Z3211,Z3211⟩⟩,⟨⟨Z774,(R (R Z4798 u26 26) u90 90),Z774,Z774⟩,⟨Z1659,(R (R Z5777 u106 106) u114 114),Z1659,Z1659⟩,⟨Z2482,Z7073,Z2482,Z2482⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z803,(R Z4866 u106 106),Z803,Z803⟩,⟨Z1735,(R Z5826 u114 114),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7199,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z6329,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z7431,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2061,Z6677,Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z7646 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z682,(R (R Z4568 u106 106) u114 114),Z682,Z682⟩,⟨(R u91 Z1580 91),Z5658,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z4930,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u3 3),Z6031,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2640,(R Z7256 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3832,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,(R Z5298 u114 114),Z1116,Z1116⟩,⟨Z1953,(R Z6409 u28 28),Z1953,Z1953⟩,⟨Z2825,Z7496,Z2825,Z2825⟩⟩,⟨⟨(R Z541 u107 107),(R (R (R Z4274 u26 26) u90 90) u106 106),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1379 91),(R (R Z5410 u26 26) u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7717,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z704,Z4666,Z704,Z704⟩,⟨Z1603,(R Z5681 u114 114),Z1603,Z1603⟩,⟨Z2411,Z7016,Z2411,Z2411⟩,Z3359⟩⟩,⟨⟨⟨Z194,Z3671,Z194,Z194⟩,⟨Z917,(R Z4993 u107 107),Z917,Z917⟩,⟨(R u44 Z1826 44),(R Z6130 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2661,Z7337,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,Z6502,Z1975,Z1975⟩,⟨(R u56 Z2879 56),(R Z7530 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R (R Z4311 u26 26) u90 90),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨Z1447,(R Z5566 u114 114),Z1447,Z1447⟩,⟨(R u44 Z2249 44),Z6921,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7758 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4782,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,(R Z5741 u114 114),Z1644,Z1644⟩,⟨(R Z2448 u107 107),Z7042,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3422⟩⟩,⟨⟨⟨Z284,Z3733,Z284,Z284⟩,⟨Z1023,(R (R Z5195 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1865 u108 108),Z6206,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2683 56),Z7375,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4010 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1183 20),(R (R (R Z5364 u26 26) u90 90) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2013 71),Z6582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z641,Z4484,Z641,Z641⟩,⟨(R Z1499 u125 125),(R Z5617 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2266 44),Z6948,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R Z3234 u64 64),Z7846,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z782,(R Z4828 u106 106),Z782,Z782⟩,⟨(R u1 Z1674 1),(R (R Z5790 u107 107) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2490,Z7082,Z2490,Z2490⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34472 ok34472)
