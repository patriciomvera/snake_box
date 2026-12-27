import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s36910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 864779649745649808) (lf 1035953265466703883) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 8634058111277509328950) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407546245323) (lf 7969714097152671875092) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1138699) (lf 3489988619) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 1053936877918584872) (lf 102816082665643) (lf 102816082665643)) (node (lf 927851487757353094) (lf 1026940575230492762) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712130743) (lf 6493992592248802672672) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 5771788299) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 981879282806980652) (lf 16040583343) (lf 16040583343)) (node (lf 14564237461) (lf 891800695404544032) (lf 14564237461) (lf 14564237461)) (node (lf 3211535) (lf 8781541985277836836906) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 1116994971498381370) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526455) (lf 112163071459380) (lf 12953526455) (lf 12953526455)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (lf 3391803))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 85765396955164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7121298999747529801888) (lf 1053952276450590778) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676909) (lf 7969714098252183502870) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 119852807553035) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 112162400288808) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 1117018065604640868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007707) (lf 7969849211738563002400) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 837769590141796363) (lf 1237015) (lf 1237015)) (node (lf 105564995944592) (lf 8043645201829859950636) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151126) (lf 882802292242808880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 909831590682116158) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 1116998268757737483) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 125358016593972) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108474179749) (lf 7969885227341442498568) (lf 128108474179749) (lf 128108474179749)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 9060122635) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1053928081825628188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 112163609378880) (lf 13624729795) (lf 13624729795)) (node (lf 24696963120) (lf 855785094336987158) (lf 24696963120) (lf 24696963120))) (node (node (lf 1302673) (lf 837764097751072812) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 1026926274868150312) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 8634112174264247173210) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753999085790) (lf 7231916400593078714404) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 12416458903) (lf 1035927976698888203) (lf 12416458903) (lf 12416458903)) (node (lf 1387172460461703204) (lf 981879282807259180) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 5460866824533992112136) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 2214846487) (lf 136352864600075) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1117019159478976564) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 7305577262904345001996) (lf 128108608643239) (lf 128108608643239)) (lf 3490135))) (node (node (node (lf 73735) (lf 112160655245323) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 1117004868243882012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495621) (lf 8634058116775067467840) (lf 13490495621) (lf 13490495621)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 125351037157416) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 101165002874900) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 7969786164642314584102) (lf 3482023) (lf 3482023))) (node (node (lf 972865490509791368) (lf 112162669420602) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015777091751) (lf 112162400288820) (lf 105015777091751) (lf 105015777091751)) (node (lf 778329) (lf 6493929528659879837704) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 14966579355) (lf 128649974693899) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 981894682144096310) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904835916005) (lf 7453178237092054122508) (lf 136904835916005) (lf 136904835916005)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1117018060974129252) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 9150611981338590085174) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962027) (lf 828759098391920660) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 102263641554984) (lf 614411) (lf 614411)) (node (lf 129205167038635) (lf 105557411659816) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035941177349128326) (lf 1053967670552903780) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2039929) (lf 6494001599448057430048) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 119852807651339) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 900819992575393836) (lf 35737416605737) (lf 35737416605737)) (node (lf 14094467220) (lf 792723702625468452) (lf 14094467220) (lf 14094467220)) (node (lf 3326223) (lf 891813893100847152) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 112163072041024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136352328261814) (lf 1035933474257109044) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442787) (lf 6494019600652427411464) (lf 15772442787) (lf 15772442787)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1116978477548240924) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933327044768) (lf 1053954475473846330) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960551) (lf 6494001593950499291158) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552966797) (lf 126452897726504) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 1035927976698888232) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 1026940568519524438) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 8191327234213792120864) (lf 2105533) (lf 2105533))) (node (node (lf 10256777031044682629126) (lf 109963377696822) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 112163609215020) (lf 3557187603) (lf 3557187603)) (node (lf 189124053770326) (lf 108864000188486) (lf 189124053770326) (lf 189124053770326)) (node (lf 3293467) (lf 127556637884486) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 13422911574) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 119852807929908) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1044961022799544484) (lf 8781623031379431981064) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 9150404801462079504412) (lf 56628003282983) (lf 56628003282983)) (node (lf 15235375299) (lf 1035937878343729216) (lf 15235375299) (lf 15235375299)) (node (lf 974931) (lf 7305766419586253045782) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 109962706608172) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 13422477352) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 9150621013826612281444) (lf 130305886871749) (lf 130305886871749)) (node (lf 135255903944894) (lf 1044931881579446308) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14564139159) (lf 1053942375476805643) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 1116987273641639980) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 7969624018563054534664) (lf 122060489244874) (lf 122060489244874)) (lf 3260711)) (node (node (lf 4228112411) (lf 126457528238091) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 8043618185729653817398) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805324288199) (lf 1044916486805815308) (lf 135805324288199) (lf 135805324288199)) (lf 3440987))) (node (node (node (lf 1122439) (lf 981870486713761803) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 8634103132980131954716) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311429) (lf 9150620994035402981440) (lf 125907840311429) (lf 125907840311429)) (node (lf 991349) (lf 7453250302382673575962) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 102263641554996) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 101165137092630) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 972878685320413320) (lf 981886979388424203) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 135802102669463) (lf 1035927976698888244) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520355442720) (lf 6272586614173472079880) (lf 193520355442720) (lf 193520355442720)) (lf 3522861)) (node (node (lf 8191210140627843104918) (lf 1026940570868416602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 1117002670965456950) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117020816129425608) (lf 828755799320117260) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1053968765970890854) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 900825491073138746) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071986469458690218) (lf 8191327227616722354196) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1663115) (lf 105557411561483) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 119852807651368) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107668906183) (lf 125358016594006) (lf 128107668906183) (lf 128107668906183)) (node (lf 206716307144792) (lf 8191102054232423186464) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1243008891726479364) (lf 126450682724363) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11215908654132681343016) (lf 8633895976193365557292) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232775720983) (lf 101166210785318) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 127555698294832) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 13422477364) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603345245797105732) (lf 7305703361494888349704) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 837755296490618908) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 1116994970223034426) (lf 5033730115) (lf 5033730115)) (node (lf 16040943847) (lf 8191102048734865047574) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980775231620) (lf 128652189450280) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 112162668757032) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175328519691862294538) (lf 1035953265466703958) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17249001663) (lf 828753601907441700) (lf 17249001663) (lf 17249001663))) (node (node (lf 12282159251) (lf 100064886964278) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 1035937877001551916) (lf 12550856883) (lf 12550856883)) (node (lf 16711885001) (lf 130854232744046) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 1071975470918910040) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 119860190339162) (lf 103914386137229) (lf 103914386137229)) (node (lf 855786745484361882) (lf 136347495612468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808365639) (lf 5903624713299868942348) (lf 61029808365639) (lf 61029808365639)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 85771235524636) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 109961632464924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495683) (lf 1053954475876499520) (lf 13490495683) (lf 13490495683)) (node (lf 1007667) (lf 6125057707475405668378) (lf 1007667) (lf 1007667))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 128656283090984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 720650715424620552) (lf 129756131049668) (lf 129756131049668)) (node (lf 3162371) (lf 1071957877390688292) (lf 3162371) (lf 3162371))) (node (node (lf 12416360585) (lf 1116992772475125814) (lf 12416360585) (lf 12416360585)) (node (lf 11437260579116744491030) (lf 9150566939844758159404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999919527894007962) (lf 6124985639985762959368) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424553)) (node (node (lf 6375858207) (lf 136353133191288) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 900825490804703286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526567) (lf 6272568601973985820684) (lf 131407143526567) (lf 131407143526567)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1035913683047514123) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508196) (lf 819749693805658152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 56630687883331) (lf 126457529040998) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147495) (lf 909828290133966874) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 105557411659787) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 1117018059967332392) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 765696606900404250) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 1026922978950807610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 112162668757044) (lf 135802505322663) (lf 135802505322663)) (node (lf 6778806307) (lf 828750301493461000) (lf 6778806307) (lf 6778806307)) (lf 3391797)) (node (node (lf 1297071879269629980) (lf 1035947767908483083) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819325087) (lf 1117004869988712502) (lf 12819325087) (lf 12819325087)) (node (lf 136355080077512) (lf 1044931879968833548) (lf 136355080077512) (lf 136355080077512)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1117021359509012586) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 109963645730874) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906726117) (lf 828747003898052630) (lf 15906726117) (lf 15906726117))) (node (node (lf 1206988890263601156) (lf 9060401192) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8633913990596238000266) (lf 136347495333928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 1026940575498928218) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153058410315186360) (lf 882806692772347936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312389) (lf 136348502523956) (lf 10537312389) (lf 10537312389)) (node (lf 105564995961004) (lf 8412553061706957799468) (lf 105564995961004) (lf 105564995961004)) (node (lf 47834326425623) (lf 101166479269930) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227927) (lf 7969903263730184568880) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1035933476472012864) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 128656283090996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474425541) (lf 1044931879700398088) (lf 128108474425541) (lf 128108474425541)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 85767678754844) (lf 94569074278532) (lf 94569074278532)) (node (lf 13356277955) (lf 8634103149472806371386) (lf 13356277955) (lf 13356277955)) (node (lf 16040911055) (lf 828759098526138390) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 94561490010123) (lf 385055) (lf 385055)) (node (lf 130304007577771) (lf 1035930175722176552) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314784459) (lf 1117021358502264918) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577847519) (lf 6494019616045590200356) (lf 16577847519) (lf 16577847519))) (node (node (lf 10134659209) (lf 1026920779659116598) (lf 10134659209) (lf 10134659209)) (node (lf 12550824083) (lf 981896880496263212) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002698) (lf 127557845344344) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490079) (lf 1044953873557159998) (lf 3490079) (lf 3490079))) (node (node (lf 846763051944411276) (lf 126457259802635) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 1117012562409111604) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 6493920523659648335884) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360931) (lf 1053952274437324828) (lf 100617059360931) (lf 100617059360931)) (node (lf 15369543875) (lf 1035933474257289280) (lf 15369543875) (lf 15369543875)) (node (lf 111830139851395718072385586) (lf 6272640667264605274138) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 125358016593960) (lf 1433647) (lf 1433647)) (node (lf 129756131000460) (lf 666609718516678668) (lf 129756131000460) (lf 129756131000460)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 14563942537) (lf 109963645501451) (lf 14563942537) (lf 14563942537)) (node (lf 11437512784544503480342) (lf 9150638997438796218412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1576312102422495262) (lf 8191020976244990836744) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3195179)) (node (node (lf 12819112095) (lf 125353654517846) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 8633941017687197483062) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870068535266394310) (lf 6125012663782550487052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145))) (node (node (node (lf 1188972292462395396) (lf 1116978477548142603) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90067113590792198824411146) (lf 112161729118248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736550504384708614) (lf 125357748158550) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798647) (lf 8191264180520473935898) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 13691314228) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 864785690750517292) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 738678308073668640) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 1053944576446644282) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 1035930175722176564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 10805813393) (lf 1117012563415990362) (lf 10805813393) (lf 10805813393)) (node (lf 1581121) (lf 1053942375477067830) (lf 1581121) (lf 1581121)) (node (lf 13355992209000575549514) (lf 8191264172823892541452) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1035953267949748324) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 9150566945342316298294) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407546245291) (lf 6493992585651732906004) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 106507) (lf 9328558120) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 1116987273641295912) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486430125394151096454) (lf 1035947774485250138) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023655) (lf 828752502127362080) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 9328836660) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1026915279751774252) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 972865488697360416) (lf 14497235140) (lf 14497235140)) (node (lf 3244303) (lf 1044953872214982698) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 109964048785472) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 105558888153140) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363)) (lf 3440955))) (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 837755296490520604) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 1117002671233892410) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906480301) (lf 6125057705276382412822) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 125353386082344) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 100061329932328) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1053968770332967014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1007675) (lf 8191210140623480274976) (lf 1007675) (lf 1007675))) (node (node (lf 47830836371475) (lf 837769595577647158) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 891809491497566256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195163) (lf 972881985465417790) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 13691846791) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 126457528238132) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307497435301) (lf 8191246156226359771144) (lf 130307497435301) (lf 130307497435301)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 102263641554955) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161600707) (lf 109964048384064) (lf 14161600707) (lf 14161600707)) (node (lf 958547) (lf 891813891356016662) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 837764092583575563) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 1053947873035026472) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 9150621008329054142554) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140753999085758) (lf 7305703376888051138596) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 14563942551) (lf 1035927979182309430) (lf 14563942551) (lf 14563942551)) (node (lf 1387172460461703188) (lf 1026915279752052780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 5534653800828964536328) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 4228128799) (lf 136352864755832) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1117021358502264884) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726957799) (lf 7453151215494289850380) (lf 135805726957799) (lf 135805726957799)) (lf 3277145))) (node (node (node (lf 188423) (lf 85770967367708) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 1035913683047989276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907571875973) (lf 9150566950839874437184) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859763) (lf 828755800259641370) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 100064618266676) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 126450683002920) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 720658412006014998) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 1044931881713664038) (lf 3547567) (lf 3547567))) (node (node (lf 972878685320429716) (lf 102263641784378) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091735) (lf 100061329932340) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071201) (lf 7305586267904576503816) (lf 6376071201) (lf 6376071201)) (lf 3440941)) (node (node (lf 12819095703) (lf 128652189450326) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1026930678417883190) (lf 12953575607) (lf 12953575607)) (node (lf 128108608659657) (lf 6272631652368769122316) (lf 128108608659657) (lf 128108608659657)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 1117018059967332363) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 8634112154473037873206) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411765419) (lf 7969786154746709934100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 102258474024971) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 13422198824) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125765) (lf 1117018065336205412) (lf 119310502125765) (lf 119310502125765)) (node (lf 1693419988264583256) (lf 828753601639006240) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 125353386082356) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703017) (lf 819749695953223724) (lf 3288703017) (lf 3288703017)) (node (lf 14497120404) (lf 127554355683364) (lf 14497120404) (lf 14497120404)) (node (lf 3178773) (lf 909828291610361904) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263818) (lf 112163071459339) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1053947873035026484) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 8191120055436793167880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162431))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 774704901304713244) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602263833815416992) (lf 1117004870257147962) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960495) (lf 828753600967917590) (lf 7449960495) (lf 7449960495))) (node (node (lf 6346382602072256233604) (lf 126450682626059) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1053942375476805672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1486237360089219082) (lf 1035947767908483158) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 1941693) (lf 1044953871543894048) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238822162438) (lf 112162400952374) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 109962706206764) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 118759604838488) (lf 16711885001) (lf 16711885001)) (node (lf 3326235) (lf 127556906319946) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186389) (lf 119860189937671) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 125351037157428) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1062975421309026468) (lf 8781650052977196253192) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 774704907143184412) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 900822190524940316) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 1053952276853243968) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 7305793441184017317910) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 109962705862667) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 119860189937704) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9150639028225121796196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105593) (lf 891813892295540772) (lf 2105593) (lf 2105593))) (node (node (lf 10805747849) (lf 1053942377691824182) (lf 10805747849) (lf 10805747849)) (node (lf 34638307680295) (lf 8412697176895033917484) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489244826) (lf 8190984947447971807240) (lf 122060489244826) (lf 122060489244826)) (lf 3309863)) (node (node (lf 6375596059) (lf 128656551526411) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 8412553067204515938358) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805324288167) (lf 8781316788803793485836) (lf 135805324288167) (lf 135805324288167)) (lf 3490139))) (node (node (node (lf 1237127) (lf 1026906483658555403) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 9150611967044938924060) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369543813) (lf 13691846742) (lf 15369543813) (lf 15369543813)) (node (lf 958565) (lf 8191120065332397817882) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 102258474123275) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 1053962166686400552) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 855766400827375638) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1053942375476805684) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 6051252706886319079432) (lf 1859683) (lf 1859683)) (lf 3178801)) (node (node (lf 1318945) (lf 1026940568519524363) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 112162400550966) (lf 105015911309471) (lf 105015911309471)) (node (lf 136355080093924) (lf 7453250294686092181516) (lf 136355080093924) (lf 136355080093924)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3473779) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744801) (lf 8043645209526441345082) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071986469458493610) (lf 1044953870738587668) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155085) (lf 13422878760) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 125351036878888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125705) (lf 126457528238166) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905775456441) (lf 7969786161343779700768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243022085866012676) (lf 126453166161972) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106114751783085) (lf 9150404810258172526636) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 101166210834470) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 1044939578966261808) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909034) (lf 119860189937716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1603345245797105700) (lf 7453277314084833198088) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 864776894657495068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 8412697184591615311930) (lf 5033746499) (lf 5033746499)) (node (lf 131407411994831) (lf 1044926383081701398) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253963) (lf 136348502523944) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 102260353220648) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 1053967664244621398) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248936159) (lf 7305658340891777351716) (lf 17248936159) (lf 17248936159))) (node (node (lf 100615985488019) (lf 981884783385329718) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 1053952275511066668) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 127556100513854) (lf 1794139) (lf 1794139)) (node (lf 3473693) (lf 127558248497246) (lf 3473693) (lf 3473693))) (node (node (lf 720662262378037388) (lf 125357748445284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559227) (lf 1026940568519524404) (lf 12953559227) (lf 12953559227)) (node (lf 56631493189671) (lf 6051198665889813790732) (lf 56631493189671) (lf 56631493189671)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 981894680399265820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571876035) (lf 1117004870659801152) (lf 125907571876035) (lf 125907571876035)) (node (lf 811091) (lf 6272631660065350516762) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 94567328825388) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 136352864600104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 792708309462679560) (lf 112713499443340) (lf 112713499443340)) (node (lf 3187075) (lf 7969849213937586257956) (lf 3187075) (lf 3187075))) (node (node (lf 14563844233) (lf 864793387331960843) (lf 14563844233) (lf 14563844233)) (node (lf 11437512784544503578662) (lf 8634103141776224976940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 6272559592575707807752) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 86441664369572614550798358) (lf 119856096297046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11732417495893935570974) (lf 918839889314185270) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 135805726941383) (lf 7305586270103599759372) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 1188972292462395396) (lf 1053928081825431563) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1333091880732491784) (lf 837764092583575592) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1468220762288046086) (lf 128656552296554) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8121147479) (lf 127555698114586) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 13422878772) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1117019159478976552) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 101165405528090) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 127555698212902) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1035930177937129530) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 102260353220660) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 8191075019440519381000) (lf 7181492323) (lf 7181492323)) (lf 3424565)) (node (node (lf 10805829789) (lf 1053962166686400523) (lf 10805829789) (lf 10805829789)) (node (lf 12819292335) (lf 981884780365398070) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 909828289194442764) (lf 1925227) (lf 1925227)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1117021358502264843) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 981894682412531770) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726093) (lf 6051252714582900473878) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321394720901) (lf 5771689995) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 837769590141796392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595131529) (lf 1053962173263200346) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153058410315055288) (lf 891813892027105312) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286293) (lf 136347495333899) (lf 1286293) (lf 1286293)) (node (lf 97318457409680) (lf 8633913990591875072044) (lf 97318457409680) (lf 97318457409680)) (node (lf 65427317907527) (lf 909820591472197674) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 1035933474257109003) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 136352864600116) (lf 105016045559979) (lf 105016045559979)) (node (lf 130307497681093) (lf 8781442887394336833544) (lf 130307497681093) (lf 130307497681093)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 981870486713958428) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624713411) (lf 9150611983537613340730) (lf 13624713411) (lf 13624713411)) (node (lf 16040911023) (lf 7231916392896497319958) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997190170820614) (lf 819749699241558060) (lf 1215997190170820614) (lf 1215997190170820614)) (node (lf 103915460059301) (lf 1053944574500093992) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 8486529214475047567450) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577847487) (lf 7453250307880231714852) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416376981) (lf 1026920777309929483) (lf 12416376981) (lf 12416376981)) (node (lf 837769598262853778) (lf 1026932876770050092) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844703002650) (lf 127558247997534) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 1044957173836922968) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413179532) (lf 128656283328618) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559197) (lf 1053967664244621364) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012120989734) (lf 828743704692031500) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 109961632866332) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427555) (lf 1117002669220626460) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758963909) (lf 1116998268757917760) (lf 13758963909) (lf 13758963909)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1035922479140667403) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 128656551526440) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 666609718919331852) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 14564139169) (lf 109963646165050) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091763) (lf 837769590141796404) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070927) (lf 8781316786604770230280) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 14966595743) (lf 126452897726550) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 9150449851752004452406) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394278) (lf 6272586616372495335436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795))) (node (node (node (lf 145138219294726) (lf 1116978478823964700) (lf 145138219294726) (lf 145138219294726)) (node (lf 90068884478223274941366282) (lf 94563771711528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113812943986883) (lf 126457259802710) (lf 113812943986883) (lf 113812943986883)) (node (lf 7986667575) (lf 1044946174559731738) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 13690634251) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 109962705928236) (lf 16040452267) (lf 16040452267)) (node (lf 14564352197) (lf 747685507328426016) (lf 14564352197) (lf 14564352197)) (node (lf 3293453) (lf 7453277332776530870314) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 1053944574500093963) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 1053944574500094004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 1044925282630533128) (lf 15772459235) (lf 15772459235)) (lf 3424567)) (node (node (lf 12953329821) (lf 1117012562409111563) (lf 12953329821) (lf 12953329821)) (node (lf 35738356162593) (lf 1116992771199778870) (lf 35738356162593) (lf 35738356162593)) (node (lf 13355992209000575549482) (lf 1044953870201716748) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1053967666190827620) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 8486529194683838267446) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307900137643) (lf 828753600833699860) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 221195) (lf 100064618266664) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 100059182432296) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035937878814244998) (lf 1053962172994764890) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023607) (lf 7969732118148251156512) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 119852807651335) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 1035922479140732972) (lf 26941189365801) (lf 26941189365801)) (node (lf 14497235092) (lf 127554087247904) (lf 14497235092) (lf 14497235092)) (node (lf 3260687) (lf 855785096081817648) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 109964048203787) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 981890277923356724) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331)) (lf 3473723))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 109961632088092) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545760) (lf 981896881435787322) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1067481769849749676) (lf 6493992586751244533782) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093893) (lf 125351036780555) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 981884780365135912) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 1117019165116268646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 25502367860) (lf 7969885240535582031904) (lf 25502367860) (lf 25502367860))) (node (node (lf 47832447049751) (lf 864791193073483830) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 8633941012189639344172) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 972874284790382640) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 127556101013566) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 13691846795) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 128656551526452) (lf 105015911211163) (lf 105015911211163)) (node (lf 1062977070778040516) (lf 8781541966586139164680) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 13422878731) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 900819991501651996) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 981894682815184960) (lf 15235342531) (lf 15235342531)) (node (lf 1007735) (lf 972878684648833046) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 837764098019508268) (lf 1695889) (lf 1695889)) (node (lf 130304007577765) (lf 1116998268757737512) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 9150639022727563657306) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753998954686) (lf 7453277329477995986980) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12416376969) (lf 1053942375476805639) (lf 12416376969) (lf 12416376969)) (node (lf 11363716796102272647188) (lf 1035922479141011500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 6375612447) (lf 13691347030) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244527) (lf 900822192269770806) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777095) (lf 7969660049559096819724) (lf 131407277777095) (lf 131407277777095)) (lf 3359067))) (node (node (node (lf 319495) (lf 85767678558219) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 1116978477548617756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15369609413) (lf 8634103152771341254720) (lf 15369609413) (lf 15369609413)) (node (lf 1728691) (lf 7010528444612839030810) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 100059182432267) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 136347495612456) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 747680009770287126) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 8781442903887011250214) (lf 3383707) (lf 3383707))) (node (node (lf 972878684649324680) (lf 102260353220619) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 778273) (lf 7969669054559328321544) (lf 778273) (lf 778273)) (lf 3457325)) (node (node (lf 14966579351) (lf 136348502523990) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1035937877672640566) (lf 12953575599) (lf 12953575599)) (node (lf 136904835915977) (lf 1044925282898968588) (lf 136904835915977) (lf 136904835915977)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744825) (lf 9150620988537844842550) (lf 141300197744825) (lf 141300197744825)) (node (lf 129207851638955) (lf 1044931880505704468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 102263909990440) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 13690634280) (lf 129204361715875) (lf 129204361715875)) (node (lf 128106595147973) (lf 1117019164847833190) (lf 128106595147973) (lf 128106595147973)) (node (lf 206716307161204) (lf 7305658338692754096160) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004465157) (lf 125351036878859) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362477613) (lf 8043600165833586163756) (lf 4362477613) (lf 4362477613)) (node (lf 48934106587207) (lf 792724801734443046) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 105562176667712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576115755) (lf 1116998268757737524) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876069) (lf 8781415865796572561416) (lf 1876069) (lf 1876069)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 8412490002516081475612) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 981886979388653626) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 7305658333195195957270) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 126453166161960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 1116992771199516712) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1486246156182241290) (lf 1053962166686400598) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17181802684) (lf 1044957170078826528) (lf 17181802684) (lf 17181802684))) (node (node (lf 10256777044239291965446) (lf 100064618528822) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691405347) (lf 981894681473007660) (lf 3691405347) (lf 3691405347)) (node (lf 1777865) (lf 122058139721822) (lf 1777865) (lf 1777865)) (node (lf 3375389) (lf 999917876880851032) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186381) (lf 119860190306394) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 126450683002932) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1062977070777794724) (lf 5534689831825006821388) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 85770967089180) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 9150422815860589019164) (lf 56628540203047) (lf 56628540203047)) (node (lf 178125514752004) (lf 1117002671636545600) (lf 178125514752004) (lf 178125514752004)) (node (lf 1007715) (lf 6272613645666841002010) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 109962706640940) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 125357748158504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 9150639029324633423974) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105537) (lf 999900283352629284) (lf 2105537) (lf 2105537))) (node (node (lf 12416458901) (lf 1116992772206690358) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 8486484153190006341676) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 8781280757807751200776) (lf 122060489179290) (lf 122060489179290)) (lf 3326247)) (node (node (lf 4228112407) (lf 136353133158520) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 8633913996089433210934) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 5682272791614206427148) (lf 128108608413863) (lf 128108608413863)) (lf 3539291))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 119860459274330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958517) (lf 8781415875692177211418) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 102263909990452) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 127553416159254) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 1026922978682372154) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 1116992771199516724) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 6125039683181291503624) (lf 6913040483) (lf 6913040483)) (lf 3309873)) (node (node (lf 4362346527) (lf 1026940571136852058) (lf 4362346527) (lf 4362346527)) (node (lf 12819325111) (lf 1026932877441138742) (lf 12819325111) (lf 12819325111)) (node (lf 128108541542600) (lf 1044928581433901068) (lf 128108541542600) (lf 128108541542600)) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 8412580091001303466042) (lf 106115557171377) (lf 106115557171377)) (node (lf 1062978719843958954) (lf 6051225692985136201750) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9887652997285959254020) (lf 13691314216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 126450682724392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 128656551526486) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835801273) (lf 8191147090228696973344) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220755) (lf 128649974415371) (lf 1220755) (lf 1220755)) (node (lf 106114751766673) (lf 900822191598682156) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 999890384593862694) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 981890281211904064) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909018) (lf 125357748158516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604253569890156580) (lf 7969786148149640167432) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 109961632186396) (lf 125905692565667) (lf 125905692565667)) (node (lf 6644359235) (lf 8634058113476532584506) (lf 6644359235) (lf 6644359235)) (node (lf 16040943823) (lf 828755799991205910) (lf 16040943823) (lf 16040943823))) (node (node (lf 385035) (lf 136347495235595) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 981886979388424232) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 1117018059967332438) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248936127) (lf 7969741127546529169444) (lf 17248936127) (lf 17248936127))) (node (node (lf 819742003734659206) (lf 981884780365135883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 1117002670294368300) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 999907976779907142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 130857454469230) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228692) (lf 125357748478052) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107373) (lf 1035947767908483124) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1026930676673052700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758931139) (lf 981890277923536960) (lf 13758931139) (lf 13758931139)) (node (lf 811059) (lf 6493992588950267789338) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 13690912808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756131049612) (lf 101164197568520) (lf 129756131049612) (lf 129756131049612)) (node (lf 3195139) (lf 8191327236412815376420) (lf 3195139) (lf 3195139))) (node (node (lf 14564139157) (lf 109963645501447) (lf 14564139157) (lf 14564139157)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087639) (lf 6493920521460625080328) (lf 6376087639) (lf 6376087639)) (lf 3522857)) (node (node (lf 10805829787) (lf 125353386082390) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 8043645207327418089526) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805726941351) (lf 7453160222693544607756) (lf 135805726941351) (lf 135805726941351)) (lf 3408225))) (node (node (node (lf 145136138895364) (lf 1053928084040663068) (lf 145136138895364) (lf 145136138895364)) (node (lf 1400875) (lf 864785690750451752) (lf 1400875) (lf 1400875)) (node (lf 1468229558381068294) (lf 136353133691000) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8121147447) (lf 7453340374375221149722) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 13422911540) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1117021358502264872) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 909811795379175450) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 1035930175722176523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 981886979388424244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024035) (lf 6493992579054663139336) (lf 6913024035) (lf 6913024035)) (lf 3473717)) (node (node (lf 106113677910173) (lf 1053962168901124186) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 1026920777310191670) (lf 12819292319) (lf 12819292319)) (node (lf 61030076604459) (lf 127555697999884) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1117021359777448042) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695665) (lf 1026930678686318650) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726061) (lf 6125039690877872898070) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 9328836648) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 864791188308672552) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1117012568046501978) (lf 128107668906121) (lf 128107668906121)) (node (lf 1121531562716496056) (lf 909828290536620064) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220741) (lf 136348770959412) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 900825490133614636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 127554758336554) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 1044953872617635888) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 1053947873035026443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 13690912820) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132933) (lf 999900281473581064) (lf 130307766132933) (lf 130307766132933)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 85770966892555) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 1026906483658752028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161584323) (lf 9150620990736868098106) (lf 14161584323) (lf 14161584323)) (node (lf 1076488969238724782) (lf 7969786155846221561878) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187979) (lf 819749693805658123) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 109964048203816) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 8634103167064992415834) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577716415) (lf 1044928583044513828) (lf 16577716415) (lf 16577716415))) (node (node (lf 14563860629) (lf 1026920779927552054) (lf 14563860629) (lf 14563860629)) (node (lf 29140480991253) (lf 1053954474534322220) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696389844702937114) (lf 1071978764957499486) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244321) (lf 1071984269159415896) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 136352864600071) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 1117018059967332404) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777123) (lf 7010429357724455305228) (lf 131407277777123) (lf 131407277777123)) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 109961632899100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 1026932875696308252) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840344261) (lf 8412697187890150195264) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023635) (lf 7453232287984164061210) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 1053936877918584843) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 136353133035560) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 101164466003980) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 14564139145) (lf 112162669387834) (lf 14564139145) (lf 14564139145)) (node (lf 101717107957927) (lf 864791188308672564) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 6124994647185017716744) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 10671579287) (lf 126450683002891) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 112163609296950) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076843046387410583718) (lf 6493947545257412608012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539297))) (node (node (node (lf 13490069641) (lf 94560953106443) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 981879282806915112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007083520195) (lf 128656283091030) (lf 127007083520195) (lf 127007083520195)) (node (lf 2040055) (lf 1044953871141240858) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 13691346996) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 112161729183788) (lf 12819226791) (lf 12819226791)) (node (lf 14564352149) (lf 792721503602212896) (lf 14564352149) (lf 14564352149)) (node (lf 3326221) (lf 1044931881982099498) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 1053944576715079738) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 1116994970222805044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 6494001586253917896712) (lf 15369789635) (lf 15369789635)) (lf 3522871)) (node (node (lf 106113677893777) (lf 1117012563684425818) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 8412697182392592056374) (lf 175926223028272) (lf 175926223028272)) (node (lf 13355992209000575352874) (lf 6493929535256949604372) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1053967664244621323) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 8634103147273783115830) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407411962059) (lf 7453250299084138692628) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 352267) (lf 100059182333963) (lf 352267) (lf 352267)) (node (lf 129204227498147) (lf 102258474123304) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177416278150) (lf 1117012567778066522) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781943) (lf 8191093047033168429088) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 119855827861556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 1116987273641361452) (lf 3288719401) (lf 3288719401)) (node (lf 118761350267028) (lf 792723702222815268) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293455) (lf 882806693846089776) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 112163071459335) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1026926274868150324) (lf 16711688377) (lf 16711688377)) (node (lf 15772442819) (lf 1044926382142177288) (lf 15772442819) (lf 15772442819)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 1026906483658653724) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 1026932877709574202) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 125353654517800) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1026920777309929512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044953874296242312) (lf 1117021364139524202) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2105581) (lf 7969903254934091546656) (lf 2105581) (lf 2105581))) (node (node (lf 10256632915856606773254) (lf 864791188308672523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 9150449846254446313516) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 127555160989744) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 127556503666756) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 13422878806) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 136353133035572) (lf 102816351084699) (lf 102816351084699)) (node (lf 1062977070778040484) (lf 8191327221019652587528) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 85770966990876) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546787) (lf 8633895967397272535068) (lf 30239321546787) (lf 30239321546787)) (node (lf 14161633475) (lf 1026930679088971840) (lf 14161633475) (lf 14161633475)) (node (lf 974947) (lf 127555698081814) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 130304007577741) (lf 13691846696) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 8634112179761805312100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753462083774) (lf 7969786163542802956324) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14563860617) (lf 1053942377423388726) (lf 14563860617) (lf 14563860617)) (node (lf 1387172460461588500) (lf 1053936877918928940) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 2080595991) (lf 125358016593931) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 918836590779252790) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777063) (lf 8191020978444014092300) (lf 131407277777063) (lf 131407277777063)) (lf 3391835))) (node (node (node (lf 581639) (lf 981870489734168604) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 9150566931048665137180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 9150611986836148224064) (lf 13758931077) (lf 13758931077)) (node (lf 135255098540210) (lf 7305676349792728727578) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 792721505079361672) (lf 100064886702132) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 792716006044074006) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429704) (lf 981886982408585274) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 729121) (lf 8781325793804024987656) (lf 729121) (lf 729121)) (lf 3506477)) (node (node (lf 14966841503) (lf 136347495612427) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 1053952276182155318) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899593) (lf 828753600296828940) (lf 136904835899593) (lf 136904835899593)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1053968763756265483) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 9150639002936354357302) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071986469458690250) (lf 127555698065428) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1400971) (lf 105562176487464) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 5771788328) (lf 129205167055019) (lf 129205167055019)) (node (lf 110514274869385) (lf 1117021363871088746) (lf 110514274869385) (lf 110514274869385)) (node (lf 1693419988264583256) (lf 7969741125347505913888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836931262867980292) (lf 126452897726516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477609) (lf 8412535047308448284716) (lf 4362477609) (lf 4362477609)) (node (lf 52232775721031) (lf 792724802137096230) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 999900284157935664) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539877081226) (lf 105558888153099) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 13691846708) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 828759097586614280) (lf 55531981545509) (lf 55531981545509)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 819740897712701468) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1035930175722405946) (lf 4765294659) (lf 4765294659)) (node (lf 1648378493627318318) (lf 7969741119849947774998) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046280383705464964) (lf 128651921014824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 109963645501480) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1486246157188947978) (lf 1117012562409111638) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 17249001711) (lf 6494001601647080685604) (lf 17249001711) (lf 17249001711))) (node (node (lf 84023517546408279781031942) (lf 100061329932299) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 1026930677746794540) (lf 3691405331) (lf 3691405331)) (node (lf 2040025) (lf 15570763899) (lf 2040025) (lf 2040025)) (node (lf 3391773) (lf 127557845844056) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638221) (lf 119860189937675) (lf 103914654638221) (lf 103914654638221)) (node (lf 846779546229620890) (lf 128649974693940) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 85765396856843) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 900825489059872796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1459221259480481796) (lf 1026932878112227392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1007699) (lf 7453205266386399789082) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 112161729118219) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 126457259802664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 675614719150833672) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018049) (lf 127555698196516) (lf 17249018049) (lf 17249018049))) (node (node (lf 14563942549) (lf 1116992771199516683) (lf 14563942549) (lf 14563942549)) (node (lf 65425170161703) (lf 8634058105779951190060) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410617757850) (lf 5534689829625983565832) (lf 120410617757850) (lf 120410617757850)) (lf 3408169)) (node (node (lf 6375596055) (lf 136353133035531) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 9150422830154240180278) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143526599) (lf 6124994649384040972300) (lf 131407143526599) (lf 131407143526599)) (lf 3277151))) (node (node (node (lf 1630343) (lf 1035913685262712860) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 94561490010152) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 125358017413220) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 7453277323980437848090) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 105562176487476) (lf 3422724115) (lf 3422724115)) (node (lf 11879702699) (lf 1053967664244621352) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1071939182941552662) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 1026922976333217803) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 109963645501492) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 6493974564656153624584) (lf 7181475939) (lf 7181475939)) (lf 3375413)) (node (node (lf 4362346525) (lf 1035947770123173978) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 1053954475205410870) (lf 12819325103) (lf 12819325103)) (node (lf 136355080093896) (lf 7453277316283856453644) (lf 136355080093896) (lf 136355080093896)) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 112163609329722) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071985919098699946) (lf 6272586621870053474326) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1206980094170578948) (lf 13690535947) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8633913991695816810634) (lf 128649974415400) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107668906181) (lf 136353133035606) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153058410315186392) (lf 1044931881311010848) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537312403) (lf 136347495333895) (lf 10537312403) (lf 10537312403)) (node (lf 864788446912544912) (lf 8043618180232095678508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470487) (lf 127554489901094) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211543) (lf 7969885249331675054128) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1026926274868150283) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104749883086422042) (lf 126457259802676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1603345245796859940) (lf 8191147077034557440008) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 112160655441948) (lf 125905692565637) (lf 125905692565637)) (node (lf 5570650179) (lf 9150566947541339553850) (lf 5570650179) (lf 5570650179)) (node (lf 16040943791) (lf 7305676347593705472022) (lf 16040943791) (lf 16040943791))) (node (node (lf 385031) (lf 136348770959400) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 1026922976333217832) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 1117019159478976598) (lf 129206375243971) (lf 129206375243971)) (node (lf 17248805055) (lf 1044926384021225508) (lf 17248805055) (lf 17248805055))) (node (node (lf 10805764245) (lf 981884783653765174) (lf 10805764245) (lf 10805764245)) (node (lf 12550824099) (lf 112161729462316) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 127556637384774) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 8191327250706466537534) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228684) (lf 126457260073062) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107357) (lf 1053962166686400564) (lf 12685107357) (lf 12685107357)) (node (lf 65427854647335) (lf 6272559594774731063308) (lf 65427854647335) (lf 65427854647335)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1035937875927810076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 1026926274868330560) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 7453223280784909303834) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 981879286095626284) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 119860458373160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 972852294557827080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3227907) (lf 6494019617145101828134) (lf 3227907) (lf 3227907))) (node (node (lf 12416458889) (lf 109963646132282) (lf 12416458889) (lf 12416458889)) (node (lf 11437512780695877238806) (lf 9150620983040286703660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815)) (lf 3162411)) (node (node (lf 10805829783) (lf 125351037157387) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 8412580088802280210486) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407143297191) (lf 6051225687487578062860) (lf 131407143297191) (lf 131407143297191)) (lf 3440993))) (node (node (node (lf 1188972292462395396) (lf 1116978478555529244) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 58827831877675) (lf 109962705862696) (lf 58827831877675) (lf 58827831877675)) (node (lf 1468229559387742214) (lf 119860189937750) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7986798679) (lf 7969903251635556663322) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 13690634247) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 819749693805723692) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 999883787524096026) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 8191246172719034187814) (lf 3244301) (lf 3244301))) (node (node (lf 87421711769747) (lf 1035930178205564986) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 1026922976333217844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106993846205060452603936802) (lf 828752500516749320) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3522869)) (node (node (lf 12953329823) (lf 1117012562409111559) (lf 12953329823) (lf 12953329823)) (node (lf 7084410014100092207262) (lf 1035927976699150390) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 58830516477995) (lf 7453376395475658784780) (lf 58830516477995) (lf 58830516477995)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 774704900767809564) (lf 15235113123) (lf 15235113123)) (node (lf 141300197630113) (lf 1035937877941076026) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676941) (lf 828750302432985110) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 119855827861544) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 109963377033256) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 1053967670821339236) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007723) (lf 127555698163744) (lf 1007723) (lf 1007723))) (node (node (lf 10537312389) (lf 837769595309211702) (lf 10537312389) (lf 10537312389)) (node (lf 105564995960976) (lf 864785692227010604) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 101166881923120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 1116998269764829248) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399583387) (lf 119860458373172) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307766132901) (lf 127555697967112) (lf 130307766132901) (lf 130307766132901)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1035913683047710748) (lf 125355399856260) (lf 125355399856260)) (node (lf 15235326147) (lf 9150639005135377612858) (lf 15235326147) (lf 15235326147)) (node (lf 909361) (lf 1044931880639922198) (lf 909361) (lf 909361))) (node (node (lf 1187975) (lf 819749699509993516) (lf 1187975) (lf 1187975)) (node (lf 130303739125925) (lf 981890277923356712) (lf 130303739125925) (lf 130303739125925)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040845503) (lf 828759099465662500) (lf 16040845503) (lf 16040845503))) (node (node (lf 10805764233) (lf 1035927978913873974) (lf 10805764233) (lf 10805764233)) (node (lf 1387137825643986964) (lf 1117004869317623852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765696388194831515674) (lf 130857453969518) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277089)) (node (node (lf 2214846491) (lf 136352864723064) (lf 2214846491) (lf 2214846491)) (node (lf 864795044787617948) (lf 1053968763756265524) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 128108608643271) (lf 7231790286609372577804) (lf 128108608643271) (lf 128108608643271)) (lf 3359063))) (node (node (node (lf 1105927) (lf 112160656121884) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 1053954473460580380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369576645) (lf 8486484164185122619456) (lf 15369576645) (lf 15369576645)) (node (lf 2023603) (lf 8191102050933888303130) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1116987273641295883) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 119852807929896) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 127552745070604) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 7453277330577507614758) (lf 3449251) (lf 3449251))) (node (node (lf 828750302433935496) (lf 112162668757003) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957911) (lf 109963377033268) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610177917086) (lf 6272568599774962565128) (lf 122610177917086) (lf 122610177917086)) (lf 3375405)) (node (node (lf 12819095707) (lf 126453166162006) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 109963377295414) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 7010456379322219577356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195235))) (node (node (node (lf 900799099506311300) (lf 9060122664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218878664867) (lf 1026915279751708712) (lf 96218878664867) (lf 96218878664867)) (node (lf 127007486189767) (lf 136352864600150) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 9060401204) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 94563771777068) (lf 16040452263) (lf 16040452263)) (node (lf 14161584277) (lf 101165808181280) (lf 14161584277) (lf 14161584277)) (node (lf 3162383) (lf 127555698245674) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 1116994970222805003) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 109964048203828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 12953329809) (lf 1035953267681312868) (lf 12953329809) (lf 12953329809)) (node (lf 175926223028256) (lf 8486484158687564480566) (lf 175926223028256) (lf 175926223028256)) (node (lf 13355992207350703931434) (lf 7453178241490100633620) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p36910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c40c878c884310a435484208f7b1e4c3de472190521c82859c0eb024d42c616a90af81be0c7a856c381063d42ae1168f58a15304c408350a78eb209f27aec08f1eb914de29b8f608e0b13842ef40bb8e0a02ea83dc49500fd1d0e3a180988e330bd418f47118ff61c42381c0610176018438188190e3241ec09350a587f607c2851c0872075428628d909f8a2a3d8284ec7ab0dcd1b6e03080890db6422284dcfa70bbd4266219907ca0070b8c80147b990561ee237fc08f05de0362261c091098501de03080bb0dfe20a43738077000a4012811c0bb204604a2263c091098d425e03682f101b142460e480852121425606280d70635293e1fd8a4ea1270d3438e509181e60d3481d508f8cf63d82846c0370131422e062831ea11301842198474a10f018423a50858e860252384c7090175420e14e831aa1030184094507f8182034c18d507d8bea12c283dc34904bd41e622b85aaa0ef1bfc05d5005a00a0942814d0770175203e418880f0cb14046030826b007601ca3a5c26d05ba1c76030871d0fa21d2c127800f000a404238ec0610dde1c7481450778e0a1e3e3fd878ea0eb0a7418b4749802a02ec3a486d48ebb1f443ae47a790321e9a839c21105a51ed63c987b48e871d0c05d507180a60af4837c21104711c0638080ba8e1b00e4030819300ea1c34087506d81be0c5a835c73d03e141a6030809500ea419e37586f684f30e3c13c506589d6155429d4ffb80da3fea82ec0d320b9418e0438278a0c309c43a98822a0bf0c24200478190621e023adc7fb0eb54176060831ea0b7039418f46fb8eba1f4437d505985e20c7a82bc81f0f314156178825ea0a71a34828c6a5103a20c4417504f88ca16aa826c7750ea720243a94ffb85e23fea825c7d70ad11f1e41887c68f2b17842d3477f8efe20ec3ca9049861e0ff2372c6e50efd207e410881e8e0f1c1c05d50478cda0c9c1a15045864e0d02386c70d10561ba2821c669064e0e543bf883b10361a3236ec0db0db93ffe06080c71ffd40e633683272071410613d875981761d243ac475790521d5a81fc2090b6a095a81ec8190e8d1cf639e86eb90321baa81dc0630176408c097503986823f4c1ca503790761dfa81ac66d06823fac34646f590561bd27b0c6590d4a3d8440650338e8a40c64158758a0570194815501f837e065405d80970e871bfc41486f28dbb022c02580aa8db71ed405d86dd0e111b4e3a1874b0da61b6c37387b3203d40be38180baa03f407c03b502d817611d438187af90321eba815c20904a140a60398003024d409e81180baa043408405d502590321c62811c71910321c0a810c7051f2e049a3b6c6db0ed9407e00384748e2b20a438a501d80c600ec80dc073200302ec80086e6a0331fec393501789361274281500da01a1d0a80ac1c7024d404e41487428e4720ac39147ab90521eaa3a4c82b0e01062e046818a8e371c6c3fd8748a023049c039900f8e2a403641486e6a01720ac3864243811e090a7c2c0911f09402636d874a8fe720c43f9500781be0c6a802c74b01761b6c383424385f20a5a11dc23b003a090a801c209049d1dae18880bb0ed6400641486fe9fff01440554ffd80da0bf47fdc20f04bd201e32086e18dc2201a7fcc06f087212127fbc01f006208e2416c82d0d491df6071831a831f02340c746e38dc61df27e9cfd30efd3fd610c821b0ccd3fce29585e50d2d0cfe0848223067d3fc604f84d89fdf05b40cd4fed821205827f5c81d0ee320c43b84fe989e23f9e22d85028dbf207c36f879907f93f9618183fc9fc713c42824fe19f1200ca372c6e50f2a0ffa7efc3ff06aa3f763ca877990761de27edc30f1ed93f660f783fe9fab07e47ea4fd783d63f5608d81b48ee71dcc1ff86df0f313f4e41d876e9fa30d0c7c5c6a51f161dca7e7c32504960d4a408c8110cb11f163e2883b0e593f3633e86c29f971f2c3ed87869f9320ec3e24fc78f8a20ec40d4fc58cb21f2441088108f7f20ec3df4fc387560eb419b82949f7b3ef43334fc18e623efe41087729f7b00b4017858a9f77087c17d82949f730be41494fb785ee0a527dac61f08ca13427d9c61b097213423ebc81f10421f5a7d8c6cb0d313ebe1098211075d3eb61d583af011e084417c82948577084415d82929f5713847c04fa987be0eaa7b7c4411edd3e9e04884db0882131a7d2c3b5075d3e8e0608fa1818a157a7cfc1e50abd1e2e414878a9f3b1b347cdc3b90d59120603784809f331ec47cbc7fb0e353e562418f938b7e17243334f91819603440194f8f8cd6165c7c6c6a50fc63e2e41088329f13084c10a86669f0f01bc26d84809f0b13742634f8389ca03627c0c1db0abd3dfe05f80cd04013df633e869a9ef70c7c06982009ef301a4071807e9eef01a424d807e9eeb1064072831c9ee7039420d831e9ee319f434185e89edf024426d84be9edb1a941fe882f10621e5a7b5c6231ed30ef43564f6787761ab27b2c5391ec71a943e28f61907620b27afc6031ebb0bec14b4f5b842e0a4a7acc6690d1a164c7abc81d0fc320c43f04f5585523d4e3528765101220d27a8c6230d593d3e08281888d1f19a433a868e9e9b13cc27a80329e971a8c19583c307253d2610b82f704cd3d1e350855509d614e27a2c52718853d0e2938bde9e830c341544f3f849609c2345c6690d15) (ReplayFast.packedGroup 6 0x187c5078a0122b702240439148a2b31fdc4e4861b0c3e283c500869f0cd6204a8abc81f0fe94556828868aa2a71af41d55151810a020c8a6514f810a020c1db8871229b07bc0ce514ba0ca1f2440f868aa29315bc2ff514780ca1ecc3d79009205e002c12851458116037406c51438676450600d8238a27f10e424584808e7316e43f78738a27b0154056513b871e0f6289cc057047d44de23a909d00f10f4616f83fb07a144d62c0860ea26700f423a9131a13a01d2897c04b015944b60ee80fd030d44ae31184d6a253150c7a74f77809e3dda039c3fb038601ca893c1cd069a049a892c0f703aa068c0c3504385c60824821512380860262875c61921d544860c3818b020a152288fc04d093a01fa85ec58921794476299855e8ba716cc40745cf8b9e174c333511b89e2153a222c4450886199a853c08705ca0e3c85340158e82005220cd00d04a1104620f84190d59101620284110d5944661029011201a093a88bd0b9055143ee07290faa22b1234241511380d6078c06c4415882a1ab2888c037221f01d48338096a21b186c30a510b9fba0ff2884c61b1ecd441e31a86c0a20b15ec2d2510383c60bcc204836307ed440617a831aa1ff0bcc82d50fd8d9a1b0a87dc40f063d43e60f383f6a1ef1024179831e9f07079c7c150f5885e11ca879c61d05a943c607a8134a1df13842444f8386023e0a876c4e1090d43ae2bd8614a1d3138424050e7806e410a872c3270725438e1a483f6a1c30d043b8879707f9437e2468480a1bb171424450db82521c6c12b42c985960b2435650d9a06e20b2206c40d0d59435e018846ca1ab1edc38486e70f6a01e40038472a1a71474097501da03a40ba868c1e70abd42ce85983f6a19f10e424450cd8b5e1222865c38b02e143267c48240a18f1b643b750b386021b0284cc42f08e9424606b83f6a11b187416742d18f3e1a92166c2d10d560b32840c61b0d591f7e7c685948f831f043ef507d81e606fc37b86f30df24094390873f024e05c40f8834907160fe41fb503f807e40fa83dc09506fa1bda83bc6eb00f541a630e82d2a087025437d827aa07f025481cc6f7203b1c3c08850058d4a1e7c1ff443f887e10f43334f9580f2403c80a4f7d8d963df21bec6eb00f10dd61ba865f06f93dee375878c8e0701b4381474381061d0a41dc065200920e633a9042906f01bc7ca46d380ce1b4a41ac1c1203909e604382789067022483e483181124262417c2e9212120ae033903e8e1b03b43864829810641a2410c0e51ef520667a28c4c902b0704859481180de41ea404c1c121011d2e0e0874a8fff020c84647fd8d4640e203cc06100f101d6030807480f7018403d45fd8d3e17f22ffc69f0bfd17ee34f85fa8bf31a7c2fc453d8d4214f229cc6a10a711656335859482e302140b8424f80ca093a04cc083013109ee043827a82e702140b94175810a05d223ac06708e902560418094895b0224256447380ce11ca23cc06708f111de033847684a70194129425780ca095a128c06504a109560328254825f018c097412980c604a2095c063025504b6031812c824f018c09344ab811212aa257c089095d025e0418096868b19b41a243438cda0d0a1a3c66d068d0d06336834084fb021c13e44b1811212c2346c6690d190e4e35183928a7f1a8429f453b8d4214ea1ccc6a307310e5e3518396872b1a8c1ca46918cd21a422cbc66b0b2d164633585908b2719ac2c947fb904220423f6c8210fd91dee410877a8ea320843a847e390421f8a3edc83110291d8641887608e5f20c439746d790321b5a387c8190e1d1ede41490768da320a436847a190521eda3cfc7a10f3d1e263d087888eef1e843bb47698f421da23aac7a10ea91cde3d0873683a71f6c0e947d98fb61f623e5c7db0f951f063ed87c08e6b1f6c39a47f790121fda3f7c8090fdd1f9640487e48db320ec36c47f190761fc23f4c83b0fd11e4e3c987fe8fa71e4c3e947a98f261ea23e8c7d10ff91d063e887408f9f1fec3e747c38ff61f0a39fc7fb0e7d15de41585768dab20ac36a47a590561e92352c8390d49205e41b86a4902b20bc3524813906a1a92406c8330d49196640b86588fbf205432c47399026196236cc80d0cb115de3ef857683a71ce40e940158db2005236bc6d700291b5636a80148da31b4400a407380c201ca862c38f03920b941e8500380ca400a80ac0f300c6405285fc1bf217d41560369054a08b19b482250658d4241927f9c67f1fe53eee0478fba9f6f023c7db4fb9811e3ee215dc08f0575430e02d8f76897f024425f40b1811602c2057c08b015d097e036825e8983024426044c581221312133c06d04cd098e036826284c301b4130426580da099214dc08f05350a4e0478292852b023c14a4297811e0a5a7adc08f1eb50a6604782989ebf023c7af448380de120a09ac06b026902b604580ac8157022c055407f80d201fa7a7c08d1e9d06260468188830f02340c3418d811a0632242c06f0909121e03784869f0f11047c34f79809a3de27a4c06d1e91430630f86ac80e741ac03950bf810a03b40c98170a17b161c01950bb855e42e63ba876590121d92188c2df07f60c4285bc3b91ea11c9e0428726a05340a41ec448980de122285ad0250f191c9e0ba872704f91d6e1da83ac8e4f1d6c39347918fa21e423a3c3d90853)) (q (ReplayFast.packedGroup 6 0x149c1e789e321d627621e7c32b04ee0e4c7318e35079e0f348f3484b8ffa03240458029011a395446b825f109622fc1958675243e02340b68e191cb60d34910484ba452212a3fec3870ffa23b491c923f248a22fa926c34324931ddc413868aa47f48fc181841d08121a8c924524b9caa24da924c66920a61f6c3378803248f190431386c2a48b19d49175243811600640478029047e0b52920c3b9230548fe1dc923d8116023c16982cd0c42485291dc7e50ee948e61c387fd124619d472a896b246f1a848295235864a0d0a6ebc08b011a06e2476c3870ffa375c4768922a45b022c046922b823606e2476c88d0cea23b41149227864a40d26efc6a30cd2239c91392069bb33efc8224dcd9b9a37641a68ddea30b46143525221a4560e524a1c6750ce2250a70acf8b2089375e1c387fd1c2a375c351922102da39549198936a4431a8c91988549ca7186c36686ac9bbb1dc48224dd7853a00640148e53245a377411c8dd69ca7032414e80bd0116023c0468ddb2442394c152831b1cc13776045808d05460a7c6ee52338cea414a918c56f0b2548be35190538cd2414a916c29d240548ae3c19211903e1a3243ad21110e948a60fd811b0365489e045808d244b04240dc47fd9302487c3fe8e1510f605b44fe8e558122023488d4e51811602340db4dd78116023c0468dd71ca60a8472a4e158776022c04681fb036d1ff670a8e51116e247411487fc9c2b39444a880c900520234912825f116e3854114891ca44b0a74910c019005208e2728c9510192006401488e10772488412f88b7123a394411f92238c423e72728c08b011e023416a8621141a08b470ace51069a3852910c3b90116023c45b891d0ffa088c11682d50c42283290fc0c7004e04d290ec6cd0d8916f62de8666a43719b448e4cf18d46023c046839719e24362403c8071025486640987e50b21485e16980c9017a0c7a90ac019005208fa909d1630bf54826904868ca42305b44fa520f8d461f6a1c9c6a30725482e33a920aa41b0b1418d51fb8eee47ea905c3550d1648263718826a40f0c9c7e8499587861b344ca5205806e01d483387fea407032405e831aa4031b8440951ff8d421f6a8fec7e10fb619342c951fb904e1a328fcc2f7042e09828fbd00f024d47d617891eaa3e70154057439384ee20b481b8392a3e3087410f8666a3df199c10f83aea3db021c16d8706a3d7083c13051e980ca08143685115887244528f3c0f32045479617481d1205d478e02880df056e02ba8f0c1df074a061a8efc0e523bb076406c51db81ca47660ed80d8a3af138c24351d585de0c6a8e9c2ef056647461088292a37b07648de51cf83b20bcc20783f6a39b165c8e5cf570d1947262b78594a36f46dc06c808d075d471e33491c5a0a21a3a8e1c30d1ed9470632086e1104546fe898847286b3185c30d84be86a30d4432583588df70a8404a86fb20c546f617983f6a3771f6440b51b9808e04428dbc08f05f203628dac61b0c2146ce07580f31b5d46c636a86e8a047018c81151af80b646b62d0823ea357016c01951a98b06469e3438666a34b0c541dc862301420b4a8d1c2db040e0a7c13d51a181ae0314130801d00fd467e0ee919d81fa04d28c3c4db230d409e0e090270259466e0ef83a505f20fda8ccc3a51f710c8616380df015d0c6619080c30631465e7df8798a32b0f6c19883a8a32702a40dd51918ada164a8c7c0f7030d463622d850aa31719842d2518989e2140a8c3c4410905461639b819ea307188435651818cda204a8bfc3250eee0d0267ac4f10a112856041808722d5283e05481810371280627884650a1127c622f850a93bb204c3fb85fe93931e0c7df904693370a247d249758af6183a4a0c4b90a91236e39a881690e306042a5473393921ccc366899b11b61e1c39a915110e240dc3658a150cd220b404280890d421a8c34f89f112ea283c25c818119e9236e4a088db1401250639989dd103a1fcc3f0881f0d9628544a089f10cd2456c507880d0c9a27247d9844b0b2145f608f8508937315fc2be803291b71ccc366899b13ba2074397915110e21d843538083010e26e44e4845d09b202a446d49dd8e661b2c50a89dd22f319cc8a7c5270d15250639989410aa61b2c50a8669010a02243508f630a7925068bc89f10e661b2c50a914f103a250429389dca29f02143e3906513b925068bc89f122fa1ccc35086cb142a19a4354868f12821a148a7866722fe25d41f686c90752189c3048a0f22c645c28bfc085010e0e5c325868aa29f021404383230662453a8bec7330d421b2c50a8669010a02242748f630a7d45e68bc8a0f09e2152425c89c8a2f713c42a451798e661a7c3658a150cd21b344cd80850112021c40b882d0e6a1fc48a885ff10e219541cb897522ef06048bac4f10a9545ce32e8548a2e3022404385fca2df415c1ff516d8236141246dc8db22d70c341565167876a1ab28b1c7f7102545661448610a29f0e5c4ba4733a2b2459c4cd916312ea1ccc356491182aa06d2455c6a50c8a1a2a399c083010e453c1da873311b624443b282af045222aa8b1d1630d460214043916aa2cf0214043916712ea1a8c488866d22d145ae4889169905a0c9c81b8396a2cf45648b2c3b30d59458e3368910a2c30a241d4515f864e0e5a8aec211052945668ac89c90c36) (q (ReplayFast.packedGroup 6 0x38c619290e09abb14a46ae898311e624a44d98567064a08b41a08e238ee21e5c70ec30f080135769298929049626dc33f924e8f8710bc89945298d12033c05f806f00da01ac03480170046387425285e7047e0c7c71885291aba35f4289926e8a5338c4036806b1d66388c28985290f8648a2759c06d00d609bc01d8e2900ea144c37687c30a5138c6037806d00d23604759826f1db9387606880cd00de01b42b38e1d1dd63bdc9448e8c9c3b0344066806d00d6269c2898e2b1c623874944c55f029a3f8a943c22d1d5d4a16454856d01a203342af84f11fc6140c084844b068648ec2c852538bc2179c9294999a50a092c1878998a50b0c3c49249ff9272092c4ff528391c6092c487528184d209ac6ca527fa32249f691d8340a4f710bc2265279863e3b8293bc31f1b2949d61e0837ea4e71ba43d2844ca4e30e1c936526f861e2632936c52f1ef949ae4ed892d04962262934c6190981499e1348d98a4cb005c011861f0c4609028c9c3bd2325498e0c081b4a4c31dc41a15251a3d249443db525f819e02fc18f525d87be496e1d98426a4b3157c362525780da01ac1f6833106fd4956136826b1d7d494e494824b136d49461e48352a49f01bc036924b8af2177291fc017004608fa91cc06d00d60f8c1ba52298dda1ec42399221800e01d21e8c1c307a1487e16e883aa4371b4c1284fdf838e07247ef51e78cc2199411051bb85360a541989195876a0eaa8a7c2051e570bac1284f05895611343d3c7a70f753b9627184829dbf160430b4ed78b9a47aa71cc6330b02176271ac2f705720c6a70cc4cb087612fa70ac6850d85377e2a1818e8e533fd412f4171871e0a8439481710006003c37d47298e5240643ae86f904f2001404a4cf7876e1ab2678c53502e91bee16d86fa825f071c079812e943b018c0e78706942303740d280aa941b11243334a038a8a3dba4fac2e304ad278e080813493b3036c03f49d388d6015c2d549d1a2de1a424e2c8130fee17e24cac16b072926061d9919492ef01b4130802901b125c640e87e10b2106763e2819c92c31a0c36049518ce21a2a4a5c52b1fcd250e32a8344927b15bc2c849238d0a0f8c90e49138c961a32473c4b909ad23862bc8994918b18a42b985f8911b0ef431180a905a5118e2298463006500663fe8019118a1b3c33e888c918b0f3c3679240916f19b470a488d90da1a6c441c52b0bd900660648019079e0ee43fe80cb0122022c047888d0bd643ac310863d05a60b5418182231105229e76c8eed0bea3bd2441c0c90052097c4418a1712a222dc50e824b0c523bd2441c9430d1a207441187710ea6411447389131e7e220a446c3cf07721ff4048808b011e238444688c521d6187430a88a705a60b54309856b0606088c3138641123a164a462c8ad01960324458863d0c523cd2446c943079e0ee43fe80cb01920244047888d1dfe3cac346881d0fc2231431e8a110bea3cd2462c0910116023c875861d0c2a280c16a856b0446164a446c0c90052097c1e783b90ffa032c462888d124618f2446c0c90052097c462888d1e69248e44680910116023c875861d127a0b4c16a8303044619048c8891d8fc62012446c091011e189c314888d12952386064802904be1ff450b8951116e23161258ef2911b1874309486d8d9e1a6200cc3cf0772022c047801905aa188c4b0401992460244047801912e243ac4be869f10da48cc4c0487b82120d12436c7fd003225c4367886d0bce256a436c67d0d31006600c80290b1a08fa428c44b0a0d0f3e1e7885113021ff44918675243e21b41e0868d0cea19a4047808d103a206c3bc87db0d42194434f8d1919d233cc1a982e30412071c079872690db0f3c3fe8923118a487c06480bd005221b243ac45f094521b6436888c8833106403c486d8616097c18d8e391db60d347824851879e248c3fe86cf10da19f434c885112ee231406580c9017a0244047888d063621d4185824b1dbe43ac76b897d0c7a17d4772487592e2231406480bd003200a4446831b047a0c2c115824b1d5d21462f2895a879f214419583cf0ffa21d44e88091011621ec50e861b09a921ee470921b04ee39544fe86a310260e4c678876507821b340b6887b07761ab4211861f06062474506822f055126562f185a4926f19e42b98f6092630f0436148ed8ada19ac7b048d7812202342a648758cfa1b3c3fe852f0d3521b606488558052097a428d24b01160234428922910a921768dd856890a305b429986a30196031c046855f126241942aa87cb19ee205a425c6cd21810f3e045808d2452212c1e788750cd21a8c352877710ba21b4428822f2089217633486a30fb62074352877710a219d4823868b021214944f8885c90eb21541dd8dde879f19a435183cf105a39547e4893702da419449843cf8cd21a8c3ed881d0d4a1e241958e55079e0e540b6868f0a4e274a1e7ce550cd21a8c3ed881d0cea0f3c0b68874879f395433486a30fb6207433a83cf10eb453c4e943cf8782395490f87fd10960f3c33486a3105a3f2406580c70122023c832855f0d9a1b1432d86150c3627121e7c6690d460f3c4168fc90322395446b89f510ea41944f148d78d4620b43f8832b0196031c13b856f072633c42fd83c102da189c4ca88bf8abe1b1a1e7c6750cd21a8c0488081011e02343ed881d0d16) (ReplayFast.packedGroup 6 0x78496552d781be4b5a95cc03f25714c2e17a8f72902b018c40a481181c620427d4c3b31f513bee3668efa92eb18644ba4ddf83c2377a96cc5c125b10aee17c82ba912b1b2c44a49d980962762894c1e122513eee3048fba9f9b1b2c7e64f5b85ee3d6a261c4c3098213c421d8508a60b16d490d5303830215328b1c54b0cca0eba8adc085010e457a7a9c4e505f60362039c26f00e53b16270913e93e7042428449e18d4a1cdc8a84393811227847a389f285570e4c1554eb98cda1a8c40949cb8cbe0ea24e3c22f055d245648a88d90c32237248ac6210c3a281a34cc5e10d321a5c2ed85d905fa0d84270913f0b52225e107825e872719b435380890106021c44b86190c42187c4e588cf0d3e458c2fe88c50bfe189c39986550d061b0c1c983999ea60ab21c9c3c1061a262c1c98398912f225c33686a70106021c4e386230c362364503869f122a0ab4186899722c61a7c0428089010e17f446285ff0c4e1ccc32a882d0d0640dc361839707be25ba48ac69f1ea5225e75c89150c3a188c4e5915b0ade1fd43f187f9112d3ae60438083045e0abc3b18fbf0ed219b41a086510d492456467861b11ba456c2b787f50fc61fe443e48fb86620dda3fcc22d0b250e661ef895e85570aac47d862311720c2c44042ab8556245430d88fa85573ae43fc876907320aac39943999d721fcc40186290c810aae15588b90c4623ea155c3991236220404180871d8a0aac7d8822b0bc2243275cc39912360224462915b0e6624342f086211f623b1445c439991021a9c0428089010e3ae498293030c4e4c3c47286750d1a20743b087812616245431485ff0e66195434186c307820f7c1cc88eaa617020c043930ca60702240418087260619042fe88b9100624543b0861926154c3e3538efaa61b187430c88b92617243411582aaa60b1fd440f93050d1a19d44724eb99d72245498587f5103e1a343398900a6170224041808722b617fc48686470c421a3498588b89d8b022404180871d8a246c15687630ebe207c3f8868d0c8e17fa985c81d26131d84156530787be1b0a982c6a70fe6200c32086271df70f8c70a4ec58d4e02240418087070e23c41568efb0ebe1d943f8879b118a0ff439983c10cfe1b0a75cc8810112021c30e8619063222e4486823b04563ae43028ec49df7022404180870c4e4c0c45c82ad0ebe1fc42fe89150c06180418c8efaa607188430e890d122a456c3f988030c814c061159190a5ff0bc413252fd805a006c11f52fb86ba098a97cc20f04c5455e8ab868aa5ef15ec30c85a686b30d6430852f58cca0dea807d00f00e901ce01c807286230a7c18852f389be0bec305863ca437438490d49f5841227d2978c0e3063d4bbe1d782b31f5941ee01b907aa5db165c48ec91d0c81377e0828ddea5d70814174824ea25f036c89752e985661684973c21104794b960f0918ea5c7199c21f92e18b0a00ca96fc43109553b962e28ee49f6f085c7db519d820a151c0c74a2d83be0d8c8ce4a278b8e0992510c61b0b0e12dc3074a1f943e2884515822d14592886114822b1479287e50f8a27045e288296ec289059d4b6e0fd83bb0d9a109296cc65b0cc23fd4178826087a71a8c1e952d7856e015405552d5810a03cc0e38748a5a319c42b692d0a5a70c947b052d192e21a32795c5b51e554b3e8288690a59b152c263521f840a487a934c0d1004a005c264926908d94b2e2a2818885770e6c15d51eda0c61d748f652c98692466a963c06b02c94b160e7851d02514b0e0e78126a5830c3420041af835e1ab295fc6cb0d594af61868232a57701ac034815e9e030bac1718f00a573066404b52b78a4a3f8a95ac44b19e94ace32e8504a07300fc81c52b18b4a4abe3308508a55b0a8c3a152ab854a02626adc5790b4935464118690883b35442da8d5a882b107420a52a9876e0622953c777068d4a96339868a9fd71a347f58342a547082441d52a1a476165a815c2e3205544661359118a53f40f4128521f84d2487a94ed1fb24694a6e06780bf06354a6630e84c0a52f060419883aaa4af1a1492b5249a492411a94ac64b06850836106820b0db14a4e34586d910354a463d887af1f2e40bc0048128a51f092c459528d8af2169a933d2671b0d21de43b81ef133d4a2e2f885ef0af216aa80fc085203d4a262b68590a50b0ba484952838ee20d1a81cc199207149e638a8126a4ef12e4307526f8c4602a426c5263886612aa929c81d226f1dc41a05133845a411281cd039012d43860098005226d3ec633e8fb09e5b0edc93145298a5e14a277bc03d00ea113c3d286e890db1a041c1886c9d67460c11f48958cfa1a5a294c529112a3df433e8387070a1b2c34b8eb310fe22141928ef70bce224a77bc8a3112619f436586970bca4a12759c0cf017e01b4034801700463bdc11f8eb31b0635e413492769def033c05f806d24a6179c4c1831f061e3b82759c0cf017e01b400b8023047e3acc75a826f24f13ace06780bf04d609b418f8ec6912b14a40368069002e008c6d38ef9112a09ac7968ed51e760e14929823e912b01bc03488948a5301bc0348529112b224c24f845b112914a62948d5d870e3df2294c52913331a041c286cb0d3514a60378069002e008c2948d5d094a179c2f2823f250627fc4cc822d017e033c18f806f00d63b0c712851324d5)))) (q (q (ReplayFast.packedGroup 6 0x3ac134820502221c4c3a092bca8c3518435386c50782518c5e894658cda4dfc7b68673061a2c2aa31c6a10d3e3002455c8271155518633685ab0446517e348881f268e194440653698cca1984a2783b70c3e3eb68278fad09e64da4a23c4c71f694da608d850b233e50a436586610c3e1694827865d289203149b4911f288e135aa27c3b706620fb4342941d075205e4a2f8295289e47c2a2fc3ed06620ea406b82fb0abe4d4aa2ec4f127e5516e1778294a8570784a1554598d9a0f7c7e183ad28af0bec361545586620fb434293e506fd4ffe29293fea657199432e83a9075607842af80d709ca4caca29c6a70d8551463328661076e187ca14904f0d6e3eb41d481e12656035c2af544f8cca19741db83ed07523edc1bf88fb02924ffaa26c33126a60fb4342944b87523eec33354498d9a0f7c36253698c3e046c28486610b4a413c279850b28521b349b484c7233e031488f84d9288f06949bb544588ca10ec2605443866e15fc33354418a4e31aaa1fc11b0a5a142aa1ec1fd084d50ee08d93b6a8731494285535989d2195c9ac543782d60eaaa1ac65d09f61a5a9e0c3db278150ce1148340a7674ecc1a0543189d2140aa17c5dd0bb650b62718480a857034c0f38fc2a697187c9a554298c3e33daa13c10924994d669ac8508a84b3e2411c53f58d020cc41db93f4a8470edc3b1879907fa10041e081eb075206ec13a80930559508629793fea44b19b440688131f7e1d941a282af012648929b4c33126a64e0426f9369088e131aa0fc16b283b0cc41f683aaa83709d4a0cc33107da0ea2a0bc2292729505633a937ea8271f6ca08c7970801503e3138640981719c433a8c0aa7eb0ea47db93f4a5c71a0c971540d887613129d7c4df273b1b2c9ce531387664c4c36693aea81719cc9bf531fa63e1914328924ca8133d6440e8655226d49f6325927ca80f0144055540582121494941d2830d21500e117917ea8030f0436f53ff8236142a9fec50902124c5a9fdd23b23214fe62938c7ca7ef13ac29c53d9845e4f629fac38511f5250e7df8942a7e7046c28453f18996142a9f7c22f27894fb634393eb8b0a199a9f4c22f045a2a0a9f3c05101be02aa9f2cfb707514f7e330865d27bd4f8e1d783ab05f20a5298fc669263d4f861178a7ca7bf09742ef52618d16142440e810924c14f763349154a52b19a44068fbf0a0614242928109252a4dfa82bc1ef20ad4f6e33183a8a7b320349ebcfbf0fc60d149e78594a7ab3d5c34553d389e2140c7f1843b00b211b29e8c10924694c7e9bf880d0c964c7a9e7c44b13e54f3619883e907514f2e2968504a79313c49e3c05b00ae14229e2c66d22fd4f0e7df9394a6574cac14a53c1870223ea36fc6df0d194efe19883b0a397472c49e53bd86064e7a9ddc3091c614ee61168e3094eb08bc1168a74a6df4dbc3454f8d9f1a24f29dbc1fb03754cae2bf932aa76b1ddc9da5293864a4a4a9dac64b06814ece19183a8a763037405553af87be272a9d6c7e910354eae2b686711eb14ea619286790db14e9e3388b689fcb0f047f253a5a4760d1a2a3c5470ccd4e8e1179371a6e21a3a929c22f064a494c34553a19f6e23ea9cfc1eb08014e7633e86c0a73749f42ca53998ce21a329cbc22f272b0c941a04a0d888e2832953d2a70d4945fe8bf86a4a7270ecc19883db07554e4632e854aa71f014c056538d83de40129c5d23b06894e261118340a70f13e40c2854aa70b08b48c853838cbe3ea29c0c3ed0d0a1b129bfc66d22a94df619891a89397272c362537b864a13ac7b053799f4a0ea40ef8188a6ef0e240af53758d3e15bc9b9cf8d0b254dc61929252938b1a7c2b789c4a6df20743e38f46a6db0314263536ba08e0d0c1928bca995b149c65650a9822a42a23ebc5690fae1a2a9b4c4df0d5e28342635367805e131a8bec46722f94d96334866b17794d8e3658e108b5b4a2c2d653618cd219b448c535f8a5a3f9a988c67326214d76016802f0536035c263535b82d6457a9acc10906854d5e0f980d8a6a70fb49a953558d9a1b029a9c6850d914d4634185790bbd481e351866d240d4d3e34185dea69b087c10885a6a2af19c48ab88c4a18f0c948639234a6971174470534983ba03f40c45347a4a61a423b9c77324694c4e1ef9312a68b1f6c406881d1f7e4a54346533d8bc215e499e534383de06829a0c56d2431356e2f08d5aa67f15bc3fc533d8cfe176299dcfbf068d4a0e941881ca67348d48cb8400a0af100482b868c8f930d1c7df87c8a66f007c11f533583aa109a999c023019e0a6a998c31505ad4c4e3669312a65f457c7e99044a65b1fec3fa85fea65708442d553298bbe176c2f2848082430484290532788ba16aa992d16f0d1d4c8e2349321846e16aa98fcfbf06854c760ea80d8a63711a426c502780c6409a98cc2ef063d277633589dca62f07bc0cd5315842e0bdc14d53138d8e1b1434192f29c2319f436249dd8d3e2772700ce010aca38428b4c6a322d127762b789dc96f71a8c34f8b7aa623149c8aa417185be05c2987c1e50269429e0e490a690731a8c41c4113808e044a782c4311e09479603291e4a2770b9489d52dd8c3a4b72955c041255533c60e58cf0a3bf0bcc8ef4a0f876e283a13cc2e504f120ae173882a905300dc41452fb84324bea974c05b25d1289e1788a26a61b) (ReplayFast.packedGroup 6 0x14eaa32c6a10d3e326a405c7d9101551862a98528a8bb154ca2dc3c126c551661878a7ca8a301540dc544f8c4e4e72a26c4630b494e261919388a88b0d841d45441861a190279bcbd303023cda488c15b12214fd61f693f490031fa44004bd387be2f4aa1ac4dd098150ae1148aeca7ff0bfc12f53af864a3f429d0c21128b54da62bc85a8a69b06d40dc80dd015d4cae4c08fb70d0a4f028d3c579234d4c963288340a6370c3436f50bba1760d0294ac61f014a4c6a90fc30b0551462e192867506a53cee18483fc9d57022c04884d49d4f1a141c44c619d56159479d459d9d2a0ea2039c3b700e63a9c36586ad0b3a0b46297889480e73a9c23282d100e63b541db900702d63182803c11b1fab3f548f981b89f5b2e6c7d0c52717213d165dc8527175131865d38c610cd23d8a753d4211d4d3cde33e83df28923f34272855f018e50aa78cc4dd275d3a9ea2e8ea700e64ffc5d3944f00e63aa476a93dc9dcb15cc31485fa9dab1a8434f8bb69d5319d43398b629d4f4fcc30f944f076e198433294511f593a8e28186a7231531866308b9e9d1b07640da4e018752109c177900698c341945ce47138cd24b3a039c71300e60b4627891770302156ca22854e80e71c4c235845908ca0edc03986cb0cfa1ab42ce859b112a50d4333850128860ce46eb8e011f220b447c08c6127393a1e1d583ad011e3a526b9c08d011e0eb2630c0cf249e18f2605c3df0d9a141432e94490d86302c4ddc4e51f0101ce039871308ca117c08d89bb1032314c4dd8c610cda4b3a4ddc3b70d9a0f7c0fd81bb084e037c8f940738e2611ac22c8465076e01cc365867d0d5a16747d88895286a1404a21815b1c010b461db8e95006605f49f14073876e1c4c232845f0cda046c0398c0b03d607e48f981b902d60b44a2092bd0d4a20b43cf8fc908020c3475042d18e26119408d8073181607ac2a9866d05a24af442e42d18e261164235811b00e6119460581eb05a2154c3368d7313761a7c42e4c0b876e06ec0da91f302f23e824ddc71308ca046c1688553076e375c235845f08b226ec74a946b075205e47db855f018a139427091f326a206ec60581eb0fad35ce1e081e728ca157c33a80d11d0d0b461db8331283a0a2c0bc81bb0abe03148f9428b87da1a14a2a83a902824e82039c3b70236375c389845908ca117c235866d00e6268c74a946b02d605e40be919f006635cc2828e9109d219748f981bb03d63a3416883c107521b2413a828b0c4e036431c8ea3257a1a94416879f1f92519c2004ea38cda4fe47a185271e8a24dc63d42d18cda0b4495e900485a319b49fc83ff0d3e0b42746c3b71bae19b475183c107521b2413a828b0c4e036431c8e8d257a329c5f8882d064a24dc7e48ea69d1b1a4440e87f31d1a1a7c2fd864726fd3a366058e8c9d4719b4a34932528c935ce6b9871309f614943368465076e117c08d8dd708b213142358023005a0cdca2192e307560ea4337848502d605e413a828b1d1a1a7c75181f901b2139c313937f105a3f243f885fb0ae63a9ea308cc29d4719b41db81bb01264dfc352882d0ed23f248b58ea196a241945a44e8d994e1a2c9bf881f0d422d3c18694229ae71494389846508be01cc08d846b08b20f046b983b71bae19b470081f923e606e40be8033137626fc34f91c528c938061db8dd7037606d48f9817d017e00ca6b9c3c10e2613ec292866d08ca01cc08d845908d6008c19b944328d619bc0b5946907823a1ca324073876e046c6eb83f908b21194262846b08be06441a4925706620fb4342945526a64e04a2683a90d4e13ec7a68fb7269a084447d8ee50282051418c85ef0b5e01cc70085610ace35ca700c5610ace3a8a039ce011d423a14753807303a215947468e929d433a842b28f36926f1a7c49b4e95866e0ce40194e9183f206ec06d81609d0f0c941e083b70d164c9440e881b03d61dc43bc81bb036a4e541a9808b02fa0e8c1d28223048a00cc2bf82209ae73a547438e911e3235ca039ced51b4e3aa40398f1aa03b0ba488c4e8d81120b7c90f8d6d0db63a3278cc2df22313a9e78c83fb1d4d3d1634f865524253a1674283fb1d8d1c4ea2e94210e2651bc94a4bd3875a0eac047865f28b11c4ea378713289e0edc332932b07821adc1ef86ad203a314ca1f8f4517a54076155811b0a161494a3893690cda0644a35816b203a51a695e86a5105a1e7c7e49468a03b519433a868f24164c9440e881b104e018c07581ed0ee21de43cf939506a60ff402282dd20395196a319464a8e31944192946517e151be38983b728521adc99593f28e271c4c9f94fd18cda3f4294ad44f25294e0e9c19448a52b142408485030a4a4a549b4c66d06864da47df8645101951b61ef8424a52b1944192929517e14da63368343249a3efc95e880c97a719b45e9867518c24552389d3690cba5124332944f0322046ca1f94210a161494a35816b0e2551ae08d83b703724f8c7ea801d015d1c4e330865d0cda1c4c5f88325257a1f6c406882d0f2e3efc7e48341044616ac35386c5078251a4a308c62a8d30ff4a33d461061a2d42a30d065192d4af6350869f19891c4e330865d0cda518433a868b103a1c4c3ed8c618d421a7c63047138cea1a2c40d8779103a1dc419286610cba16349269395044601142d586a70d8a0f0490586df06a6)) (q (ReplayFast.packedGroup 6 0x48925a0d1c9222e15bc34f828b06620c8c3328b411d0a47bc7eb852722a92d068e4911705160cc41db8b4116022bfc2938c0a9683472488b828b06622f9c65c8e01168148961db83df17a65124a3b86c2a22f2f9c88b856f0d3e0a2c198866b244a2c4c5a4867b24fa4dec5a8527d864619941db91770302153c929c55b1aa23d12912d1170ade1a7c14583230cca47be33593d8a3930a2c332914b876e45dc0c0854f0ab6046c7a2c5090372132c2614d5182123f425a3d27d0b25160e2c192e08ca7112ca18462b88aa1422145d14b0ca63d142938d510c561a845a393ef05162fe28a5c6531e8a149c6a8862b0d42452c8aacb2b291e2cda8a5c5250cd608bc4068fbf0fc60d1c8e48109277542eea1b9064a11f50545884f459aa218ac32983b71e8a3f5c335941d02d651ec53d822d28bd3f5e350940b282a2c2a7a2c66b29853b4ea5490649d4319cc7d4816b229535463298d5117ce38062938fad291e2e726a8c62b0d42194c33583b71aa2205c3e586a1238a2dac8478bae9aa318ac6a8856f0d4219ac1db941d07da5064a2a868502d64f9408d82750292141427494be9aa318ac5a0865298172bfc57b85550d1e51ec412816b0fb23f5c2b44b419d521a848aa49059aa2164a315d4d50c56194c48285250a4e31dc08d948f181650fa482cbe70ca618aca6a8905265653445a08b4f24a630025a0c56f21563b4c53e49059e8a2edc58083b70d9a0f7c99583a916ca09d4347881d0fc21fcc9fa86270d861a0ca538bb48c5718ac32994d5120a2d3c5a0856f0ce642ac53e49058c563804145c22f076e0fb4a0c94550d0a046c145827527ca06ec0a480930a16271c85d844b0ec61954a67462b8ca60e2ca6a8b01120a2e145db89090c562a42700ce010ca65354742d4d11d0a52945a0852726fd3a16a608527195a2fcc34f93ee9c03194c5f394d5160232e67a294c0995f19ac117880d0fc63efc1a3834102121954a4685088ca7194c1db86cd07be046c0fd8e010375194e657865323de05ac5f383b7244a1a84299866b101a20b43f18fc920ca3a8465c8c5b045e3a148e4811b0a4a4eee225850aa44b19ac5e18bb128fa1f2c847d41f20c9194e6578be7222e194c0b5908e8ca71a84299866b0ca648941178b4909d652e2329c6530ade526c65c52258d4214cc335880d27865252847cbe7195e445c350866b076e0ebc13a92250ade4dd41178b13211e2d22912cb59244a303a88bcbe7174e523c5cd4caf995e2f9ca6a8b51076e4eec1178fa90d9a0f7c99583a918060c940fd9116a8470fb434293e4995f046c65753bb97ce53545dc4caf995e2f9c8f7818117722d446628c6315da15bc18494230fc61fe28f7c3b7283932be5f391ef03022ee495e8b51198a318c5768c03195e534c2b78309295a508a8f7cbe7076e0eac8f783c117722d446318aed1806534c9dd54d5830247baa69d3e1177147be1db83ab09e245dc35e91eea8f7149ca3d54d18ce619d45f954cf8fc6165288bc275074a109c181911706815336a0a8baaa9973d8ca64d0651969531e1db81b4a98b319c34f83c11eda0c2457854bfa8fa20b43e587f10a7652fc2fd54c18cd65304a61c22f28bd530676a91c516c935463f28d509eaf3d5c34854bf8aa6189c36451ed85b647b2949c675252552f613a86270bf5526e95e866b297215bca4d8cc4a973203440b87fb0f9641946014ed3845e52e2742cbe700e60edc19883ed0d0a5074a2a828b27ca05ac0a48ea104760c641178e851da552ee33592cea9731a2c7abcf57246145563359154a92b303c5fd9495180550f6a1e80d8a96f0edc0c08bd2a7cb0cc49f288fa923b0c3c48e9230a96b1f9c3f0879f10060ff4a59d4730c8152c63658e112926157aa57c7e3232152b6192866b0ff613a49eb53e1845a4f82912c22f064a4892a55c22f27851fee192867b0ff552a60b581b4a94f4c0454854a3861e1902a48c797258152362258594a907046c2978504a17708bc85d53f58ade17ea9f1c22d294d47be8f793e29f1b0e1434d4f378d3e3e321ccc30d07312f9e1db8f3700e64fd4a419491291a52a45f38c47165e19b464086a129392f9e5f3866d165a2ccc350856f101a1f8c3fc8a7697cf528c117866d0d4a20345f387770fc615bc9ca87f9153d52a65ca8b7f15f619ac76a949ca94f4e5491d9230a94b1a8434f8b4ea9471a8434f8c84a94320347df87e3293f0d0432a8592a93b0c348e1940f8fb60f04401940f1f9932f6350869f1979523633e818109e245dc72a854f22fa154c25a85291d2a5232a4dcf6320c952662b986790c52525e12585b8a92b41943e5947ca9271b2c7e684e51c215246a41948f88b650faa46c3b727c60ebc27891f0a91713742af548989be2834263539b845e4e6aa43c16b20c9446e0c0911aa80708a45664be797ce2ccca018b98a90b08b4192927ea90701cc1db9482a11f0c94275908ea9071b2c31286aca903111424453758cd64dd2394c2ff0e5151fe29885e7112951f634f88168c571a7c315479b8dc21e6aa3dc67322951a662bc86988c5719a43ed88030f2e0c34829905f0c823db433a81c30c5640a245fc0d705f622faa3cd05f0ace1a42a3bc17928eb13942af48bf8d9a22faa39c62707823f32a38c30f163951be186830b157d51ae1858640a8d30c3440354679f92) (q (ReplayFast.packedGroup 6 0x92c44f45bb80de01ac0348d6300da38b436686830cba034406780cd00be009401085490a9654a49898187032216ec31e84c12666132426692651c6e3c047258dd31c4e00f495645bb80de01ac0348d6300da38b405f8017004617cc25c86050c3a186471b80af0482374c71380370546410a1a8c8ff1df227342a986cd0a4e19bc345882310361fbc3bc85bb2a5a1a144718683121e19bc1ab83510caa0f0436386270b7116ee3378683121e1a1447185530a3a54ac293868b10361de441187ef0b760f041ef88e906560d4a2ddc6cd0d8e189c2dd4ef991e623fc4e685270d06243ca9680d1019a01b42968ef90abe4624225845f2a4d54b634288e30d06243ca95c24b10fd1cf60f8873d00e9273633e89bf0cba14b47f389ccaa53033401091650d5a0eec0c35527a5a2242aa8ac52d2a2954963b886a3064e4d6436c5523892e1422a90c51d1011547e19583c306a554769fa822304ea0b3aa8dc06f00da01ac34394ed0cc60dfa8b0c3b522c14eee2bc806f00da4eeaa8cc621255e16aaa8bd15905124f6a8acc61d22b1545622f9188aa27175ca2b513b839244eaa36c6cd28d95446054912aa647188c991504f8c3e413a96ec3b525b9239e30d88e69c231b2c70854e98c4253a29b2c66d26c94b4e33692d28a6f1a8429b52918cd62172810c06320413f7e0df8fdea453018c94846998cfe1a628dfc03d00e920269148f971012004400191beaa1f19ac3ed51fd8cd647f2a86c31506260362708c67d0d820c04708550b8d0618ec3614fc19fde3f0482355098d860bec14583ad02060622a83d16f0d195416211950385ea476aa80c3e707ca0362a36c3b328d953fe0f78568a9fb0b5c16a831305354cc604e9330a9f718447ad85dea9f3534418d54f78116024426b54f581b602baa79d4c70a9d53c6331865b06f153be39186e88bab175433354ed8d0e1772a46ce95291953ae27884f5031d52367a6948d006553a62bf82350b4d03ee07d81b8a9cf0cd40c754e583b206caa71c03302fa3a1a93ad2750dbd538613b82a8a9bf119426c4f3b84523ceaa6ec29f07f9536e22c84f30a115366046808f075d535e35481baa98f0244a6354d583ce0eaa929c17f24a5534e1778296a9a30bbc17a8610a99f016c2d254cd8086025aa65c1df031d450601691409e37369c77c826d1e35531e21d8032a98b03ac09454c385f20a6aa60c5f504f552fe22384bea97319842d554b786ee05241bf54ad85fa09820bbc177036a075c0834f3b9e76465c822549b89f205fca4d94a7a86a153aa4dc5490a9613040bf8f90a92b05ec2a5548da83e045c1db947d82fa041c0a181b4a8f335dc44953e58d0e51543335255807201d26bbd3e51aee495475842a786120a9aa3bc22904e1519e1149044a8ab0ccca3353e5a8aa4f92a33c3350065515e17f8260a8ab09bc1348d7ea86f367c788943184da3bcaa0fcf4d0066045c2825415837606e40f9818ea81702a426a53ef8cca0dda8b4c66d22d14f9676d92551b1d4f6619d843ea78714c434b53bb8bc219fc2ee537b8a0a056c0dd535783f24d5a995c1b7029e06e2950c209214d49f604e81b6a4a713e42a551ef878638c28e2c24b16b5458e1de857b0c3a0a2430891c50302458c35f83aca38b15ec30e82890c22185426f92a1097e111c21d927d0b5600948f7809109520ef431891c524a6027419182d30606039411186ad036e06ec365816b021232745d383450eea1dbc3a98fc90a7e13ac5fd8ae51e7e32da970c30f100d4a868e4857b0c3a0a2430a80910c220ef40549323111a12dc16a82f5046a0c7c05f80e5006605f40db527d85120ef4a0c51ef8c3a15ec14486150c22137c25f843b23921a242d280251ede189c1de91ef01860274169830325e218c42f7849f0a4a470434852538752489635d8666a3df15ec30e82890c22185426f8091077a471631b80d907e247128e4c61d1f3947160bc83aca2ab1384252514b8ce6269a88bd2a1068142ee0c0854ea0f70a9483d508f89e63f5e22a85029d432d5c1178bc09d0b15bc2fc4e018ce61b7a62bc67327b9302ea33882c97cf0edc1f8817907550a2e1f79457075101ce1458be700e6302c6658c570a4e32ca62bc0730516302c659807317ce0a2c6058ccb0ce62eec62b8cbd26fd315e0398be70516302c6658bbb1d0a5352605cc571c02197c6054e0198ae4cac0398c5729aa38041458ea10a4e31e4a478c909d431a7c7eb8ea1299a2fd2251c44b09453f5e34f8bfd282a2eca62bc0731c021a7c14586690fb63d143cb881d18ae2d0ca3c8ae09e8b19a49884e0180e60a2c5f38bbd0cda1a7c1db8e0117a605ac0c094cb197d3806039828b17ce32d47a2866500e60a2c5f38bbd0d3e38041918fd102121414292866d105a3f2465f855520ca21740b581eb298d3d161458be700e61a7c5aa8e01197e2ef41db869f0cda20b47e494c5217632d2700c07305162f9c5de83b709e20604a6a88710a9e0c8c9294b418cea1a32145c28b0cca2d04657c52522d92d061458b411c0232bc7428331064619ac4558777068208bca52908e9d0b0cc41918665076e0604438854f09ba3d14084924d0ce619d45fc4caf9c022d045f38b59051619948e492bd195d38065a0828b17ce2f0c1988b6b0cca19ac8a58ed52389302ea5b8c0a9973149c5f94c0b8d9a) (ReplayFast.packedGroup 6 0x27e42a980cf019a01bc036806b06a2390c775834d07960fdc43888771efe3a6a1a8c06d00d614749478e2a83a708341ab88ef03a619bc21a8685124a0d444c14435932215544c6435783a619bc32e84350d1620743b886850d0613b42aa8357125913b627684350d0a19bc34588270f3e20743b88689041a24cc1929395249a088c084838900da01ac034815f03d610041818d77113d13b621a866f041a13b40f78517064a4934084834903d61a24035806926ed145e32e866f0a2e1a1442144ed83a613b421a45178d0a24a2276c66f0d16209c3cf83ff08020b7c0e8865d0aa62074397878109da19a4034805f0f6e1b9c187945f26fe4c7c022807919a233540ad8cd689db454441e443583a6154c32e805f10821a14471868f103a209c39787810f3e23fc2ab8555120e10d41e483c311d221c442681ef0e021bd49c8816b229a4c5c01f92c1013110d621a887111d2152c1958994886b3f6442643cb80de01ac720851d1e3d074e34286830cde1a2c41287d90a2e53fc21a881b0f7e1de440e877110be23cc49489b7108a0c949ca924d09de13b40f6812507963f7c0e944ef81d613bc29044ed808a01bc036806900be044438587110dda01d4433851f1b0213b48f4486788e2494242fc66f0d1620943ec851729fe197442f89631099217e33785170cba083434588250fb253fc421c06b00d214b48b68f7f10a6058419294268a2f0834337865d00d601a4477892513060c94296916d1efe3fb492644358d0a19bc345881d0ee2197447f892d0d060d5e21a89da86ab06041db83aa86a314b419294271fc508361ab8351139a034406686cd0a2e08342af86bd06aa219ca94865f1f5219bc342868b103a19a432e88430a9e12e43ed86a30d3e25e2421c68b104a1f6405f8017015a15a44958325249a210c42f48678d561b3410686bd0cde27341a886830d0a145c34588250fb20d5c06680d10abe0d54433856903d6109c45d861d253522ee355865f0cba034406780cd004a008401184c10a9e061c1d482950572109c0f5856890cf1aac337865f0cba033c06680210046186c31182950752061c2a784a90992219c192926090cf24fc8ab894686ab19bc34186850d1620743f086cd07761ab41aa893f10ce22ec495861f127208bc8c848678c4624aa1aac3bb0d9a1ab435c866f0d061a2c40e87710cb6197c32e835521760f4c433862312b9219e33480cf00460a4c30b897910c71a7c3ed43d38cd2483a1aac3bb01a202fc0128017095215147d48355208e04240dc84cd253202ba1aac35512e5083633789cd06a21a0c34285170d1620743c086cd06ae19741e9820d0a92152ca9484a902d6389c36383c106fa25cc48f8355a2ae25e430e861911824e8c4b6420d8cde1a14345881d0f8e02fc00b820d07720eec0558355125a24cc48f88530b7705b483243558cde1a2c41287d90ad20334010818f10361efc1fc832526e2493402283550782070c421886710c613ac290834d0b75210e036806b032606646e643558cde1a0c342868b10361de448786a127b9083633786830d0a1a2c41287d910361de440e866907f2210c1e086bb0ad2243c10686a10f8e1e04337865b125a247c2758f47064e439440784a90bee09d430b8946841b1a843df87790f8e1e043b8866900be0c941a9835512ce276c4b984eb1e8e4194823904521ca147c1068433008a0b8c96a49678496259c0e087c70ee201ec37386ed0e2a1cfc0f8923503264194a62496780de01a46d185b51b55243e49989ef064a243c1a9484390861b34337868b104a1f642b481eb2536109a421c6cd0d8e1a0c2918f9c8b7701b40348d851cbe01d40c9906a8a470344067861d0c79145e34185270a46276a1e9c6cd0d060ecc1ef89cb0d8e034406791650c0618f21abc351139a0d5c2dd86830aaa1b342a983d313de210c4f443d38cde149c345881d0a2e155436685530cd2259c1e989e98cba03340358069004215242a59529030e07ec08d81610a1214b493443d38ee219bc32e83d3135a1a8c19390470a5a203c084856d0a0e117c4f449678cba03340109383108606244d6896382364f2a421c65d2626152241ec83d22b621c442145bb8d0a1a0c337865d13b624b4291868b103a1dc421ac9a70a5a10d42bbd3d10a0d148e4d3806f00d2149424f8435934e112c22f92d113a90f4e4b1855512cd0df6193839486af0d444e6866f0d061a141be892d064a49ac904835686fb1b3434286830aa60d444e686690cde149c2ab855506fa24fc4f78325254a482c40e881b07821dc43bc86c706ae0f4c28a85ba87a70fe41e982e90f7e03440678523041a1b6421a84750f5a1ec43d9878f20120f541289045045a15dc2f9863c87a70ba403580690d46333c1a083d504d6081494f878c86fb15542ab89cd0a4e0d4433483f90cde01ac0348dd30d16206c3bc87bf0a460f4c1928357241616cc125824d25261a8c667924d07aa00e41be878c87a719bc29386850d16206c3df8523103a1dc433483f900da01ac49989291c5a0f4c6728e2e87a719bc03585b50b660f4c36c86bb19dd3396036806b19ca1b642b98e33128e125c7d9892a87a701ac03485b30db233ac667834107a609ac21492ea9c5b19447a24e2781a2033c300863c9ba715542ab85530a2a16ec037806b00da38b43428933121f))))) (q (q (q (ReplayFast.packedGroup 6 0x56a400e95ab00fd56a606295a92b5712546e455a980621202ad3c481018a01faad2c63f1b9556863ea959f0a265682ad1c1571b7556860ac8dc4ab3f04fc6d6559d86ca36eaacdc4dd262d56661b08dbaa02b40546d75597886610c46e08dbf091f123cab152a3810e4a8aacac3492b2736dc8cd8daeab233714ac7c15d1b755636175826d2609562e2a28fa6883300040058418ab1317146e45093a12636b2ac3d5831b7556168fc8db6ab0705046d881bf233e36ba2e1c1451b7516f62e185bcab030ef404e81baaaff046c8c7557d8a0a45b48c7557b8d3e55eaab4c3b52ad155ee35086a31869544e27195130bae00c424455798382144c096557795a608b45cd557589c61222ab9d1f923ea0b52ab8d023245255be0088472aadb3b3c779826b1b3d55ae7458ef11c563baca908d7eaad33e940ef83a8aacf040c0c35565951229d45605563809e01fa7f7c1ef1fdd55863348f6caabf1a8c34f897caabb0244047808d076219942a7555b8116023471755598116023c83455578116023c35386a905a955561d994d8938b19ac4e255538056122276fc091011e3b7aaa8c65f0cc617621e7c3b907660f3a29dc4eb0a75553e35181ef28253aae30f8eaaaa9b0cc4a6c554b811e02341988fa4aa93032406383cf07ed4efe047808d07da4efaaa3c08f011a55123adc08f011a1d6aaa2c3b307594a6634185812531550e18f82ccaa8314ac8c6553f806200bc19d553d8c3e16929bbc57926ed4abe23292af209d4fae34193eaaa7700bc27b95398a9e33ac2a453d5a7aa24f2a1ec3bd287954de08d9192aa6b0ed4a9a82850b3954d601981851d0d54ce2bd802f05120ce48ac90eb1f4a137c0c284beaa63023c04890eaa64318842359320aa5f0a241da92dd2a5b0b5406f80acaa5715fc11a904eaa53119493755278d3e4f72a8fc4df0a9144de3f091370caa1652a8ec5451f0104ae075812a84170814105834084a708141358252a44f19d491355078caa0d02992c5970fce1ddc9928f8ea87b5434a1e509da13a1f52a82c289130153160e694c4aa0719d4a8354f58d0e0dfaa6ac327292f09dc1cb545b8c3a160430854278cf2525a792cef31c8e0d34792504da09a51daa04c1db03aa4e0a9ecc3df29264d8c7e683b30d9a4f629f7c3a72252512a3f4c3250cf2092ca1985b90fd21dba9ecd50528d94f462c093cb8c6218429d1c69f0ade4b4a9bbca130bbd4cce1159230a62f111c2a084c6a5d7208c34652e587be108a96ac54f25ca1522498c3fd0c4e24c2956c22f12d94a7e1428fa4a53318c42ec50d7803a435a949c22d12d94a3e30f926988ca1692933c6311df549963658ff2a4c318842d346998d963f3434c939ca4a31194281520b89ca540a904c631273947a625c9302a2af139426e9134a2a70784a6a4eb78d0618c42ed4d7b9d6e499c6bd4eb79d6e09b41358ec89d6f3adc1378ee29ac701846b150d3960a2de413b8bbe9ac7018c0338d629b0f09a46c350bb8d5606da854c0310052008c00e83b70b3941ae2788331030a42a23d3c431095a1e9c227404b809653d2821c0590a05151e2a383ae9fdb187414483ad0752198c081930d0c293f7e32e93ee9fb318f427286c49f970bec14d4fc38cf2092ca8f4f1f9d9e3c441348ef29e031b34a8086c49df32bc454c822f15053a9e114822b17792c3e7538b6704522c3a753c22d04562bda42ac85501b1373601d8dcc9d4b00ec03a4e8f858a08ea72fc26504c20d9c7fa4e4b81e604a2721cf89227138de07981729c5f0eec0db4e2da3e20a4a710c1df074a44826edc5330311374e8f88fb89b9b09bc03c4dab886611d26d1c03700e9361633a867317bd335e00d8cd69b0300bc00d861b0c3211b2677c32b072933ae0f08186928f016c0198459128d339604380851bb5335e017846c999f00c401793d8968f010404b47a99dd60d3478f46fd8f521bf23cac5790f29284e10b82f704bd27be26d8441091127a68a3847500270034009883a93b74b648fa85aa939b11242a7854b0b52265621d94348a3f186428f49798972153a4b9c2ff04c925b64b68647168d25b6a04868c92cf15542b4495d8cda4a4a4a3c05b04811126330854b0a9e1124a1a493f89ba12fa495cf4d0a050f860fb83e10841249625e8548923f15bc3f287f72a3a164a487c32b229a0f0c39690370729241e02d94c691df3f2c29d48e98aa6516c1ff48c18b6a3ca245dc3b7075a023c67b861b0c463f0a43bc28f050201ca433c1d5030d217e030901a908b00e4076819302e653bc03a4843a5f61224a40803106ce098a420c1cf0a22531241ec51321e91f562198472843f0a5c149821f0c1d1c4620984070d59174e0e790d28a3f15ec3084519870248e228bc06f00d6388428e8ea4886b19cc92443cb845a49fa1abc10919e90d4622f862111c108362c0915883a719f410681d30a4a01ac03483511efe3a9c0b3435183a6197465741d3841a19bc32e81d306a214a49b0891907961a0c3428a13137e2534192843506ad13b632f865d030221c41db9152886b14a4036806b0a5a45b443b8f7f1c4215a47478d030a32174c3ea435783a60d44294820d137e19741ab43cb83a60d4429489e486a3074c1a8867d13c90d4633e81d30d0a08343418a130cba0e241a8435780de14b48b688771efe3a921a8c94d0aaa) (ReplayFast.packedGroup 6 0x77c80a8dac825b058c0968d412b3a086a096c13302c6075c6d881dd1b5e078c6de812d0182034c03c86e70dde1d5c3b6821904be284c101820f1b6e36cc1888279210636e210cd59d02c504ce0b180d3019a031c01d803d1b6636fc107826104be1a1c1b681332355058e0b18218906b56646de45cb8b9a098210ccdad1a82172c10c45d99f2e1bb403d4163ab1e058a10ccdb103b236f40ea8daf043258446e582ed2bf908666d881d91b7a07546d7812d01aa034c06680c719b2336c10c82171b6e0ec41c793571446236c0d045cb9a8204b42e58dcb2c22083c10b8db31b6e00ec03c86e70dde1c543b685d91b7a0c4487945d9837a077caf291b30251172e6a085cb0076580c6d945cb825a20d40de85cb00f200248fb45cb80c204b40de88351f2a406c6d782ed03be36f20b1c21b2b46058c1ae83670b96111442145cbab46058c6e28dad1b62370428985cb1b82086c1b3835d06c204b406981e11f32085c8fc91bb2c2216bc2c08dcb107a17627ccc1e11b5e36f48138db6843704b4069825f14260864ad48db71b82086c6d68dbb02ba37142898f9903ce07846de8daf204f0ec41c78ab29f3336ec0ae8dc52b4636c42e5c5631b8d086e6db81e303ba07940a38dbd1b5e0ec46e38dc5071e143c559412d843636b42e1812c8437086c2e5812c8437034c12f8031025a086c421d1a11b91086e06982652bb23704069825f003a0304096807f142636dc043821b04ca06f46e582e710861a0c2ec4843893a58222e5c5cb0b5e37242e385cd1b96370441ec0c11eee36fc1a495a31b6210bc81384751b7a1ec40ef81e71f2e46cc2e98dc68b970304069826104ca0074018834900fe3724ad18db1093a3ddc8d08dc51b7e3704abc8f99107904b60de80d31a8204b48f591f904ca36ccb068db7069256ec6e5808705ce36b46dd8361108636c40ea91b3204104b66e48d4100c206f406080d30b5e171c2e685cb1b9637040968dad03c607746de8daf05da02143e187011b7e40c4b05825f1426080c6db8279053a0c2c18d8db8ac170334063825d2b760db409991ab1b6504b66e485cd2c2604b46e381e703b6582ab09cd410182034c12f820f1b6609bc6dc831f1a8236ec1378db908361024b05c8431b6104b66e0851d0b5e06f41a4812d0e3e1ed4b05561181a6583eaec8260ac1b36cc13790f39b9243cc6dc560b8a3a11da41ac349142636dc173808701a6097c1078db3037a36ec41a95a902ba3704b04cdc50a2655c241ac8351a81210e6a08dbd037a034c03088430692225c5098db31b6e57143758ea4908737246a08dbd01aa580c6d9826f1b7236ec8798dcb204e37042e68842a1e7035406080d30b8e440418f863d23f20ee48795027837a0bb4813851d1b8e07846d791b32c0f02148105027a452409c0439605801a36dc23c85af23f1580e6e48d4101a6083c76b91eb1b8216bc3e191af1b7d580650980871b6d57fe159831aabfb03cc04281bd01a61c0aafdc34904bd57e62e68dc88247085c6db8087041e36cc6d695f905fa14746e381e7040616bcaf295fb2bfa048c6e155fd818a085c10c858500624fac98bc54106b24c5aafdcdb31b5a144c6e2851d1b8e080c014802301b213746e181232b1e3502091c43300ce00ec84486db0f5a048c36a55e5abb200c4aba95e51b8157e610b8db7041e36cc018802900460b9c6e595e11f06371c28e8dc10bae55d2af0c2e71b960b6c6dc95d92bc157de0f18134abeb42b450955f3942636daaf8c513024e37140e0815b1b6142b607182f1215a36eaaf7c2f123ea0994add8db2abdb10c425655eb85fe138c31e55e98012049aae6c2f11b72436e17f95a4a18b0e3c0ba4791839a018c1a6871b205e40ec81e800f04ad1c6e004800b21b504be12b871b025d1cee1fd87b70e761c1c3c8834906ca0f448628dad071636bc81081f101d25732af3c1c1038636b41b7c36f1b79579628e95e38d7e371a806d00d00f157860718d4101ca36c4af08db5018657946e095e304c157960728db101c635040e0808700c2202428e8ea51b8e1b9c37587b72b8a0b9cada8dbcabc700c40628488abc3021c171826b1069577e28e95acabbb073c0e28dad1b6204fcad98d40abb756647a495d98b8e3722aebc5f30535468624a85cd2342120aaeac06901c60362ae9cdb106920184038816906ca0e041b18db51b7a0ba40e187b72232021c6d995d19b6e573e1598318ab97371cae5850f2b823712ae6c191030d572e6e387ab08e600340038dbb00ea0d941b186eb1b6a47946de55c981ca36c406280c11b7e46fc37387a125be14cc2b2855f1b8d571e0e182df0f6d571604382e5205d570e0a08dbaab8305246dd55bf849e56f6806807aab7709acadccdbb06ca36d28d5c43f235556de31f95b58d7e372aad0d58f0ace3712acfc2dd00ce139426f8dc71b860224acf8db1038a40bc3d787d50a3a143c6d681471b89567e04480672b421ebc81781cf2b3d56ce6dc826f007601e437387ab21f6372c27284df1b8e370c3ea851d0a1e36b4ad7c1431b8943ee31f8db89b9b03846e68d40944f00ec03c425b84b6086410b820f059a0ed41d490fb042e00b46d8829d1b6e09741c58203144e372c17395ae944f085c10782cd04ba289c6e455b1881236eaad7c067010e418c8188701038256b609a8dacab53)) (q (ReplayFast.packedGroup 6 0x138c27284df0e1237046e38dc30f7a14d46788433071e20d4258434b8eb2040407f86d7202240643ac80fd1b5e07241e085d11b6a03fc074802f005a4f7c1a58dc325421cac7c28db70a6643121a5c75927be03f46d781c90ba236d407f810120221e3c80c83c101d200b466c86090e5636dc35c838f2276199c0ba834f069615ac29b460980ca17cc35c86670c1248a29efc75901fa36bc04280b5039217446da8065005e03fc08087090f7a404480c83c101d200b46e393df1b8614d4678838f1b6e1cac2f99221896210cc91053df9b5e4b34950c0650be6182c914d2a11b6d4886aba8dc0a02303f46d781c90ba236d40328085016a02ea41ac5f30e5636da3accdcb106a03f46d78085016a07242e88db500ca1c243de87070fa200bc8088dc70eb216d46e08dc913de12146e1848d0a6a4b7c6df4759816a18bc2f98758a02300bc8778dc11b7617446da85b500ca03f46d78085016a072481786eb0f5e05144178d40906b1a0c41a475981fa36bc0e483c10ba236d403280ff016a00b43958db704121d6413c8dbb053a05146a092a304d645046d948359b9603f46d781c9078217446da8065010a040407f80b501d200bc01686670b021cac6db8209071e1d6413e85f51b8602ec80c81750a663e143644759810a02d43ac472b8536465414a45d1ab3a17422eac4b10716575a2e8c02d04bd02d605a82d9005a097c05a85d11b960bb441a45d1816a0b64016960e82c717442ea40b7a32a3edc1d840b585b203a4017801b0042009c0078db505d60ba416e82e31b9636f46dc8db7016a57546a080b707163a541d2839b1b5e058c9778db30d7e18f46e386d709f2131c6e1901129de33c236bc5bd1b91058e6da82e91b7a0bac6e595e31b6a0b8c6db82eb1b96182c6e185f305d236f405b83a51b5e0e2c16e8db9001e009c16c80b52baa3504074853519e21c9439586eb0f7a488425840b79b6a0b746dc800f004e0b6405a95d51a820ba46de802123be36c406c82e31b6e0bac6e5802f005a0a6c7dc831507ee0cd435f920d0c62371c08095751b5a54846e040b59b6a0bac6e584df1b86138c6e0843309ca371c1718db705ba36e41748dbd016e02d416c80e9005a18d414a829b05660e2c1d28db31b5e081467887250dae00ec6a0856502c5483635d86090ccd46ee0e8958306c636f28d9c1cf038a36b4ae18db09087018442151a18062122424284e11b8e372424885611b8920463138203006200742d7858523420d24343825d0bb636d440882eb04ae350480986e7237e40446df8db30b42123486b84811f0e035c062920d09a94686016800f0269449e2f58dc8a1ff0ccc9ef93ec825f0bac28e85b5025d43ce17a80d9063e139449150df839a1bac03195c51b6e1b9c3d5800900221edc17482df1b6a36e4afa8d4123f216bc2eb90871b81429e0e68063212601d437386eb0f561c5409380090022420c6e595131b82421cae285af2b09424e0e680630002001c001803b024e36cc38f902523ea1ed42d790871b82175c6e5908385da40ba813c0651b6e021c37387b71b7640566de81cd1b5a070c0a08db09f3357146db4a23944607440e28dbd1b6256c487f4a2380ce0b9c04380bb0f6e1c247cb86e70f6a288c7cc85b51b6a47d497f8db3069200ec03c95ef1b5a1474ab785d29f33021c17380670e121ed43db86e7105d288e03387090f6a1edc37385af105d1e36178831b063e13742e18dc321121ecc3e8878d1b6e0b9c46dc5f50c5d1e36178829d09ba370c84487ad20621e343da86f107720acc5098217057236cc8ab94fd00760f6c03c8dbd2b760bb46d681cd0db51e368fc82611b6e080c2ecc2e72981170e2d785c31b6a0bc497f831f06360ee4ab986210bd60e0c6dd45c38b5e019c00785b51b96139417a863d0d7e17cc6de83d70dfe03646db808d0412429c6d743d785d201ac6d681cd069a497c1fc83d70f1a1e3c81295e90175092691484728267568cad08db0825b46fc6df400f849236c451181330bb235041248db1001e36b40f288da801f04b46da80650b8606f4174902f207a0d3412b800f2041170e2e18dc1025a36d406a8089010a02d46e18daf088207740ef81e11b5a36f46e387910a2212042498dc48bb304b46da85d9010a00040048daf03ba077c6d68dbd201e449a2eccdc9049236c40968db50bb20ba4511cdbd03ce236e2b28dc68bb303542e18dc10bb2372c2e291151b7e04b46da8065037a210e817876d8dd646fa2ecc5c31b8204b46da8065037a0354175902f0dd646fc6df824d8872437a124c12d1b6a06f40eb81d503b21db46d64163ab4636c2099c5af0b8637040998d412b56170c6e080d5090d04ce0b1812d1b6a0ba412682491b7a176409941638b5e170c6e080d502c636fc41ed1151b91058e0968db500ca06f401e91bf02c61b9c12587150f6e02140048daf024e07746d645c38b8636b40f281d71b8e15946d8482f80ea001c23a45c3825a36d40de85c30a3a371c0f381e10edb36f46d791b305d20d34b0345c38eda36c44048d410b8656423b6c12d1b6a07540ed81d91b5e371c6de851d105d170e0968db50a26159c6d881d503b236bc4178dbc86db170c6a04163825a36d403281bd203602146d781dd03be058a188d1f10535086e2c0860b0bb50866373807a82c7424c6de413383c6) (q (ReplayFast.packedGroup 6 0xc5c6d681c7016a021403187090fa61c04818812d1b6a12c46dd834d1b7a0d240ba812f1b961afc6e385c11b6e04b46da820900ee370418b8dad0a3a04bc6e581c7016a00bc00786b50ab214cc29a8dc3098e17cc300827d07160fdc20186ac8b8301dc6e083171b5a04bc6e584b1025a36d41a68dbd0d7e371c28e81c7016a021403187090fa600bc2ac85330a6a370c30584c682eb04bc6e5812d1b6a0c5c6d683011b7a0d34258412fa1f6170406b80771b8204b46da83171b5a071c074800f05de0bcc6db8dbd04120e3c1a6812f1056371c3a28723223a05d22e0d0fb062e36b40968db5096236ec1a68dbd00ee37040e380b5010a018c38487b50e0e1f4438087230b8216d4074802f001e10241fb838b0c5e05d42f9853325e2350418f80c5098e42246e145c1862e36b40e38085016a03a41a7c349204104b6096802d069e12c2096c02d025a0bf42dbd59904bd04b62d78dbd1b92171c2e0812d09630c5c6d68085038e094607480b5204104b66e583171b5a071c0428063016a03a4017802d0692097c50987010e0e035c6db87230fa20e3c0ba853306b2131c46d8dc280ef16dc6a084b10b5e04b41a483171b5a02d401080270b9e36d41a68dbd1b7601dc0e781c1038e371c6d88daf09c2102c8cd91df1b6e36e4104826d2b7a094203bc3171b5a04b42e78db51b760d346de85b71a8212c42d7834900c602d4017801b0042009c00785d10baa36e420483f70d063a5403b826b1b9236cc2df85c50cce372c0828daf010a1c1c3e8862f0be60c641da92ee80ef0c5c6d6812d069a36f405a84b10b5e16dc6a083491b7617546dc8409254636dc8cd8daf010a01da2eac5b71a8212c42d780b504da106403b45d185e60be46dc8db704da4a8a2e7d5f9096116dead5802f0036569a2d9c6bf1b7912c60178489062e36b405a80e909c2136c6e38dc3039e022481183171b5a018c2708dc7039e02d426d8dc301121edc373802f0a2212146e2848b092636fc8df8d40825b04b42708dc7062e36b40e780e9016a136c6e18089204104b6017812d09010db603a800504ad04b6ad58d4106da3e5c3768dc9091a04b21eac079000a093a1b6c3171b5a0f540e38daf020604141b68db9005e12242e795a487ab0c5c6d680e9024d0db618b8dad00c602d401783d505e20bcc1778db51b7a36dc0e6808706da40ba1eac3171b5a02d40748021004e003c06c95d501ca35046d881c1024e40847cb80010dda01d21b6d03d219a27d21a7c34904c50c5e18b84b11b960bd46dc82ff1b6a0db407e8daf060236f417d8db7071e0d3c05a8dbb028a35040a0807b1b621b9c1fd878b07a90db6136836c896312c418b863f1b720bc46da806501fa36bc1a78085016a1c02258c0fd1b5e0c5c31f8db905e636f41778db7071e0bc46da8209069e035c05a80e9005e40c4391827d02ea17cc2fa8533098e370a1a7c31701ae030c07e8daf020203fc05a802f0042009c0e581bf0392371c6d88dbd1f06568c8ef82fd1b9635046dc8db504da12c49828dc08697370c2d789ee862f0d2c6e5834f0ba236d407e8daf016a0c5c6e085b50b6636c40df89e88b67568c29bd3051a810c5e18b810101fe00bc258c4890d06199c2df8dc8895f0e2c678434b869e0c5c1a58dbd0ba236d403280fd1b5e021408080ff016a03a4017802d0d761afc3338dc7039612bc6e1853501761c2480c87bd19e20e2c258829b1b6e4a8c2d7863c896317cc2c09220869f009c0108317069636f42e88db500ca03f46d78085020203fc05a802f1b920d3c6e08837091a12546df8d41007a09b46dc91df1b6206fc8008074869f009c010800f062e0d2c6de85d11b6a019407e8daf010a02d4074802f069e372c2da863f1b7257548ef8d411b6206fc6dd80bb0e0e1b6c88190190fa2370c1c581750a6618bc2f984c6869f0c5c6e4834b1b7a0d3c6db80ff020216f4906863c869f00bc07e80ff02020c5c2e88db5069636f40328daf010a02d407486bb0cce1afc6e381cb01761c2480c87cf0f7a0d3c6e184af8c0e4b321c8c3631b750d3e0e58cd919b610cc29a8cf109620e442fb90a10ab10c5e1a58dbd0ba236d403280fd1b5e021407f80b501d2336466d80c5069e36dc2578dc1062e372c27284df1b8e370c0e58433017640bc80c87af19e211d43ea83910b6616dc84f43178c7e36e46dd910308123e9418b44af895e17446da834f1b6e0824062834b1b7a019407e8daf010a02d407484e109b6138c6e38dc31b96072c29a85f50e121c9c3de838b1066565c6a0826d1b76440c6dc44af8ba236d41a78db701fa36bc08085371b82138426d84e31b8e15446e18dcb039614d42fa84af15d514de2e88db5069e36dc104806501fa36bc04280b501d2336466d85371b96139426f8dc71b86072c05d902f107640643d785b30b6e33c43ea8391213d14de10480fd1b5e02d479585b50e9a4a8c3da81cb08ea371c21984dd1b850d3e1a58dbd069e36ec1b19582869f03141a58dbd0ba236d403280fd1b5e021405a80bb0e1240643de834f1b9618fc6dc95b1063d12be6e18dcb010a02d403287090f7a40bc3d785f3095e14d46e384e11b8216d46d5434f81d200b427184e509be37046e38dc30a6a33c421985d4869717446da806501fa36bc04280ff016a03a401683c103921d6480890190696) (ReplayFast.packedGroup 6 0x4947fc8dbe824b17d401e87a70b1a17b202ec5351b6a372401587191b960bac2468dbf00ba003c03786ff1b6e16bc4f781331a82370c21885f5095a1db43dd405d89c2136c6e38dc3011211ea015c5351b6a16bc6e481331a8200ac880831b1b96035c16c82f305de16d46e091151b7e00f40998d41204e01d2015c5351b6a16bc6e4800f062600ac0928dc100de01746db808705c611ec6e384e12aa6036223dc48d1b7e04cc6a091b3108501766e4848d00de04cc009800f05661bfc02e847b23423e42092c02b0a6a36d42d78dc90b86371c0928559224d0496237829d1b9204cc6a0858d090636cc2d082b31b7e127c6db842f010e56c46de91e50f5e36ec092847280570c4c2d78dc90bde00ac6e085c30ab356c49b1448384d6081401d807904661d04377402b9b9216bc2f7800f00561384a2784e31b9500ae03780d90056120a29ac5af1b9247e46db800f0ab2372c29a8dc10266350451185c31b8d1566178897701964bfc03690f28a6b0bc4128425384a600ec806451589c21b221eacff504c10f462078db0871b36e46d9837185de57fa1b7c2e1205d0d3e18d829d0bb10c5e0c38dae816b37046da80b51b660c5cad240b585ba019c0628013001e18fc6e584df09ca370c6e38089086602d438387b7205e402437387af1b9211ccaef850f069237141ea911f1a8102d60e281cf1b6236b4ad180b51a821f543da86f100f50c5e16e830309be370c2728dc70112567c6a0803b2b66217c0e28db085ef0c0c6e584df1b8613946e384330112080c0338013001e336466d8245041e085c6d98db705b60a7caee8707205e47b43ae87af234611cc23a85f72bbe146c28a851d0e7236b41c6836e84a337248d085ca82eb36ec12881751b71094617280872bce0184007873b1b75091e6dd817586920d941b08dad214e36f2097c26d20ed04b62bd85aa824b14740a48dac820b0bfc2e38976816b143cad7407785e216da013c61d05ad004e00982471b61004e03b8dc1025e372c0098dc7004e568c6a083171b5a02d40318125025a05d41a790d4804f04bc6e581051b6a004c6e38021004e091c6d895a3241635041368db8848f04b40978dcb02ea049418b8dad016a03a40e09022825f004c6e3812d024a01dc6e083171b5a02d40748027001e18fc6dc812f1b6207044048d412baa13746e18089204504be096863f1b72049418b8dad020a36d405a80771b8216d41e8412d824a04146da80771b820c5c6d680b5025a372c2da87911b7a0bcc87d412d824a04146da83171b5a02d4074830105f636f46db81cd069a428a092c0771b820c5c6d681051b6a004c6e3812d1b5e03a409781c1039a04946d88dbd2b461afc6a084b11b96370c2da8433210e1ec47cb95f11b7504be1288dbd025e0bcc18095a51b7104be097817505ee372a097c3171b5a04146da83711b760d241288dbd00ee37042898dc50026371c0968daf00c602d40078701206214d42ac8247025e36e4204919b07ee36dc1c59063053a0c62097c26d025d15660828db5025a36bc18b8dad00c602d401692a3107636dc10283a52332466c6d991d3053a0fe43b58db88a6b16d4ada437184a236f40098dc706e256d2128c3171b5a04146da80b501d20d3412883711b9605d48104371862e36b405a80e920420bde03b8dc1020a36d42da86270026371c0968daf005e021c04487331b6e370c26e8545098e18349a74251820a36d40098dc7025a36bc03b8dc1005e035c1288087011236dc6e182fb0a8a131c6e5860d0b6a4d3c3994251862e09446d641058026371c08282f71b6e0bfc6e58087016a0c5c6d6806305fa36f40e687090f7a0dc406b800f0abd0dc60968daf00ee370429985451062370a1a7c1cd0b6504160968daf020a040c18b8dad016a03a401683711a82568c6d881c10a6a372c0b18175069e099a29ac02d04be42b487d4371862e36b405a80e9005a0dc438181cd1b7a00b42db44b189ba54721b8c0131b8e04b46d7800f0112370c26e85450abd004e01680131b6a12c417e95fb06e111e68cd86cd12c10dc60098db509620bf418b8dad039e01dc6e0851d025a36bc0828103016a03a401685d30e3e1ed481d8087011200346db8dc308f20e942d7931504ce18341b88666896336f403b8dc101d20c5c6d684b10ba61c7c3da9025002636d40e7851d00c602d481d95c52c0912c60098db5069200b413ed5cd04bd004e18b8dad04fa0d340098dbc84fb01dc6e0827d1b9616d418b8dad039e147405a80e90e3640ea009c0131b7201dc6e0812d1b5e0c5c6d680b501d20d246dd8409233636dc04381cf0a3a408a1e8c7911b7a36ec204905a84fb004c6dc83171b5a073c03b8dc10a3a02d407482f5204605d60968daf005e00b404380891b6e09f46e14013862e36b40e780771b82147405a80e900263504ad18db10c7e372c811802d010e02246db8dc302ea182c7e54175825a36bc03b8dc1062e36b4074838b074a36f41a685d3216a0f42009c3171b5a073c03b8dc10a3a04b46d780b5005e00b413680130b6a372c0ba8087011236dc6e182fb04fb137c305829b030a131a0bac3171b5a02d40e780771b82147407490228027451c0098478825f05746a0412d825e372c18b8dad038e021403b8dc100c602d438487b5025a137c2728dc31b8e10cc28e8472825b)))) (q (q (ReplayFast.packedGroup 6 0x350413781251b6a0d344434125ac0204166de81251b6a04140048001069200ac6d681cd026635048fb8074820b00ac6d681cd000a030c0998d4100c21edc81786e70f5e04bc10c8db91b7e04141378dc91b663b5c8f58dc10b5e426210cc02b1b5a07340998d4100c200143db86e7017e02f4009812f1b72039c6dd835d06ce05d46e68db282eb083c8d5412f8266091c6a04125869200ac6d68dbd039a04cc6a08061250a44641368db31b9236e405ac05d0f6e4084373800300e901760158dad0266350404380091b6e049c9748f971b7e1bb48df402b8026003c09a95b900ba36e40158dc10026003c09a8349000a04cc6a08061048a09b416e80b50b6a372c07381f9028201ec09786e72026572c127800b0d7e1a148178dbd11f6072418b40b580ba36e416e81331a8209b4015921b1b810176009800f026a01741c88dbc80bb00140728db100563704009800f026a0d240998d4100c2070c02e8db505d244646d980b50b5e16d46e58dc9024a36fcae491bf1b861bac9798f98824b16842f69127092e266205ac0050266350417491191b6603946d881c300c21f0c6df8dc925d20f446db405d8026003cace813480575704009800f026a0014062813300ba372c0158db901ca05a41b4835f2b12520202ec05d005636e202ec1331a82004c0078135000a031405f80bd01ca05a41b4835f2ba6520422286e7102200cc01a8074805704cc00283032b86039a002c0b51b8205d400284e12366371a002c175016a3704037802b000a36b40e681c7039e36f46d78dc7011a3e0cad24005816a3704037802b00ba36d416e81331a8209b4009800f026a0d2410c86e72026400c12782551b6e00142d7808f13de433c06c8dc31b7e0bec0928dca843304cc6a0802b00ba36d4136807a82eb02d46e0802b00ba36d416e81331a8209b40ba8dbf007a217c20c8089069505d6015805d1b6a0b740998d4104da01840ba902f043216bc20c4219816a37040448dc309b620f20bac1331a8200ac02e812f1b69041601e8078816b11bc015805d1b6a0b740998d4104da003cac680b51b9604146db808f05f603640358dad02ea20fc0b74175839a08646de410580ba36d40998d41005609b4ac68dcb08de02d40828dbd060205d410c8dad222602346d781cb2bc508660e795e282eb01746da80870266350401582dd04da05be030816e820b01746da8209010e04cc6a0802b05ba09b4030810502df1edc10c410582663504015805d1b6a0b7413695bf039a05ba02ec02b21b63724015805d0b8e569202ec1051b8200ac181800f21f6098417b8976805736e46e4805d005636d417881058b9a0942015c25b02ea04146db82e3010e04cc6a08dbb1b720174037802b00c2003c817903d13ea0d2413c8dcb05ea1c6406c87fd0812551a13ccdb9005604146db82e302663504030825b010e40bc81e89f5069205d402e806f0026003c13c8dc30122036417984831b7909e66dc802b020a36dc17181331a82018412d80870e121e4c46d425b9b7636e487b901482eb04146db820905c604cc6a08dbb1b72017403080d709c2136c2718dc71b86372c0ba91bb039e36b20bac0870e0e1d741a7410582663504082826b071904166dc805d00de00ac0078dbb02ea1bfc08284e109b6138c6d98dc71b86372c1028089229e0bac8048279107505d66dd8db900ba01bc0158dc902663504030800f1b6e021c171902b207a402412d817501b213843838dc704f346ec50e8dac82eb36dc04888ad02ea370a12dcdb7010e04cc6a0806105ea0bcc6e58dbd202a420a0bac5bf0b8a185c6e585f5116104161b88db880bb05d46e0802b001e096c6e181051b6e023c37f90971b6a0f5c0358dad0266350402e86db05d209e202ec1c1039a0172082cdc1005604cc6a0825b1b8642243d990090a6a04146da82e313ea11ec36d816f8692561c6d641058a6a09d46e0802b0266350412d8dc321121eb43dc81751b92003c03692d905e2215408290970c2e26046e5808d05ce17d44188daf0db605bc4be453584b6370c6e0853520b236d229ac02b0266350484487ad2062082417186db0e3236ec6e590150bb20bcc83a425b9b8204cc6a0817500c2004c0078091212e36d412d83d71b6e0c7c38c8dbb05e6372c6de90152b8a40f4415834909070d34ad643d7801e497c37f425b82ea003c04890971b6a370401581331a82018412d8dcb05ea0364011806b1b5a11ec6db860b05360f7c1eb8dbc88f704cc6a080611b7610246de9015069a0f46ae2903d13e9096e0998d4100560184175825b04d636cc6dd841b081236c46de81c306e236dc81395c50f5e20ba13cd5b11b79096e099853682eb370406b83d10636035c0998d4100c2004c007829d08f61aac18f82b9058a36dc6d98087040e09ac6da8dbb1ee610246d881bb1b7a070c0ba82e50e0e4bfc82a875d04b609e418b447b81ae120a1e8c02b1b8204cc6a083d122021c6426f8dc321121ed43788079007636cc162847a87a337040998d4100561b4c87080d71b963cac6da83d11b8613746e38a231b6e38d4241c31f08f710546dd43d19b8200ac0998d4121c21b4c6e58f2b1b6a3724254878d09cd049621880790c521b9c3d084ac80bb0f446de402b80564c646e4802b0e32372c29a8db50b6a37042d7805d230e370c0998d411b6e) (q (ReplayFast.packedGroup 6 0x21565cc883b171651fc5dd8a970cd60c3c377484382d645d241dc83b24e22f0a41ec38727b120ee41d84f11079150e332865d2892150c7d4483d907a14b45cc483d97323f9c5d2483b975e3b547a245d38d9a174a41bd04b254920d633f933d24964a3417f8896906749bc039483185d6095a417cb7b27b920ae32689709023129c86784a4901714942938f7d1785202627889628fa7047423085068f9f097411047bd899a50d23c9c9e321e214123c8c4510a051e3e0b68c0a8f1b3b54829478ba3821a323b6c10929511dae2bc904e8ebb13c49e490c88eb319941988333030e53ca3a6c22f24fd1d1625c87418d4e185430986610d66152239dc55d0a9a15240ef865d0d911ce62a6854922421974330944926a61b248cd86168e57156c31a93548e4f18c489a86170c3a3d6a391c08720811c7e14882208e3b0f7c3188fcc8e370e149364719845a4e943fc471185fa099a2e9c5d30d891c267e693630c4e154c320880b0ad11c1e30d8cf68e070f7c2e994488ddf1f6c2b39410825b186409646ed845a1b4a36dc6cd07664b9236bc043089a1bf404b46d38cda528234ec22f0fc21dc4a4f4659845a29ea306c1bb03660edca7546098ada19dc32c45f7864e445a2ecc4f109724b5428440b98af6041430f812d11ce084402982bd017117562e389728ba71b34212842324161b0a2e8c4450901173e17e90f88b971a0c36245c3a1661b12239c7ad08e5170602b8053037116fe05e80c7040116de406864d0b2116ce1da82892a66458c9bc455981ee06220eac0f703aa062229bc051015914d630a82d509be3862241c61b24ed0d2e116834b068d11ee23d84831ade09ac744448384de09a46b6447b9d0235ac1368e7e88330e946ef423d805a006c11e43d7937216a21e8c61d05120ed416a43918cda3db21c6cbb315222c049808bb486e31a34187906086d314c4340869c86cf119c284435f8c9a3d621a7c3bd03690d2e91d8594862f4aa41d442f78ce619c465542b5812213748ec400f801e37c46f2829f1bd909f635386ab084509e670c850884ef0784a45425f8662539a12dc65d0cca0de212ad4570c2109461dd83b3030d09362c0857b0bd105d60368174848f0c9c11794d504ee271c0cb8344843342e41a041f18c4216aa0b7c6270a3d04ce97b89cc825f3e2ca0b41258c3a0a2430a41238066162414881058972443205cc0ab01863ecc14a40b580663d3431540b3817e3fc448384d480ef186c311807280bb1a9c268403b8c46502a01ac6630cb60dda015c30123b9004e1dd8426801f003c77e82a31d91003e15282a11d7900260ef94e4800f0154a63400581be0adc8ea40038966186c89a400180060d240048db5005636b40008005000e3fec6d995e12be5001e099800701ce0012001c133000e001407380091b6a00040158dad000a01746de80031b6e57846d9820f00ed000e02e8dbd001236d4001802b1b5a04cc6a08007000a004c10b800f1b5e3e5401a803b1b660acc11c405d801236d4001802b1b5a04cc6a0800101720bb48498dcb00f21b9c86f9278801f4784ac09198801336ec0158dad0266350400380091b6600ec00082e91b7a0b746dc840905c636dc001801306320ad46e4800b06923e546d781bb23c1002e1c4869502c1002600082e91b7a0b746dc840905c65742001c001026635040018db505ba0ba4171826b1b7236f46db8db31b761024ae74003800204cc6a080031b7a0b7c6dc8247025d001e000800501ca36e416f8dbd05b636dc1708dcb05ba576c6da40018016001c6da8001000756640158dad000a030c0998d4104be09947fe8db304de36e46e480e50b9a36c46e0812310110006001802b1b5a073c6e3800b000e36d400080b52b6e36e2001c00b000e36d4000802b1b5a04cc6a080612036000c01d90211b660d240924001805636b400280c302663504009800f010e02140598001001236dc6d78079042e0e948f086e723324c5438a861d024e560438890e2800f002c0158dad026635040308cd919b601741fc80070dce1bb4082873f1b6207040f887b7010a4612003c007043104162058dba80bb04146dc8007001605bc02e802b1b5a073c6e395b700150866099807b1a810176003805c82df00ac6d681331a82021c04280b31b6e36bc964871c820b001c005802b1b5a00140998d4101ca36c40e0871d1b760d2420480b5010e0214ac940b5805636b400280e51b62070402ec13302de3502003c00b005636b400280c502663504030826d04d636e46e48db31b7603942048db1038201743db902f0dce1ebc8df80b51b7e001c00190210496421c1268dc080bb00ac6d6800501ca36c40e08087010a565402e40b5826601d46a0400b805636b40998d4100c236f40e6800b1b7204146da834d2232372405a8db2820b002c6dc81051b7a04be0998d411ff636cc01d802b1b5a07340308a131b6e57143758074801704140998d41001609bc13682191b66083c6da400b826635040158dad1b7a073400592851b69002e08281331a82002c01d8db3024b083c13e400b805636b46de81cd02663504030901b020a36f40158dad000a030c0438001001636dc0928db30422086409786e72026093c44b8db4849f0d341274219800a030c0998d4104da097c6da412f826601e46a04125820a00ac6d68dbd0266) (ReplayFast.packedGroup 6 0x7bc3b9894d0a4e145c41b477380d201ac0b081d311c6008c2948887110a145c49c91390a2208b470d42fd925a033405f820102ca05340ad81eb05fa253429481d30aa615543658895273a24cc2e18cf70bca389c98142fda2f2149c41287d912ce3f8c499416582ca033405f806b00d214b48138167023608020b2c88f02ca49b44df92bb00de01ac03481670236149442d89a703de20dc70f851d1d3505960f58165089649b44df82fd12521ea481385250d1e269c3b9882509e21f644b389ac85fb0594225806d00d60bf43b9c0cd017e39220b2c88f24da26fc036806b02ca0dd41e0877303d6269c8b791788ee701ac03492bb02ce140408d8e9903de216a0b2c773125201ac03481650f53042493689bf0cea4a7447947738ee626cc93689bf125219d4292868b104a1f643d481eb029e269c4b389ad09e2142423289a28f5349b44df89290cea1494345881d0ee24aec084923511e51dce494926d137e1dcc29288f30cea1a2c40e8771064a0d0411688928ee724a4447806b00d21ea41e0816502ce23cc08481eb0ee51ea64d3926d137e01ac3d485271c891ea64c8806f00da1ea41a685131ddd264603589911c82144c7914e49a7e608024c1c9831d952646037806d00d626424cfc06d00d251e24c8c7a91c91263633a878a931301b40348d76930716d4768488f911e264406780bf063e424c4cf898d1312149c78d852d13053c6e03680691e3526264c180d1019a157c29689891fd2260a849c9910a514226037806d210f1604318934e9323260c4c685551312372c4c84d8384de360a83bc1fd24f941d614883aea0b30164a2850558c3a0a244cd83ad0cc61ab435a9158a09719ac9a0504189e23d3a81ed12d2782467a81dc667074e38b2381c3b307be35cc38150318ce619d4496502d8ab645d2815d5010ba52aa6338867515511ca6331865f0cca17743949550a04f01a496350258c1e185417d8e2ca0470be466d48fba3f223ea810d47307f9406e31886989d47187c23292b0910f179c22f852b1d461a5a340c681110d4056a4c880190021902808cbc30afa3fdc22c85aaa01b15fc10785a6a0073ccc7948e9f1c8e54846cf5001811a4c72756c5671d5909262af86c8801b55c400682489bc3020c0448de0862f150426e94be84bf097c18b818e9ffb0ed41d44ffb9e9a14227f6c63f1e2d3f9e33085069fc3019c8164fd38ac238f27e1cbc30a0d3e963338f9989f213dc0194f319e6218fc7864f9595060c345624f91807e065c04b4f8d809a08fa7c2c6a126813dce35586a707da5064a5e86c29ea7049426f91589e57014c11f427b84120b8c13d4efd8c3a162414386109daf0ed41449068862f0c5c1d84107830a13e408348d381160b344694ed5811e3d4a75ec1df0746559a75bc5870b122f0a719c3df00cb0ecc1d4406380c601947194e898ac23182460cf3511823bca73fc587097a185a725c08705b640ba71ac6cd07be004a70cc2890a3d385e5cd8c23191a2b4c11693fb226537c611685f69bdb17442ef4de5a4a219848274dcd8a5a46326e5c52d1fd129369038a4c9b934bdc22e85ee9b8f1a843518b749b8b19ac9074dc38786442c7e14dc18cd63cda6dfc1e1031536f691a8fd31ad11b961e186e51ad136ee1e1830f277136e633a8fea9b6f19a49a24db58c6244d26d9c5e3251936c62bc81f09b5f0b34049914c9b5b15ec3334d8788ba04b26b7c4df097d35b691a8b6e91df23bc6774d6b8d120e220b8c19702e135a61e18cee9a83198c19a944c8e9739847268e591c2e1d2c6b44a3d947a07bc5c34cf18b5612342d34ce585d20b9476c4cdb8cbe19941884c0b81fe57da5e9c06f0a5a1204a1684e1181600745e94cd9889654925e9c65f26aa2f4c3644c0b80de14b424080cb17863e1c2708485285a14bc32f866526aa1b244b08bd30d4e0d9c89a8509089611ac63a852518e631bc9ea867318d52f4e06a80d701963a54a2a83f69787045408e80328e4f1604393480b8e0e202a422c1bf1089093e174824e896b12d4a9d4bbf876a3fb25ddc26f1b0d29060168a40917f0eec99841c981a622fa0b8c1c902e11f4e29687d286d30e141b445d78bae57aa1f0c5811d6d01e601b807883ab0e041f041a3834607525dbc61922092ebe0418ce4974b0fbca844b99876e538a5c5c3b929f92dae336945e915719a44554a978cfe4ca2520c01b2935288e08d937a8ff719b43fd48bf87ca22fa4f4c3b317a5273619993ec92fb037489e49778cd219b45dc42778a8a09da46dc0571fc122c60e38e4a915b015421d84cb08d9225e17d860b22b90bf632e92f484cb0bf4132483b8d2220743f0881f0cd24c7c9e785b6905f14b44f84709975e2e943848bc30ce6149c345881d0e5e20943ec883b14821c245e18b9908b620cc417483b8e122f0c293883b171607bca7f89670aa62edc8ba8ba5173213c40b5845b27f91c263658ba51732523c384480b90aa01ca384cbaf1482225c297889510762e2c0f78bbb0a5e19ac4058b990bca2a5c5df830f0cee3df4384838507820ffc7b68b6b0f321944125877b06a5225e44b85e71731225e30f88970cb649a244bc6970a622e62443c52f1f19202e4058bae90ab188c67b480b9732149441d8b8b110e20247f19189148207bc405889510aa053409d848d1a02144c67148879daa))) (q (ReplayFast.packedGroup 6 0x1b2c3b886810a5e2f147f181091ad9033e35180cf263e149c60c40cf8d421a8c60d895512b2193c32281091fc63064292917911562dac40d88250f3e1b8c02287bf0fb2033c2a994ff0ad2148427781ed02221c2c38a87b7024e0f241fe82dd2315033e35086a3183613c434f8c211282305a066c6a30d422cb41da8c1a817f0a1405480bf087a111c89540bf802e0edc5cc8033074a03ea035c5810c621844353896080d3070c3c582ed2051017e3508f64804b005c04580331e9a3f5a010c0e52631005e02f80170d9e009401081d30a621a6a012c0170a52154c067805f0042267c44980bf081e4d8a010c017070e017a00bc017116600840128303002e017c035806910fe03340b381d3081e107c28c86c3110a189c4c640cd802e0084012805f00d601a41c0841b110a058433a806f864a01b60848fea804b005c45980250a5a224a012c05f0a32074c818806d004a21fc442889902120c94293924c80db017c81386db10fe226408488890a4e10d2011c45f025900862968893002f005c4df8017134e005c02f80210a3224a2010c01722f220743b8852711e6505c464805f07721b3400b9371045a460c4d9401780be0344066806d00d601a400b8023004201bc0e9823f131255b4181852d0d9a48e40b39027081e104494d81090d8a1b0c30e855f0c4e148c278889e817f01a443a886e80df008405f922300bd009602f86cd01a203340358069004900860e9888700be0344066806b00d214b4366806f08be116c2f58021004b05847f1840b24b1008601280d12112130402f86cd0702074c06680210212053408d84ff111e157ca9c83b307be109c36183030c4e227e2de8323113e3f44322869f1fd6286244fc9191d521e2a447c05f0042008ca249355067616f2037c52d00de01a424f48878a5a01bc03484a490eb01bc036806b00d221d4135956a90eb3a0c2b28ecc90df35c42b28d9c819f033c366805e819f005c01180cf0471214e30e8610819f017c1dc801700463aca05fc0cf017e01b4034801700460c6c11c8d76907f18643564517876e4a5a251c533097d0f163108f6885fb18747b44165878653747a5405f82ca01bc03482fd070a145c02f83c5107e214c45988a3115217ac25192d090a7008c00b816505fa0f1411f805f070a033c05f806d00d20c7c2f58d7a907f14b428b43c78ce221ba1e2c51700de01a4296845f093d017e28b82fd0d0e017c2f1924e80bf059417e805f070a223c1e28a0911460c3c36f867313a90f1644783c5061e0f140b282fd00be0e1444783c7123208b41fe87970fc21dc4a8387f8878f223c1e2805f2526380447f43c582ca0bf443f838511664d8492b9089111222bc1e2867311310f162b7868d2396207466c881a80bf0bf4343851702ca0e149b0888f00de01b4035805f078253d4a8d83230cc60cc42f185df0c4e214c41f88b310fe222445188990d460f141e3867312da1a347f582270462422440e88af0fe63a142b791cb0862203c078874890a7223c187806d05fa1a1c037806b078253d433185df0c4e05941c288751232214c47f487580da0bf4343806f00d60f04a7a86630bbe189c0b285172a36178c1c2908910ea28649498a0490eb190440187e1267e28244ea88538ce61e2a28bc16505fa0e14447806f00da26fc44988f30a2e08b44d988530d0e15e42ef830f0c4e452c3c5485382ca0bf41c289bf112623cc28b85ef045a26cc11488c90c42088c447806d00d601a45dd9261251a198c32d89b706fe19c4a00451782ca0bf44798385137e224c28b8853136e4e6440e8771208a495c4ab48538d0e493c94989b28a2f223c0b282fd11e60e144df88930bde0c3c343851706821ddc413914b0d19145e036806b0646192c93a42fd85fa145c4df88931252033c05f806d00d2214c43a831f1af521d649488f3064a224c00b8023044608fc9ca93bb0ede26dc3bc867904960d4c1e0946126c5214e4798893111e005c01189a710a6088c11f939527761dd44db8753061e3cfa429c1650d2a224c44780cf017e01bc036806b063e0c3c43a822d13664eec42989b690eb01b40358e251c620d34757486f8c521e2a423c6a110190bf617e8165108e21ba17ed23f05f92136293883685fb0bf4426886f80de01a42968874909b0bf40b288478bce0e223d4c3251b710bf60b28d6b00d214b403782fd0896127a2f2c6a11fa10bf617e87a900d201ac0b2852d02c204241c49265108e033c05f831f0bca227a423c0cf017e0c7c03688871216228c4ff83251a1e3f422f2c5e505fa05941c4926511c621344379485108d238e0f7888e913f01bc036806b00d211ec45988a30a62499445488992096340467185131a051ea67bf85e5913e145c471929b0f521794298806f00d614a47e9851d0a223c5a471c517113e01ac034852d02362024a47816103d6238c3cb88f90cda24b48ff89f8925b033406888090abe49949ce86cb0a463da2471c401111d227e0b28389023620bc9328887111e19ac18788a9101250fc44f844b1f09221e447830f1145216e1de80a90c460b5a2f2c85b019e02fc4f2831f112a23fc44c806d002e008c2f285e724d6275411f928690b714c44f24853849638a476e85131dc11ea61c481648ee715b4a5a85928a2f35ac0b242fd8a5a24b417e888f00d601a40b0811b10a6) (q (ReplayFast.packedGroup 6 0xd0a066c0170cfa1b2c29784f10a061a5c08e8e551d6e0334333854f1d2a0e8c22c84111f99060e00b806909e200342978503089619f408e81091caa0a3c067869f0c9a312c5bf8abd1d6e03341a58667024a311c19b86192021033600b84f10a06395421d84b91d2a36b49e940b1802e42f2006c10900d213c40668183001a02c42a74183802e01a472a8109019a3adc27880cf0d56060c2a7839f0c29060e00b80cf00d239541478109019a3adc08e84f1097a2f0c74a93eb0cce1a142f783891a5d02c600b80691caa04240668eb7023a033c0c1818109e21a7c0068125038a199c19b833107460e9c87887410c2e041487584350c6202c412085e904ce33b46858d1d19be34cc03181cd040e0b941518722838b005c034800d22f6156c72a8eb7023a033c0c181850cbe1a1434186bd0d7243c424383a90c1e25d41488f4905563dc40198d3f1a2e34cc6768d37085a0bb40e685b51fc1003600b80691caa3adc08e84f1019e12e425e8bc31d2a0a4433383a90d76003428f815527a5033634f8709191e31f4293931e801b09341e0839d0a4a0334455879f07fa0ffc20f8d2d038a033c1f883ed00d20a3c9c3917522f604d48cd8f8719d2346469483c905b6003220fc24d078222ac3cf83fd0d7e18fc69843c99a5a45ec28e8f871a5103361ce8069019e03348bb8d2d18fe1a7c64780cf07e20fb40348a5b079233a428e8d291f0e1ce431891d6879343c48cf814319c233cc0c98cfe873b033c1f883ed00d234ac1ce8c7f019a0f2469640cd8d3e323c03480cf0d6e1afc0668c74873b0e7403486510c8a01b47f143c98a22143c6748d29233e278c7c38550873b3eb469543838ca219147f5424d80d213c434f828f189601a40678383073a09344a08c40849b1adc126438392f231021a9c631041909368408c40819b12e430d861307361ab2034c0cd0d420a3c62280cf0ca2191403486cb273a3f341e083ed17c20e0c1268d3f07920ff464190ed0f3234dc3bd85b506a50e0e350869f190a033c1868b2d0c3a459a126c6a118da1a7c642824d0af616042f6424d80d21a84066939d019e1a7c642861b1f9a0fc43078f190abd01a606686a1051e311434f8c85135e26ac0678645190e0e0c346881d104e1d843cf8069049a4564596830d25820ff463681c303de0bb430d87010c221bd413a8f41168e0ab2034c6450d1a209c3cf86a1051e31144d789ab0d460f246418acb061e0ff42008d2700d20d2412592ff1a2d0f2606686a1051e311434f8c85019e0834596830d0632349a066c6a1051e311434f8c85019e189c3188c8309f2321c06683ed0791033628c86a10d3e32143188c830c6e189c1478c45019e52c406081db03c203341448521165a0c745f3830d19fa07bc52940cd8d42033c1d683b7019a294c0f7841e8a431a84067833107911466350862726c60e0c64344f98c4e0e0a21ac3ef0c6e1b0a20fd2c10f365102208c6310bd90f265f08acb0c9a0c3c400942687071914350828f188a1e2c1878aca851f1a84147869f190a0f2406783830cbe196c35c8fa904ee183c30d8c6c87071a841478383190e0f2406783df07661b3432286c30c4e13943c583031f02109a1c1c0170d421a7c64283c9019e0f7caa3864d27b21c747e683831726320c313897315962f841258d170fd217b45969163177d0a3e1e480cf0ab610441478387083d0a3e00b83df2a8e1c0c36d946d0cbe476c1478e32883f033c1d984110d9a107c29286ad1fc618640a685f10ace341220fc0170702033c1d983df2a8e0f242ad855d08221b3421a84270606543420f86510c9a2e6c5698b35286608a43ba87e50eca1b843fc921f0c82322c241c27502dd10d600b86cd03fe056c06c8d392a1617ba20fc017079215742ad8553019e0f7caa383b30d9a191434587d71156208c0f587770dc2109c181950d019e0f7c36686410c4e1b0c32d8483158e2e3c594941717b9104600b83c90aba156c2a980cf07be551c1d986cd0d3e19443228411191e4fe43eb868b03d6207421387712a1a2b4459994330e11104600b80cf07be551c41e43c9819e1b341ef86c70766272c34f86a122ca180c642931322f5074e3188960819f1a8c0678c1124e21a8c0678c110d9a1a7c61083c90d42306c5b78c190972308c29381d307ce0b7435f848312ea198441d8c1c83a71a8c0678c110d9a1a7c61086a118362dbc0e986c30cb6120a0e9c1d303d61a8c0678c110d9a1a7c61086510c4e18c460f8951103a208c3b886e10c820c0c21383b9162a50cc55743c98d46305a16ec4b90c3625042a68f6709f2061a0e9c6a303a6308c06792711821074e35186a11836074c16e8c190792107c2938410883f19747b885490a9634ec7c3912d1a6e147467644118c8a1a8c34588230fde033c608869f184230641e48923178a19349aa86270c62307ca138aae85bb1a8c5b7864505ba1a321e4c6450aa6149c3eb42dd903a1dc435186510c8a3fac1a0810904464abc60b41d38d46033c60886cd0d3e30841dd81d3107e30720e9c6a316de191432690ab155d03ee1f192da819f1a8c0678b6e81a3187435640cf802e1a843518c1b09e2033c611867d0d96256c068879729061a042978a4b0d3646247f181ef02a2053466781151786100455788db1fea0c0c23d40d18d421a8c60d80cf1846) (ReplayFast.packedGroup 6 0x1b6c4c883c909e613d4330865d02360ef4a0a80a3100217c41c4942f041e3b3c1168ac687931b6c02784f309ea13c408d93650bd20f24285844b08e61214391447388961b6c23680550e460ef4a0a43c989ea13c4274811b001a149423984850e46146c2c78959079208bc4ae8b08879300345b78b5f07922e5a28dc99f12da308c646832724fd12161de80a9282911ce29284f3090a1974274811b032200344c884730e460e247998f291c1e146c6cf8159009626ba28dc0470f8646fc2b686e70dd21eac80590f50222146c1948f6088e713ec27a84f102360ef4a0a80a31002080c37f81b5122239cc0ac81431e663ca47078f27010a03b47238d63085e147402386d508e51bfe27984f509e2198432e94eb2996034c06a86c50d9212fc353863d050e1852027c9b7023614248b685250db6013c37f89c18896270237fc6830236464c0fc81f313a6216c27c91bd0dfe18e436449d38a12112c00682231f1d013e36d89b713a6046c2848683199e435c236801b0be2013a4e9c11b0a121a0c667844b22da14944dc89c18db626fe37189bd98462e6c4ac85f6936f1b6c08d85090896385c9688b9725262b3a391c9b712b24b4460f8c4917ca2cc45cb83c3061a1c8a4acc959173526e68b6815b023614241de91931446015423649b7933e17dc4b68c2289f30ef427c404f8a12333c0c8833b006601540278df51b3e256c14e882893671aa42e1431d863a0bcc17a86c88db730746458c4717c61b6c5ca49afa9ae170c00486c4935b42c416749ab8a4e31ea4aac9551915269e60e8c231eae30824d1d53f0ba1267e5cd93ab172d26460068713173526363358f371665262633086651bd925c659a896d15f5256e28285090cce1494225856b0b221f9c3f2877710461a446118b9b208a25661178b3492af077c74646cf86fa0ffc36783fc92ab31e4a3d8c808a2314445cd495187be1b34a2494750d85253689481890672512a4a3c6cd000a037c719831b0cbe10d249cd41d17c5005e00b8ffa9267005c76a492d802e4002495c017205524a600b8fa48e07005c3814925802e3f0a48cc0171d6d236e00b88da9217005c5e14907802e35023acc0170eb1174e00b85d287af005c1eb42b5802e0ad22c1c0170b05001e00b800691ff005c8d548f9802e241a479c01721e500ae00b802a816b005c05a48e3802e50f2464c0172a6922ce00b93e4915f005c4dc48ab802e3c02454c017128d228e00b892a8b3b005c2ce489f802e543244cc0172a01224e00b8b98911f005c9ab4889802e5232443c017283d221600b945490ff005c74a4875802e3a1a437c01725c5118e00b84628dff005c37f483d802e476a41cc017236d20de00b91449057005c7c140d9802e0362019c0170065200600b8f4c8fdf07bc96047e983de38723bdc22f272e1dec7a047bf816245623cdc555106d1deea0d8be88e8b00347a28c7c8e833e1c2ef472387fa1a743cb471d8c463e72371c00d0e251b6e1e18675064e3fac41c86df2a060424367c16b061a07ac1a78b2e8d372cbc1e18f3b15991a3e14d8fcb05f21b0a327c58129f515a606980c1063607522a8c61b279515361e18f6c8a530f0c8e145238c3636d2290c3c3271914666478631191914463768ad289f3188c05482d488e30c3c56943c98ce215b419583c8883f4a641f08f6f0e4d104632e94bf062e441a1e4c6d910364e621cec63527390b962c086310c2d0a3e341863128a636d2133c67120a509361da905484830a249ed8124838b11ac4e9850883075344836412382460e944bc41238c3612e435f8612819b25048f48661019904861db81810759041e3fc830f2969033e4019440819b12e40828e210a9901a600b8f99124a00ca006c06909e20034284844b1fc6149472a80cf019a041c09081830482048c22a824d038a31c2091c01708da25e40c28122849b01a4278800d0a12041c22a8c6e8483005c34185810c62199c19b83391d2a531c73f83a70a9d060e067806909e2003428480cd020e04841208fe30a5e060c59a42418c3a0a248b387410e8a10ec236418380d200347f1852f1736041c034800d1fc614bc64584f10a12112c328864d27350486034800d1fc614bc278850908ce31d403484f1001a142402a80cf019a4f241e881071fc614940908b2f172a500c5b5412180d20334278800d0a12112c7f18525024207145cb858103050716326897112a1060e09080cf00d20034278850908963f8c292864d0d06199c1988b5f12e21a3a090c06909e200347f185251075042e0588666820f0484034800d1fc61494322868b002e033c14780691caa00347f1852f019a536c278850908d615ec74a86670d0a0e243418ff909da119462689c1137a31fc6468a5b173634a467081ef08e204340858cff028605644be810719aa33740198da3040646c2090c069001a13c4284846518d6005c40d87bf00d23954278800d0a1211ac06794db1d2a03347f185250c9e19140c1829100664e1c08385530241060e00b80cf051e01a472a800d1fc614bc06694db09e21424235857b1d2a199c34283890c32184435c9391233e0f2467440cd801a01a42788fe30a5e142434f8c8f18fa45e4066846518e5033634f8c8900d213c40068509089620aa006c069019e1a7c084800d0236060c0668a5915a207bc38486511c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d423888950bda1b2c340867d0d9e1924372866b0dde13c472a8fe32312045408e8e43199e21bca9c890b08da087426488ad0d5a0efc16683032a9d1b965ca8be3159a07bc18786e5267205b40848fe319011bbe335800d105a40dc36d83c31ad23f6c0b68aca8db700345af86ed153d1b3e5258a55146a29146dd8a248c93003460e8aaf0cd60c3c37786da88e30024052866b0c92308c2388a5a8c93029405a80090d9e19ac00692cf20a6203432386490ce61f8c2c88c190896462463b85610f1d1b3e52885270d9d1b56335800d259e205c3ed881318fe1f643cb81ef10ba4b04200896718ea154c59a83030c7e321c1da862309e2250436a46db83de19ac948945d20091b5648f8c8e8d9f19ac00692cf14b502d62978525001a02d4371851088e311c4aa745f78c6217da34dc367006517de510848125310c8635486c2858338d41ef9547058238bc147c179113d0026004828f0d9a202c19045238d0a3dca190c009051e0eec36686ad06421894a1d81fb128e38d2190c28f00120eec36686ad05820c8408d81ba864307ec00442c187be0b1c1608e35034a5512180cddf06010a3e004828f02360c82180c3010d8910461f1954911310c861dd86cd0d5a0c841dd86cd0cba13c427a81fb082206d2190c3bb0a12133c9db428f80120a3c1dd86cd0d5a189408d832088e711cc545432187761b3435681fb0376148c32e865b0a12435c02a88ad23e60c84061801305261aec30b4523877607ec0da86cd0a4613c427a84108a470eec0fd81bb1bae1b34356850921ae360402a80b10642199c00983e306750a3e08d828e8823532c6ef86c487931b144dd86c2851f00241dd86cd0d5a0a3c32e850903f60d3c0dd80a3058e22b42368427005e1af4180d17b29950a3e00483bb0d9a1ab414784f10a1207ec0dd80a3058e11b421383e3199d0a3e00483bb0d9a1ab40fd834f03760b1c213842b07ce532ca75802f137101de27487fa801301dc3658009101633dc1db83c90c4a14bca419421112a0c0420890d7200e17b41729199051d0f2600480770d96202c33e83b70a5e225418086812906046ca10866509ea13cc86b91af17ce0a2c09a846d0a4652c47488055074a550a180d3d3223501de00483c900ee0edc03985e902360c046268c431032311433985550d161f5c40e81eb0f8e3b4a180c07700120edc1e480730bd200342fb866b06022cd440686a51f7e1da43bd8b9a86030c0437145f7801a322c63c89550a4e05ac8e38938879301dc00483b702360f242928fe30a16401c0b58955060231d205ac00d1916315c63c407780120edc08d80771032313462186730d1620743e38c410152283c0dc9487188901de00483b70236375c2fb80770152283c8c981b903f205ac0be89550d3614948b6850b08ce02d405f90a905a60fbc18f469ba32607ac006869b190e31fc2aa92908d371a44413879f0d3625b4111826e8d372e44a3d8b928bef00241db811b1bae1a6c2fb852522da142c32e866509ea13cc22590d708da148c47f805502d64d941e8895518ea3cdc3a245f798ea17dc637469b8302446c816824d098517de335800d259d17a625c911a8a534e5491a804f84460424137400980121b2c340948302365084279844b009e14a46088c4716fe29d42fb4529801a14a434d85e90dda2aba34dcc1d0d362f8a294c00d16de2e545af8afb0cd614a2027c6cb077a3dac0278ddf0a4518363138e148bd317dc6f88473845e29da027c67d0d964d8c4ab85c2801300244e189b5245a23d41de92ad119900269b28009014a046c23984f109ea377c2f4800d101a3efc0278c23064e0d0463a848512b117a6278811b09ea13cc37185250a160c041de84850a4741642364473823600348b685090a4a112c3718c7508e625647c74473877a02a4995827700750c7625c8522814b1b3c645404f801a2e6c5c88fa118ad0026027868508e60c74052811b22da3f8c28584f50896002424289bd06033e84956800f8a4e2caa004c44b09e613d4332811b21ae11b447f8055282a1aa41de86c10d8a3ee400483010c1a223c7ba86390c6a17a4007898c814b013c342831d08e6046c8b68fe30a1613d4279844b014a12144df40a58896046c18e9365001a11b40528055282a1aa41de86c103a61b8c4c6862728d2313218ecc8b063a149c63c431d82360c72367c00d1e8a31e2239c04f0d0a0034292811b063a1b3c36a84f109ea1214371847317351b5602786850a4a046c18e86cf27e645f4315844b110a199c2b5895b023618ac2929193137207ac0a18379078216443f387e50f3e208c1ff869118991b3e29283c888e7256436943c98dc631d218ecc1d1916311c5ca83270d224d1c40e8823104e088c3c086e10f3e1b3c1e086c90c4e51046378b2f04df464c9de885a814b0034371904b1919013e08d804f0cba13c427a826f09e60294285805508da12144e085f107121584799426f935e50540f989b2814b046c02784f109ea11cc24286db0a4a13ec1e4865d09d2003404f80a5063a20041c486d50be227647938f111d9e367c137858f12b22a2c4ae8a9e8dab088c108897100d6269c28d8c4d17362fa418691ee8a3725b47ab870888e71b6c292804f09e24d94006899108e6146c6118c4d17d214a459a451b8d224ab440f8847165911ce02784f10a4a) (ReplayFast.packedGroup 6 0x14a44b383251fd604249ca822324662cf4a0b86a115d62aec38483250cea14a47f5810912ce1a3440e8771272a088c957807316662cf439794db19d205ac52f9057054a453259ed2af16792cce9578c5092cf2aec2948c9b0e12301419286751fd6042434688270f3e259c0398b3314d21fbc5a94b33a55a37345994c058cea1a3440e87710f02206c3bc88270f3e05924b3cabb0a521c2464d8c0500e6259a602d2270cea1a34413879f103a1e043b88c0513ca48ca64dcabb193534b634685b7903a207c3f085b699bf023c04592168a5314a455d87091a5a0c9433a8cfd0a4a3fac66f93709a5b2aec29486750e120c947f58d2b821234666e6800899371c2463286750d1a20743b88ce1158514a655d8709244e088c33a868d103a1dc491a81090a5218846398c958a5a117c7f385aa8a5314a455d8d1912cf19d4346881d0ee21c2491a8109104a1f643f0881f14be327c64a81ef0b6e149c4b3844b19ea326a68ccabb18a120ee08492b48a532aec33a8d190d1a207441387710f3e20ec294870890772aec41d89b518e520ee55d8709193e3254293923310761a842788c9a9a332aec68c8c509a534abc232952b1a3b08dc00b4d199576523c6254d17811e022c16a4d0f8446489a682c1f92b011b6e36d881a925315e44944d038d1217ba680d5f719ff4c3c3624ced82360ed4a6c8ced121533f6755952b10de494236cc9ef093d194e34f856f0b22194c36c4cf38cd21f6a428c4e910a133b619b8285075e55a42ac446388c607c2674c4f1294e45d266cc44b1b812c6e34f905295771a7c9194165a72a059466c941716350596540816515753386116939499bf088c08492ae99bb127424884971b1e3c243e18f0699b319d49ca86df04d2462a58fc30b163d335608f8117115d322e1258b8899131a7c3894a7594ea55941158af8980b4e5c6024c85813a0362640c801050a479a288c66d10c50fae1f5851092ab0eec4aa441187be1042469c08f11a531de1dc907686bf19141af444789ba111a3cdce550f3509061da824098df1a7c3844a41805e29024e0c57d1381315e0428de0988f0e848114c0b86d6302a315c4f30c5531161d293ee8f1f1a8c3c74c398d3e484a29ac5350c2116de33585b68167027c0594759866a1d625d2c0d3174920d62f088348c1319ac3044447888e4c5a129c26b04a53086a75957c983f1874a974c1d8cda4ea245bc6a3116d23263ad88c88b3b35cc2ce4c0582ca30e25f1cc07255a2c4258dc3c316352f0e9608afc932319744c4497192e2130406a918f13212eee31c892a973313fc3334b95a2ea3002498c8270f3e208c370830d1262510214fc29f27e920e61f883ef10712dbe3668b4787be02d2597c11b069d2c56351869f179924a6341892881eb059c07a95f695a319d45514acf8d3e4eba2e5c6cd07be172a566c6730cea2fd207ac16901ea059a565c45b09b12af640087918a5a141429687911215078e0f281e30d892abe33a8671180929de822939517952966351869f1575295633a93a6949719c45254a538a5a4622525c6730cea2fda522c3bd28f926ce4d982ce946b03741694a2592e23f8a4a6c1e1129928660b694d4941308a49b84a05829e055421249ff88b2221a4fcc62129d226dc2d249e58d461a7c58d49d58ce619c45d649d3aaea43bc36049c188ae54f24dfc51f21d618d425f42f1a3f20bc24dec68507020dda4ddc05300ae06ea447c88f037526e62bc924b087250ba1ebc117023e0f5a4dbc459136d10362d486610a050bc613082f1059d100e201840c936f15e4235893884ab47e412a49b588be50fa4d9d38f05a51e6e2968fe30f3646224d3c451110d1c8e3518722933f0eeca1d4991a2ea13744b8498d843e184a4b8c4f125a925761dd81ba92b74f84548495980aa06ea4aac1fd0369251e278866692732004459437b82b6050c1bd491f87e603621f4c3e907d6036247ac0a709b1233643785050a061154485486f89e6200448584670a1521761678f2b05a5206682185048faf248c2728efa81f70e0407d479b88a2242a28bc3ed0a2d1dee27288e28c7718ec31c80d888e30f8c23847458a4e2b823a0c6a11e891c8e34f8c388dff04c401946ef910a199a372c3b52a2d1b6e3bc918a8dab12f430746cf877a02a40db44db8c6638e426d91348a331d0489a4299a3e20a62288c33103ca078405b837e8a0f4d241bf425b8cd64862123ccd7002d06762aa885c814b149c3cd4077833a14fa004c07724e201dc052800d0cd6204c3f286a50eee1da441690370012096c52d824717d22e6c19295770681091e5cd89c30d0a0f8c77d83810e0611c461183b9166a256412391910a31096e03b825b0149132622581092871096e006866b10261b843f292cf20a6149432385910dca112c1f18efb0702189c32083030a06142c210813704b511c634283810ba502d67ec86c280ef01dc623800d099101de05a8511112a17b4365868108e20034367866b0db61a94409880d0eee1b8436a8a8b246a4e5c0848a7706a62b442b78f370896141c03b8ac88dab0c3ca598fda8d9f00345ca8acd0cda0c3ca078fda8a2302943678471001a1b54288800d20a63e8433986ed15911b960068d8520a51b3e0048a5b001a414c3398a508c930c3c5644471801a11c462384c9957a1bb45bf44718012)) (q (ReplayFast.packedGroup 6 0x5ee0968249001e05ec22f868922c64bdc10d8e1482f7003c12484f1025a0ef431095311ae205ec720851e82f713c422c857b264218847b4953105060a1c36a80330a02494c0bf817b03f20ad42a7421ba446003e124821b001e01cc33a89f194b2414a3c6c46b08b2221c019850102fa3f5236ad32113fd01be2bd8e7c801f09243c6821b009e1b5491185250cea003c03789f0801f19d4346881d0ee2505c00746d58492086c027878d24461b524f2c1f119aa546236ac675141201cc4f29052843704b422f868925ee086c2f7417b877a0d3ca6b958102fe05ec0518e1b1dfa1b523c6c78d0e1237245c78ba30fa7117c769478d825a117c5c745d58d9a3d9a2bbcea920a509261248eb708be04b42bb8ed30a4a4624a318a5e8aef19d42ea8eb708be09242929189025a1a3440e87710f1a15dc33a868d103a1dc4a0b94a520a51e3633a845f0a4a4624096878c8bab3adc22f8ed3025a2aa4346881d151a1f4c22f812d1d9515de0f886610aed092675b845f0baa3a641dc862103e219842be857f04911f4e2888aaa84931f4c12489249d333adc22f812d1d3219d4345881d1d963b44759852d231252943894ed38bc64da274cc6690d2220747698e991d6614445884ed390c62aaa492c52d12493b4664487089d971dc433a86691d3248d482981090d421a7c74d4eb797ba00349194eb58d1a20743b894330ca2414a759c22916d53a6e67a8aea9d3331bc3ed4e9583ee07fc7104535876a0a2429a4e8d850e3bf48758633097d3a0e60f805507a1340e68192f69c2b17bc30c857b1c2917560868e8325ee086e2ea821a9cfb0cdc73e4e878c8a4842742c00d20a53a0e0868e7fa5ee04b43448e0084b347e412c89ac8a0f141c8ca4e7da5ee175438f4e73a3f251122d4c5ef0b51128625080089c930a1c29a4b27964e3e52722c0bd01920c7caac4e279c4e199a720ce1b059e037c16a4c9b811e022c05e80c92a8509260478c9a843f1984318841f00d617c47ad824908fa4d3c14686a71ede087a71cc68501a60fd405a4e2784422002035c06b062e0b92711c6310a3d3886a988e1a923f0fd448f427ba06609ea28cc5810a312c9e1878b26843715ec30c86830c62086c28c4e1faad2062236ac61d0daa1ab270dc6370c6a036236ac0690d661b52195c32b292d385e7a28ae088fb1a0c31881d30d8611f48684e158d0618c469d8db51ede177a347d1f10d1d384e36683e52a152c9e1858b269a7718c4509945b1a752b463398ad0900f19a4403421b8a3e25d42f18a13043511f6318858108f911fe5ca85f088fb11fc26e8727269d0d6623e83589b932d049d69498940337240964529940214a2707c61904c617548064e0188be17ba6fdca6b03de319a539c30d14e506760f7819c9be31a843518b169bdb0c2c3c54de181aa061a6ddc1c923a13476a0a8d1d1fa936e63148c389b5b283426b4d9da95e20326c7c01d015520468aa88109b0b384431e4d83a5aa1304a1a80d5231e152a3efc66b0fbd360630a860f0c6e4742121cf5d04861b0a69cc65b0d5e183a124c2931f72034c06b86370491180e3018d389af3118467a4d718aba525239dcc1f00a20f4239cc73b0e711b5659e808f01621b540194d6d88964a226b5c6730ce232c2699ce551a6535063238c0498a315ac6284d3f88963eca36cc6d909a134ee2c086310d063d6c03586110b9e514a69ccdd30d85347602a8d1c9a6f112c2ec4d338162251a2acc3af0ab234c61d481df075d34be0eb87929a3b505405780c1031d328e0c084f7097a153a64dd52d059d314630d910d05f6183a602c66b26e52fbe0178bee98031a843518c3697f31a843518c3297df12f4a9c4beb896e44321acc47f0b020d62188c2cd05ae18741884be38b6a328a0b8cf1d1cfa3c0c79c8e1302e237ea5ecc61b09ad175650985d50a3d2f362818eab10012e567c385c512e92d4e07294f885f70bec1494b3d8c22184c04880b084db2cf49408d7904da3b1a59ecee11b063ad2151ceb11bce0a8c76c45c98b921742599c2b327412c9601c80370001291e79e863f1e39251687691d7273923e604884d2904b0bd431e47d988d6047c67a4583a75a1a32294c529255d0c0627a83008a533aac232861f29b6136402980172a5602ac062944686af46a42c188b2834319c43398c5882cb216c446926f00760844047805b087623e4449925326b904360868b2502ca14a45ec804f148e07bc384846515862fe41118527014a4a0c1ab8c00821b05942948c0702ca14a40278a4717b21c24956810d0a4e2fe2086c1ef128a252434889d1103a2094413872f0fb21e7ca7f84010aa6074416f87010dea0684086874317f24534052816b17292c96294816517dd013e0b2852917f2059429485270ce61a2c40f8bef0cd2013ca948073179a1a8c406404f82ca14a429386730d16209c3cf8bef02ca14a45ec870917c64c7c0278b6a95873aac957904f022a0474457481b844625b2294c1650a52206c34f8c891e864d2c52fca4b20a5259e68e9518903714a40b28c890a4e1a7c0048dcd16c604246db452982ca1a7c29441a18d2220743979283255606823bccf430e2514a6334880d103e1a343398bea82cb259c55d85290e1219d4346881d0ee2209c3cf881b0ef21e040b28b25282e2b0a4b3c67515761a3440e87710e12) (q (ReplayFast.packedGroup 6 0xee436683df0b5a1b8c555869f0e772b4482946e38cea1a3433a929d246616dc08486a10d3e112c74d45cb801e2a9c91986a30d3e2adc1f98aee844b00d4371929316c2172c1128b7b2465172e8e48034844b00d43719293001e1b3401a83b907be16b4371870916c215bc1ef838b053a1b3433a8b411b92472c7ac881d089608943f988f717461a0c2e586c30c4e18e43c593f5001247b452981bd837a157a371c00f0dc647243918acd20a51b8e1dc86cd07be16b464f869f24662fb2306d20f16e116b61448bbf139500d601a85ad25264ab453c45fd84ce2a522d6ca8d0b5a2bf22fcc52715fd16b6115837a8a2b0c941938a9a88ff4ab482986a114f910361bd905304561a845804035801e145477d85ad15b2003c3138035081a191423f88b704522cea206c00f0d12189c01a840d0bd618c43919052881b48bc206403596062ddc18580348b5b248c77d86850766260462293928a2b003c28a459b956e491455345158a2a19d45f6451595b22e8475a8b3a89cf056c7f1440d801e103455b447f96320c2c403440d963208a4685905287e70a2460f8e830e76006c00f8cf507ae198c70f899a87af04947a984be851f0a2412095450dca137c147437b86be350482943778c96200c3b8943286eb0c2c1584299999e07e4236426382a2142a124c2652ad905de0fd81771e3e35ec025815112b907c60fd801282ef284c131897304ca007401680130d4e2cf2014d53f1419003e00781770af20a640f88029193626dc1ed827508b24c8445986211b660ddc1bd82492af61c4c12e86870cd23e849fc905310261a9432386730fee1e242fd8c190c4e439487f898907821452124c57903e21164990837504910dee2bc932108b20ddc74689b6853305dc00787d307ae15e41f98525081a0a641ed837b0a0613cc28589a512150dee00781770af21f4c1eb83f3081a0a641ed852506f655ec01483190cd226dc40690531f7e19cc7d08c1911a6519c44e440d82ee149400785790662469c20685ab0d4e1aac9c0850b283a046c894440d801e4efc1f681770af20cc4292837b07ae1f4c3438669136e0f6c12e827506fe4fe403985a91d0a4d244098647283a1fdc2fd86a90c190fce0bb87d30dc50f5e3e992f72a6204b431889b7172a43fa1bdce5509e246244e689b686ef395427888b286030edca0c41a1861e29ca0bbc177136a06820bbc1a10052003c3448d0306020ef491689e508d61164442868506ee0f141de86210bde096493094e90cc222bc443811702ee1a14a5b837b07e61adc35a958109ce0362180cd03034201cc00786850d1217bc1eb8525081a0ddca06840d08d6046c8b686610b4e1a9c355830126990dde22c846b1caa22141bb43d78d1217bc68181a100e6003c342847f07ae11ac22c888506ee55ec3894377948222bc4a342f19f4624ca12cc25905e107e608c895883430ddc2928e7f03f2166c0d041f9801e1a149df81f9034339fc1bb85a9005206822d4c6a10d3e32b20d0c6690d4a414c3cf86730ce2068453187e915c50dde348881d1cfe19a41bb8c89241e30a21bbce7f001e1a149df837703f30cc4278906b128e510c2be88af08d607e21bbd4650e2507e64858cf483ab1a141da83ed11f6506209ece7306fd01be09e815529e100d63518806805307543e9803503aa01bc22f83770c4207e44f2802901162e2a1bbc00f07c601bc0078377212a209477d437783aa01bc22f80350776003c03986cd0d0a3bec49187d71c72109c12180b50c4e157c06482ff09e21f648c48cf504fa389c2928109224a0c8c348854f103a12a43b887f306861c242fe85f90ae6434a13ec66119aa142201ac00f07c6075422f8ed300de003c1c0852d081a09f41bb8621006a07c213ec27d2972140a1bbc7d71df62094491907f06ee166c2af44e79ff25034273459b944a3f8c8c4843b12e1075600780fb03a9106e00d811f2829097e1dd8409083638bc0dd811704bd09261ed89b683ab0754037800f0b3615e42d4831503e244f431083b905aa023c2bc81f10d0e4c8422c8375110a4c5412445a98b3615e40ea806f001e1a241bb94d307b6480c4db85ad0d5611c22cdc1d500de166c007403593b600d22cdc6cd07c61a1477d82f51fb110160fd842a86eb0a1449c41d5801e07541f18efb080a108413e928d0b8e0dd47ef8143026e141223fd55f0e250f6e19987ce85331a1c7db82971eba0a6406b898886ef1a1c19883db13024e4c7db903d29e90756037800f0d1207541dd83770c420b3c0fc83810bde4c5493094e9298600d21bbc68903aa0eec037800f00e61b341f186851df602d4356824301920bfc2f783d708b211ac442837687af16a433083d70a110dde235859b1c4d0756202806f001e075436683e30d0a3bec49187d7016a09f421082ff1f0200d41bb8fdf0b5607143ac44058702003a124c405082a0dda037ce7f001e4bdc344812d08be15ec22c953108d611fc49c863121fd013e1f186850ba5003e124806f009e488c00741f98c420eec0fc400f801e01bc12489b500e62c543bc406f8492003c096806f08be2f143c68f430d211e3635186d58cd24142037c12d2a620edc8b1806f0f19086e35086a3179107e67b4955713ca1164235817b050a0b3c202859c82f721fc443880100661404522400f801e09240bd9223009d) (ReplayFast.packedGroup 6 0xca3fbc4470b1a00d42db86cd0592267a3e7c61d07ae505415e86150c22137ca5f477d80624cda3bcce1b0dc91db6823876d06f91d663bc88928b6f08ec01a4549a7a2284c1f045158a5a21bc3c8447f8cd608bc7aa44478a2a11fc22387a90212163468c451588fe19d43ac868d088e04342a485150b6e19d434688270f3e2074335837b0fb6088c35080a7170a1fbc58045b79f66112c2db45158a9211fc33a87590d1a209c3cf8447021a28cc28a8a3b0d421df228ac61b097203346da85151a7e4b422a4c75908fe043422386750a92371c82945499a6e11b223fc75908fe043422387cf12da088c3018549014f186c1da828907a2029c0508249011621fc2ce8d311072386c25986128a934ab458686a10a911f3e3e7821b0a9211fa3e7c60308ff1d64086844716ba11fc5ad87cf15ee0d4c0668a55246e2d923e7c30d145e07bc31284008f330f442cd80a710fd1de6148859c8ab30a442ac47598ef21d6434f85488f1b33d450291888ef33aa458d8759888e1c743ac878d255a1de4084854908da4ad4a52478da55a111c366861b22ca1e6425c878d1b6a1f9452592ea8f3337c42a44759888e1c2430d86cd22ca111c754868d103a1f843ac878d89e212e42ec9539089600b462885908efb48cc5174779a55a1ea458847598cd61f6c8fe8dc7045e37c2066c4b9024a090433080cc8e77189c13a91b48e3f00bc0c445cb90361032223c40d04460dea206c00f088e103464f869f1e8a3242206c00f088e172c3428a5d006a313c0f78c910a4e213405289d10aa632641e086c522f61b24354860b283210322e5c00f088e00d46278a5d17da19d408681ef0d1a540c41383c30f3e309c1f992c1167516f66b5905287d70cdc1f5455188c2142a223c5cb088e4a4c23683830896042467a94650b79111e2e592ad0aa20fcc23683830896042467a84468b97154401a8b81146e07bc312871f0e121a7c2e5471f87e62f0a312c6690bfb1e5c3cc8e870fb516f6829867315a915462fe85510b7a180e236883b070517f65b886a30b973d145ce45bd8a921a846124447966e19cc223459ba2c23f9496e458788da112ca1c87128b0b160445945518d461526236838309921c4a28aca3f0fde2c1223fc6a30aed11b63348d2d0c8e191490c4447a55a48dc59c440d8e2619142de44098ab612ec39c440587e61c221c1c3831b6d0fae2c4871e87cb13c45f743db88ca2f321cac58507b50c462c0855085731a9c69c42998cc2111a124c58717d5089633690c6843f375c447402580a20092091c3e3137902fe04780be80d3235c03440cd824603320bbc5531d1101061998906806b00d407d86cd001e00d41dd8177043e0f7c11291cf0d1201041888409062a1afc35d83bb11ae2eec2f58f330aca3a7a112c21f008205dc01a83bb247a089431c8249113108960078035077605dc344923d043e01041ef83e70bd625cc1ca82991c3655ec112821f0082003c01a817707be0e541f382b8872b1afc1f291c90c7a0b9626f917a808300d41dd8177043e0f7c02082e5239e1b34188cf69058e018c0db42e5801e00d40bb821f07be01041f383bb0d9a0ae420242259e3e089215cc40b133e046c59780a329963084a75802f0a5a11b42844299877607f445f809d2176018e0dd80f72995010610f83df07ce05dc007803507761b3434491c9148204d414c8315239e01044b0855b1ca22262020d1cf08120a740c885eb04ca018c74f8ecf1de63cd47238f6705d6070415c82c71dfe37d4043804121090a6601a821f07be0f940bb83bb0d9a48f414c868312c2156c44c8c77013a377c1884299801e00d41dd81770d1248f410f83df078217ac1328a4b09e2092444c902d02d60a64346881d0f022ac41be8a8c85333c7c6bd815d22d9092604e899e843f00d40bb86cd03e23da4163899e82ef003c01a82e5001e00d410f86890c6a18c431b829907820f7c20881771552152428a868d1fd62074084878112aa29e40b5869d072a2ada0bbc5eb02ee102412442998c6e1b340f8831b01be267a10fc00f006a087c17242259552414a10fc689001e00d411283eb081a1af41ef83e70d9a157c84a84dd043e292c2e5854908fe166a10fc21f0531172e2f582651af6012c4cf440d806a08941f586cd03a64d54337840c849309942f582490efa3c7a206c2650d12003c2f583df0b96103423f8548881b003c01a83bb07be172c0fd840d045a3b3c2048d7b009605440dd45cb97f2414a1f5c6cd03e21b1c83f90950abd08960078035044a0b9631285d4853336d430182e4849317ac1244225801e00d414c83df077607ec1f586bd044915262fe86a3150d0fae1ef954907ca0eec36681d326aa494c132865d0cbe196c2a48f670c0a12ec110841100d2026c08c888e853300d436681f10d9a1b0c32d86c703f6046c1dd895d036a001413b8616844b13c4404829927e500d63668035077208941f586e30eb2172a371c3b92a9611c21f5c6e32526089401a83eb07721b340688b7b0b973bec31383b90b951b8e1128efb0c4e00d41dc800f07d616f432285cb900e0c0c91e84708b7b414c3518c2687d71f5c4918efb0d0a0f8c1dc86cd2a0a552c4c0833127260fac44f8281126644a42138fd901c216f40b18d7a844b00d41dc86cd044a172c371873b0eb3034452c46e3951a)))) (q (q (ReplayFast.packedGroup 6 0x83463c8619016e31ec00686270a3e09d428c8b2b061a099c63f86cb1f9a0f041fe87970d5a1e041cd90e5183114661068c791c3230641068c790a3e09d405b8c7b159214641e08fcd18fe17bc9cc92f7103a088c6ee45198efe4392106c58d001102de05b800882eb1a7406740b782ea189c1068b91016e2b242f08c7f06ee2cac2df8803100a1fcc40f868d0c8e18c463e85fb04ea146460c83b52831146605b85e118fe05d43138ac917220ddc59586210a322a6c82245bf82ea189c32081750c4e2e4405b8ac90bc231fc1bb8b2b061e488c62145198eea1b84320830f1f3a310a1bbcded06ee51aa05bcb91041a1a1c2bc81750c7218c428c85bf06620fb42e891a70bba3edc05b941906021aa489493808b7f2cac0ba863118fa306456485a5861616fa28cc20d0af226a44fc420d841a2cac5648bdf001a2e44097c66d025d08365ef820d0bc231fc5a0881d0ee2146411193951721146610685e10ed631fa106c62117be15e40ba92610b4a53a41118b91244e31fc33f93ff137105d60ba8c7f172208345958519255a31e228ccb91041a2cac2ed86190a3e09d434b86870a322b2412282290616487ca3b87510ec51a5e5c8820d16562f7c34b881d0ee2505c564469782ea31fc5a08bde841b176c10686830d2d08362ed861d00122b241068c191dfa2e443438519048a1ca411190450eea1d4c9338271061e310a394c5db135226dc09646db845a487c3b18fbf0fc650cc32a87f88d2f1874a2d8a130a31176e56485db18863bec2ed8c430d2e002434186cd26a24d5436184e107be268a34bcbdf0bb6310c5c8824500121a0c36686990d8631fc1e086db1681176e1878b9107f219b400486830af21a6463f810d0d2e2cac3948c190bb61e54acd830f2a9e294401d8c6a8f2b002434c8c7f0d06003436483c12ac1176e00483f90d3231fc08685db17221a0c2bc872918320c9c336954f14a232bc9a3822309f231aa2edcb910d0600242bc83f90d3231fc08687291832188413a9315269e176c7c387950ba212044c88c4719b610e436480d32516157c111854f02d64cba3cac0090af22e4434183f90d3231fc0868729262a4d3c310866d001a035c53c84e10536258436482110d520f049c682d7001e02a45284729801226a419883210cce0a144d94697801215e43418c7d17220a742df8c1906624d4c19086671f6e1c144c845bf8452538485c9466864350641f6832082eb1a6400440c7818e05d2065ca45019505d63658ff30011032e560830b1645031e063852f09e61974330947f0bc250bc27a86650d2e142c35381750f29031e06580c709e2197436585bf1f0248b41db86810b85171e11b823500650d7607592c285ff2c9403a416385fe397c0b185c706ba1ca25bbc067011240ba5b0c6a709b123ee47d9565170e08a45914b5b9fc6141428584f51a39269e3fb810c88e7269c2394b3ba912426a59bc6a11ea92c7e6618c0304962bb258dc52726dd0a3e1da86cd07be0a3c2d64a218bd212e4a888a208e77095439d8f549633266c331812489af08d430f84d7121634a258ac61f264d2c461da80cd0af6386414493230492167443f899b2ad23d3c9124b0384562ab257ec223116d268e4d1848095df19b49534ad9818603041fb4ad58b8a475a568c2231557413c0074a9b84461dae3b5800e95031c543d5851d2ade4b120ecc1d903b64d8a222c44513a529fe1878b1e94f3035c8454a75941a12fa539c26512e63f3252fc3351f79297627e84ff093d292ea9185048e0b13943824a45861e0c3453f4a41850a0e5251fc2d500420b5a51acd85273915fe310857f046a16aa4d9c661264220022ccca35136513ee342859909f528963658f6a9443187c2bd812d097236020cec6a1033915062a0855e940b12e4a9c49c1938215fc94749ff8ae630e24e0c9c112163a8a4f2cac3001d1bbe3398baa8bcf13c49e4942488d313747cf43e58dc251aa1b4c5e706d10956900946a841f083c12a41c589e218642bd894707ca0714442445788ae11a444244fb88d613ec22c86ee93b717ac76449d1876a50724e6c3190be23b224dec6dd0db1269e116822b15f5013e1dc804e934b1c2411689a492b7256c9f0822b16012696384822f150126260b68bb88faf1f5c2af892292e3047c82c850892bb047c6bc495986624582145c33112aa0ed414583ed0169255619883ed22c1250e2ad80d89273149c53d4933845e221a483c3330d0a3fd409148878cd6221a34dc4f10d36241c9be89cd1215241e278869b06ce0cc41ab48fb8b1a29d247bc28700d10b4e047808b05a51bfe3438885296e0de412e86fe90130a1485447cf8c3a046c1de943f1012258c23084510cc213d440087cf1c91106e051841a91a70234047808b21760b5245fc11b1a0922ce33288188d3713c425a89cd12161a6a26bc24908aa12dc15e84d69147269c451476d8ee21e043b6489d82fa0eba447c4470b1a523c0044069a4a601a22efc5df0922176a443c80d1286301241dd367031d1fde3fb871d10750cee7c488db06762832437c801021520ee22381fb088e1fdc366880b077620ec213907f1036175241dc7f7088e1b3440585d507ce206e1dd811b133e06d426794eb0a111dee36683bb07be2f9c14594490ef61b0a409c4e109c61b1a147c28f1dad201e51091b50522) (ReplayFast.packedGroup 6 0x121c77585c91bce225c0718edb136e019c46480e11d16038c76d80832b8e1bcc49f4961841a113a44bc5c91bce121c7758307018a030c05e8d7f012e3a2c41e8ef3112e25843dd8ee892c314942a98d13085e368c01b86e90f4a4a4422748979db63ac44d4906725551eee24b85a10011025e6f38d7f006e270437b87bb1f4614cc06092b9012e498c4b045c9890e0c1c06d8d7f09563ba42e48075007222ca2e4c6e7060e121c06e84ab1dd23a2c06f8edb1dd6019c31f8ef51de6125c464855787820fecae38421130912ae06e8e8b01be3b6c06d8d7f1dd6019c06280c3007a1f0c03a85af0dce1bac3d0863f1dea1afc31e8ee70be6070cae295ed1db2182c7764487860e031477984910b9243b2183c0c51de2158477783071dd63bcc2488ad5090e26447c943079de212ac77680c1018603142b28e8b106e379c0728edb060e0a7415282a11d623b6444b89b6860f030406180c50aca3a2c41b8de701c235fc01b806101ca3b6c2b08eef0ffe1bdc3d786eb134601e44d483070e86155c87a84771dd216bc2d084970bd912ae2b28e8b01ca3b6c06080c3018a20dc6f380e11afe10cc4fc87ff0dee1bcc3d787a10faa155425549f981860a7415282a11d623b648ae85f3095a1eec375830b00f127063758da2936f18fc77a49a99afe35dc5138eb0934750c403c49619c0a238c77647018c7e3b6a0a3c7010382051c715493fa572054c70248f78aca3bc2471c191032a396c07b92ca91931afc77348b38a023812457c66b10592066365867d273a43e436147958d96202a194c3090452207419488268ed753846ec876280770ad401d45e9837209d49ad438f8bd201ca1a2c61d077a0b5c84680a311ed0ca63b087710f3e0ac4a19834720be0ca481c426f8ae636e20ceceab1381013e0278c69068a29b45e0866d0ed6330c1378525033a32da137cca5009e0d14536876b19861a845e0866d071e31a41378c3d105a4e347e483c10f2a05ac8328cb68f2b423c1da9195116621d23b5cca509e24d7c64646a989e2423c40c88c8871f2bcc5ab834514da013c634838f03de417a1c7cb57178219b43cb8771286619443ed4345994a09bc61e838f00e6013c6348b57061a0d14664866b076e17a46618bc11d421a8423f83910d4a09d41e0877727650e3e1a28cc9071e1aa466c8ccc8d533294054838f1782013c1378c3d076e31a414485e9049241a41e88cc30606016c350839107821672276c18104990e3e9378ca4868b09bc61e834500e654a46524345994a0d1428f826f187a0edca1482490d6a4a542ce434584ea32945e0866d009e31a41378c3d22c62d5c186857b0bd2413c6618223166d09be652826f068a2f0419386a31fa2042429488ae868b0e3c276826f868a013c6348bc1064e19b435188b70d4a3f44111879f021209bc65244ed978229b4276915f02d605b466184f112f23292276cbc10cda1a8c86c438f809e31a45e0866d0d4609d41c784ed271a29b2276cbc115fa0d141de861d178219b40278c690d460b3c1818f6c871f09d41c784ed068a2f0445b822309f23292276c04f18d20d145e0866d0d4629b445b88172a9e088c39a83031b5d0d165ab876b178102d62788a04809f13b45e080b50f2a013c606866d0d5230f41a28a17194a1a9440687770fc6238c666923515e6042499f8d291991238e8b082890dca09045df865f234a137c45547fb84822efc98944ed816a1e543548c3d068a0ee434f8ccd0d9a16b205ac1fb068a02d418986a91c6a30f205ac7950d5230f41a280b501aa05e48ca95450cbe0a2431e90fc816b1fec3ca804f181a2f04192866d0d5230f41a28a170d9a238c0628779199a02d434f865f0cde13b47198cc3196e09d4275932d0ade0f1466447fb868a12a401d8ca48f2b1aa41ef8c3c8d531b341a29241068a4724354477f89d61fea354ccc91782333475c87e50efd0d16652804f181a1e5466483450d461a7c61e86a919990d165e083251d4219ac4068fbf068a04246e68c8c8f2b2d5c0278c0d0c3e1b345e091650cda1e5461e4375a82e08a43ba876506e91e56351880d1f7e505c579477fa67e2bca3b5c795116d013e3bf8c3d178219b43518f8b009e2d5c3bf8c3d17820c9c3b548af99921bb4579484b8452487a027ca170702013a3cac22915e51dfe342898123f24f023b5d43315e51d4656e8ba704522cfa2a2c545127d1ca611d80350d530ecc729467f8cfe3be22e8d2950ba11a5e1d983312aaa11c22fdd3e90bf519fe2fd8ea727d22c1a324d07f266917ee5788ea716a916fe33485be8bbb0eec42545db8ce602da2e8c61f115e41e444945bf8d4a4ed482941058c4215ec8b18289025a14d40828e8284cf0ed428c80b4816f2e441338c43016e2f7c34285bf18320e0438145bf84ce310c05b8bdf07022b241338c43016e2f7c77d86271352013c59583e5a8ce0f943ba40b78b7e02dc59545bf84ce310c366820d248231e228cd1630b5902de05b8c7b07362b221fec2232182003a1cdc30b04964134a0b42679592099c63e80b718f618a4336800d25c1099e1068c79016e31ec133839b18fe19c4346881d10461dc43709441165617bc97b8223244e41145ef895518310e6e3248ac904ce19b4006839b04aa2caa1cdc0b718f61b2c1cd8c191b861a045ef439b841a31e430c916684cf)) (q (ReplayFast.packedGroup 6 0x40e01e8e0501ff066400840f989623bc2079c007091d01e6777803d1c0a00440cb8e5b096201e2070c5611ddd00460088d7f007a381404cc03f221d00460088099000e430c77940999de6026400880071eed026604c88291afd026614e8093000e02648ea82a280233ba401e8e05299a1bdc38791b900221b5a05dc48b1f0d02666bf8eb11db635dc83d40979f0e27bcac5849107c1016e27280d880b310cc5bb8dab095a0b6431685f31dea1afc7ec403d80b63bac04b8439007a3bbc02c856121d23bc204bc03d1dde016c7759189012d01e62b08ef080b700f4777805900f202da02cc03d00b646247778059012e3baa02cc05b007a3bbc237849f0ace016202dcef3007a3bbc003845b09fe114424d848d1afe3bac02d8de712c614da02dc05b00f3144c71581370b91016e6d186e70e2a016c77685670ac23a2c77881370a8a01e471540978ace15847458fab1de100f629685011dd2054c6bf803d237e1ba43d2927b089a3bac2188f871dd901ee8df843124e501e64588e5a80b742746d1405982963a2a021c62d1de900de0a18e2a800f001c7788043000e3bc418380c50182030c41b80e51bce3b6c01b8e0500b21c9402d829d0542232476c8e5b03960874149819701da432a02dc0590dee030406180c5106e379c07087ff1afd016606080c3018a20dc6f380e1138235fa01bc0c10186031441b8de701c235fc01b80e500b6001c77883070cbe199405e80f90346396c0e5805900f6084c46d842d00f250dc11f82390b1a168414e8ee922461bf42274079860e01ec10980c10186031441b8de7010603846bf803701ca3b6c03c885f0dd20b7c16d86f51dce3b641d08293053a1ffa03dc0c10186031441b8de701c235fc01b80e51db635dc7588079054a1ba437a809880b3039476d80c10186031441b8de701c235fc02b80591aee3ac47748079054a419c891405b800e14cc8ba80071de201ec02d8de680f70c1c03d81911d7a3b9c08180c1030e0e9c76c80071de2074404b8edb01c635fc03089c12b89025e183807b0322040c0608187074e3b6475e8ee719ca001c77881d10542025c6bf80e10085025e03080370e8501ee0038ef100f6379c04b8e8b01c203946bf8edb0ac23bbc07981431c5602ec71b80ff1cb502ee01b806101061c9480c86eb0df202ec03c8305012903fe0728edb01c235fc464882881e7001c77883070396073c0e88e5b1c563b9c1b5919e812f001c47b407b800e3bc402dc0dd008715947454007860e016c7458071000e3ba404b8d7f237e00f437386e90e421bd40218e5b00f6533439e80f31bcd01ee7d1807b1bce0c1c0038ee9012e12ac6bf91bf0dce1e8429992df1dda11045e991888087001c77480971afe46fc37387a100860c1c060810303124c344c2407b800e3ba402d80971afe46fc37387a100863a2c18380c1032a01ec72d8eed0206062429992de812f010c003805b1d160c1c06080db1bce025c0ca81991cb63814081818902a64622021c0071dd2016c74580ff1cb6059c07180db1db6379c85d80431fe218fc77a86bf1dce10841fd82df130e407a0b3c0ff1cb606440038ee9060e016c74580711afe46fc01e91110dce1cf46f3872101e7037c76d83fb1f463b9c2998c0b02e603cc71540ff8322001c774830700b63a2c03886630cbe199406180ff1afe01848df91110dd6379c06f809d1db640ec7258ed881ff064404bc0071dd20c1c02d8e8b00e2038c06d8edb1bce533437c873f0c7e3bd435f90a51dcd001e183805b1d1601c40038d7f01c6036c76d8de70106025c7778ec509323bac03380ff02ce054c70281b3007e232404a86f30aae1edc77382e10665059e02d8e8b000e35fc06d8de7012e3bbc07f849901c60c1c06080c302ce302c75e8e2b1cb641f449f41679db63a2c7738421149d03fe0cc88b2812f016c2e44071838607047738c0b1c55001e02d807101fe001c0b3407b8332238a003c05b1d1603fc71581c100e201841838ec51dd6025c06f80551db601ec3758e4b1db208740b48089010a3bb472d8103000d05a6038805b1d163b14775809701be3b6c03080ff1c56070402a807b0dd605a4773836f06671afc77a407b80e20c1c4d4807b042646b20b4c07100b63a2c7628eeb012e037c76d80612b8e1b9c4d487bb00f503fe038806100b63a2c18380c1181603fc09a8ee70666268c702816900723b1403a8eeb0dce025c06f80071db63bb404495c693470c1c06080ff026a02f402c888508a21164004405b93463ba405e80c5018620f476d80c1106e379c070805a934702f406280c3107a3b6c06088371bce03846bf83070cbe19944d18e5b222248140cb829d054a381475880f900ae236c864842d0b1a3bda4d1c0c10186031441b8de7017a20f476d80e11afe232490249858a662612464c3070cc6197c33280c3053a0a844644985a5be3bb2464d03b1db101ee6bf8da300f6379c06f9436890f12347794307890e3bbc1838de701ba1722183c9a31dd202f4062830701862324745883d1db626146bf8da3240a1b9c14e82a505421e847588ed90c7e457477a85f30c1657b477649a3817a031418380c311923a2c41e8edb130a016e6bf9205053a0a941508eb11db2016c97385a11de5238e4718e04930b038474588c9890e225e2b38eee8b93159c7454487860e) (q (ReplayFast.packedGroup 6 0x3b242cb8f59071215c41a480671aea057424a81451d8e3b0c2898e2480cf16bc3e191bf1d861b9c2e6901310623aba02cc04726ca08ec18c80cb00b2019c0388389069201e4740814d0282055c7018e251aea149c01c900f025501e69b2804700ce032c47d85fd080101c6065823b06323afc47d84010f2e347c3ed40678ace0162030c34906ca0d8c771901d1e2501660658047063201642f5806080b3032c18c80591e223c3429685f080b3032c023831900b217c4030cd270e2501662d787131a4e349424b849102ba348469180558f86334a023c31904762c9c33f8d0926ca1a9402180470f3e1d543b4877716aa2ef457892c104e60ac41a381ef0131011e18c823b164e19fc68493650d4a1b4c021879f0eaa1da454c8b07258209cc15881ef2221010e5628b8d0dda319a01ec5d509e235c4366880b03f6206a01bc6cd260d00460bb8ead18c1001e02180070022121c7744011807a38140088d7f007200dc03d8eec808700dc77680431dd210c40088d7f041a3bda021c007087212042708ef101c2001c21c8481285a3fe40218e8b0176050c00384e11de23bd42d78e2b00aa011c38040559dea00dc77680891db2229c1738a1d0fa218ba023c00709c23bc471581cf002235fc77a80d501ae01840218e8b006e3bb4044803d1c0a011c37386eb0e2a1c84841835d1dce0d24207847907ee12bc72d4047802235fc01e92551c09004600380f3002200f42854011808605647454007806e3bb40038eeb0faa1ed437880431d16011c01e8e0524aa01c2003c067008e010c745803d03ae001c4f18504800f3bac0338eef008e010c7458011027e35fc01e8e05007201d437386e90dea1e842878ef100b23ba400381d7040204c403c8de712fa01542678f9d276101e60218e8b008e075c77580371dda00f47028f911cb6376c9314071827e35fa033c0431d16050c023401180863a2c023814300e235fc0c88eeb1dde143c77880671dd600446f3805500b23ba2033ceeb1dde143c77880711afe052c0238101007a381401c819100863a2c01b8eed1dd610cc03380890022379c04581a51cb603b402c80751dd21b9c21e86d1040600ca038c0431d1604fc023ceeb00863a2c715804700e2144c0ac8eee80e338ac01b8eed1dd61f5401e8e0501d600dc776843300863a2c00387ad0f621ee47cb84ad02564b1445894c50be60d247788e5b1dce023441588a70832466c1d284130d7a1a3a023ceeb006e3bb401e8e051afe00e402391310fa9011e6bf8e2b1dd6147477880431d16076c01e8e05007200dc7768eeb086601d437387ab0f4236ac9318047095901660218e8b03b600dc77691bf0dce1f0c3d095ed25be011e314853328ea3bd2021c565112e00f47028ef100fe35fc01c80750dce1c8438a80371dda01e477580670112040c6f380471c5603ac0e081270f6e010c0f081e71cb63b9c1e690be808f3bc402381031bce01540458059016e01e477580371dda10cc01e8e0500fe35fc01c80750dce1eac23a867700ce149404480071a22344c0f28043037e01c40e18e5b1dce03f48cf882b06e63bd421f85b10066080c36880ef01e21f042774043811600dc77684330f5611d40338089000e1edc16c80d909ca010a03fc04700b2001cab14047806e3bb403c8eeb08660164774807f0dd2025c23a8067011246fc6bf81470b5e00f47028047006e3bb416c862d1dea139431e85f3001216343d3409780b200dc77680791dd610cc3d6807f807a381402387a512c1016602c84971de5016677480371dda01e477584331de612746bf91bf0f861b9c37585af0f561e8496f84ad0a6618a477a86b90d6613940de805880f303a42708481088600f47628508806f00f470280371d1601e407f8de680f300dc74588f700fe3bac01b8e8b00f200f47028f87012e124c24889ef1cb635fc422853307c23e9a03fc0371d1600f4702807f1dd2344468981691cb6021407681bf0326043c0a980f902ce024400382d901b2079c77382ed19ca0b7c77a8edb0c160adc6c7829482a700f470280371d1605a472d8193037e03b404280f902ce054c03f8ee90122001c6888d1324de06d41db810f05b203640f38ee705da339477a860b1eb9043e2178067008e1edc81787490e161e8c3d7810f089e42641138d9c82d309dc07c4167806e3a2c26e88f682a703e401b8e8b00f200f470281531dd63dbc7c38a030a66124c72d88451afd054e0a98d7f009644bc07c8037007a09dc1a7415380fe3ba4217806701f2154c01b8e8b007a381402384a91a22344c8df87c30dce1eac39090f50cee09dc72d808501da06fc0c9870d02e642fc36893f709d60c9c2ba8fc481f300dc47b8e8a806f01e401b8eeb1f0e03a62488ef2815b14cc263403780f200dc03c80bb00fe3ba40568d7f237e1b9c38a86eb00c2001c9628ef104ee0ad472d82d9010a071c81740bb807a38140758036815b056403c407f80f200f4702807f1bce02ec77580110332065c7458e5b02b235fc17f86e7028638ac54080f880ff01e42968007099647cc02a80ad087622b401e8e0500fe35fc01c819100f2024403a86e92016044407480eb01da00cc7158e5b29d2077427d813480ff01540038079093201fa03cc07901c23bc203cc03d00f2379c9f88317029700f428241379c361efa03cc0791d16) (ReplayFast.packedGroup 6 0x1c4c32883411da111d6404807288e707d4009405b83b6016a237ca1325fe0b3a227c67d08890b2e16581ae889b47145bc42659e924bec1328ffc888716042e28f6f0c1d110683f8112887b35cc3fe40f5880e03d21b5c4c12a710d3613292ff0845093e6b28da70a3a36820e6c2e9039a0d343a3824e80f3149c03c40e9a11e14a4232861f023a4624074407980f2149405b836b2a2a16a4220857686d701e44d38bf5157632ca03cc43d021201e41c1870880f310f408e811b02121494334869f06d64dd46e082230896205c8298383081a462439a867312062ea451c89d5211e23341ca888504ba01e4142812316e63fbc5c1436b86d61a7c21e810920a60e0c377436b8d3e110c292836b0446149c82985bf13aa4d2c5ce4443887a04241c18fa0887b149c05b882f0a4e02dc2928fe30b5210f41118442887b373421e85251fc616a420680730a16552c23088a31482161c2de443d8a4a3f8c2d4843d0a4e02dc6e6840d044620bc221c5bf0e124dd45d5443d8a4a3f8c2d48443089a3d142c3843d17562b841148b42889b110c292916d09ea3f8c2d484851e8a161c64844438a4a3f8c2d4836b136a088c2df8fa088830d3c1b5443d8b7e10ee377905285e31a141da941d07da50649c081e105e21b0a219c8391ff910be16d830b28e110b635287df0eee541a20dd2310e11059e0be82490e0e02c430d81670b39104e1178772881f3c6426043e18cea48421e6c6290d3e24dc82589c509d63c121c7c57b15550dce7df881f12260d021b7d22300110db600687130b7e1494111836b9bca003a1aec22302124abc007424d876e13c488d887103020d7421d9435049a3f521b2c6a7147e535a1aeca0f071d0d3e11185be866707940b08f770a15000e00185f6844f1b3411341b3aa6206ca190c67316350c5e1de841a860f1a1419043059d5634a217fc3bd11a501ae188806a800718cc00142ed929a36fa175c61d0a690b9e2bf896685cb25d402342e187023cba16fc3191e1d0b6e00482db15862b1a16dc22315160b6c16f8a9f272a1ddc336800d0d490b7e1c282a485b70a947be852f05490b6600685be81db0cc407685b2854b2b4c151c00d1e8a02da150c0b7064e19cc0368d28852731341868b34851719b44068229267509f619b885c84a74bf40c442398a5e3f8a113c3b907be1462109d52916210776365867d0515075ea4c87ed100a51aa0e8c68d103a208c3b086e103973d042419440838f024c5b040bb8c621a0c01b80ba838313c467a88e70bb206a44bc41bf8af6186400f846b264226fc09691d11b02035c25f41bd856a1c9c38241b381da04120d2d189280a33d20d1c22d2716165a0ccc7190c9a1bb20cbc22313c906561c480068327140c285866509e6156448541778ab60b920b9c6ed15d905a665f822d15d9059e35a861081f303e45894159877203420a9c6a10e25051e22f814682971b3492e41478bc62eda0a2c6970fed04fea6785a682570cc428341278afa16aa089c3dd24b5043e01f86fa82072c3c5428a71045e2a9a080c1ef11f503fe33f8ece81f32c0c60440f3a51e1194755827c81771b343188e1303a61a0c05d40ef9b0e003a076c57b024a08d411b9533097a00ca05cca21017103a626c80ab26da1342070c673163612a47da40cb8496001a05dc5790c32388c32791571eb638b48e88cf113210266335805e812f0ee4921847080f70ef405485e909f101c633885830b71019e18786ed296a19343fc4059845a1bb4328927e80ab18a41879014808f0c6411d805500f6011c02c92ad00fe3afc1c48349139a3b244ed93ab00ce165c76091cd25da1f9c246849b0ce61d547618d75151e11dc13887b30f6a0bac80486f106d9019e956807f00ce15c47ac85930ce61f9c3aa8769151e09c4104921e80cf3afc1c483491d9201c432386730b261f9c3f0875510061904033809680e33afc1c483491d921a343c5882300e2019c3a9809784e62a3a03fc30d06162a2203dc05500b2011c11d831900f601fc75f89db1d920e241a48097120a3b1c323857102ba47343c580671ae9025e94985f880ff0c3c4b68af880f725b4537405591f60154187830d00b2011c53d807b0e82256a03dc30d061e180c537405580aa01640238079255a196202ac07f008e19cc18c8059012e01543c586270132291c78685eb0712054403d40998a4e011a04bc52d00ff11cc02c407b869201ec030849e80f711bc03f852700f24ab4116893880f32a3c1158afe80c3112c2364055808e1a34413879f00b21e2c313823b063201542f589db1e2201841c440558f16189c9b2823b0b5e01c402a83891e2233742938f3080ab1a34413879f0f16189c02a8f1100c301840ab815d1d2e159c78e40619c1a3c441a48d991d4a01843738e3f00f61c54523881502b63a5a02ac3490b5e1a3440e878b00f2025c2d78f4500aa11b204bc3490b5e1a34413879f012e149403d8099091a142a04cc3491b223c241b282531db9025e03f84911a463d1203fc5af1b2a3c5c2e682531dc101ee47d8525273e058203cc6270936127424a80790a4e3fb203cc0791e0e3c540a285131c7501e62c790990f5a1ec48058f9700f201fc0a28f0d1a3e01ec704407f9c7a339c6fe807b8a1a203c077833d022501e62898e0b1e6220540ab8e9280e31a3440e87e11d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e748ad896905e224d491a83ff02120f042979363292652c444a8fa31f020cca0f3c317035a1b2c04482ab03ce263c7a387cd0f12459c25841e7835a0214044915103de1cb439a8fc90f3a23a429e4077810a0224041890911e224040f784eb00ed077e10e81df035a1b2c0f388ea843b077c0d683170d9608740f38952843b08740d6823922a207bc39887370e6a3efc3ee879d246a0ffc08483c126c6154c95b94fe847306b436581df0556459c3408920843b077c0d6802910ae1b2c0f3c3b5053d077e01481df109e0d1408482390359077e0ef808501064544487872d206e456c0d686cb0d0223920efc1ad00520c5c042808310b223c48ad87870e6a067c0848238836319ac35241af84464cba0d6c317134200a443c8083010e06b446f916b03621d9a0d6c1af143606b40ef872d206e106c4bf80cd139d077e18b89a10052454443c41af862e268401488790d3e06bc4f041b18e6a45420d7c66d1235060e041808722d6060c7e4875e835b00a443c8317134227ec8a8808501121cb47e483d683071a840428089034e190c29f40298052246c0c189fb0d4219b47b1808520ca279a0c1c0290306253c0d6851712fd06b6014891b0cda1a8c86c915a834f020c0438398830700a448d80290306237c0148089010e069c50d89dd141654a44e741a78052069c4bf832522c613b450589fb0d420d4c3998679035723b48258fd109d24f3a0d3c029062e268433680850d460f0c86c8cee830700a418b89a10106021c1bd84ad0ee900a618b80290d960aac67b417f9e423a741fd8f0a81b7021c3b0916a805708a44484029895e020404280870cfa1b2c10e8f1902fe00a49b1939d1c22036c735818315b200ac2b28e4c83070fd405740db8c16090a057c08101b20d240428087175e398c41b80db01be0d8c1b0874a805305fc10e84af0d9619f40428087034e02bc7e6818300520e147314183810e02147328baf0c02181c0d781831c9a39841fd895322d223c2014c029175e566c3de94350d5a132c0d88508815f0214043817f095e08740d38baf015e1afc73681e71e3219f4040855f0356112404f80d905e618fc73041ab85320214043866703560d6c73141ab810e0214736953f0b9e396454b873313de16d473340af843a12bc0bf81a70d7e0a6404380851cda079c5d78f190cfa02042af8979097a06ac30886670d5625c4057888515b106ae04280870b02162439989ef1cce16d4a568e58834f3c64365867d0486182c7e681e70a82374a0bfc21d0d9619f4257817f0486182c9ce8fcd0832374a0bfc17f043a06b4365867d0d5a06ac0d38277098226ba0bfc21d035a09dc78c867d0102020c0439363273a38440ef860107ee467441d817f1bd20d6c506840f22fa0d5c31e41ad9e321b2c0d681a90d5a1334261860104ee4e7210ec269043a077ca759482843b09a4257821d0d9619f40428089010e39a41218fb91ba60be400e82fb273a263430d80af09e23e8a17dc089010a021c73484af04d21b2c10e86bf1ebe39e40d78e4f1ce20bec2b18e7685f7021404486951cf509a6257821d0d9619f40428089010e3f342228e691cea3d6c12182fb1ebe3eec72e8211035e060c72b8e4f1cde09a41fd8890888b4d8c6ef9482843b1b2c33e80890106021c6f58c57048608749b18fcd1bbe3d7c7dd9024843b1b2c33e80830112021c6f5824318ae3ee46e9821d083237e49048df3088a28b46fb83191baa14746f78a7f113513060418087070a37a225fc99b05120ce41d683f1026d12c64a9915b11e112be36583bd053d12b63b2916a87af0f5c29f44ab938e52ac3b1441ba2b6246a1ebc4eb13cd0c5e18b927113f602241eb8f4713cd0f5e93886cd0556246c3e6878922b645944bf437ba82e22d21a2c9c922b50c5e042808324e2246c18b897f22b61e143c387650e6a0d1443c819f0556042467a837b1f3a237a1bdc083010e271c5058465139d0d161dd86cd053d0c5e36683b3053f0aac356420d849a0832120c2890c3a090435a8612847f198427a84f109e608fc1eb83170065071ea3d81c71e8d0936223888f134e09343fb82838b1a1a24023424d877a48b43e7422b868a0a0c04e855d1285071e0b584a9163101a61de8345137601a20a2c24d19e90466956829f0d2220746e2822b0ec20514236871308961a8408c8b75170a2e7c4478685060209d449881c722d5046614f87130d3e1c24236844b028a3ecc08c8b80821721fc0854119853e1a44115881d1b8a11b422587130d3e1c247d98645104e1e7c98d92c1078207ac5b888fd1e5a0edc65181190eb108ae14f822b083611b4389837b08961a7c11187091f66103220dc15314750a7e115852714721634004806180c250fa0a2c22b0fee4ab40a2917901f628e20a2c7f71df6189c956881d0fc21fcc41186e10c820a7c0a286cd045637145b8910914610a7e384829f083512662c6804684574ab41bd822b08da112c24c44a18d42371c34b87ef170912661118191081a126454886a1093b3d145474499a3121494389869f1f661c220cdc19b0f8a14ea24bd151109d12562ce871f0759124e4c48b7c892341cc16b423f806218742c48490842b187411f821509230a1c240448f806621fc94f448ba78e08fa243c5f10941121641e81b6890318446b7861488f32b140f78a2888ef) (ReplayFast.packedGroup 6 0x20742ed868c810700a4038881d010501de038881d00ed01c60448183015625540388077805201dc34640ab80e21e04014868d0ce624048ad8964811301c43b080290556020e346867311a101c6041808900e21f1c3978183005600a424b84ed1202071c4844089810601c43c08183005600a40408085010e23ac6b4839711ca0c8c3428dc503be15ec55593210cce08d4400408380e21d840158083010e45ac45c40718f021d840158083010e456c038808922d6230a044c08900e21e040c180af044602ac0ef8465025902ae03880af0f02456c05540af8f02456c0148771068e0d0408486550c960a7c7ac81de811301c43c0915b00521dc40c180810112230c0578341272a0c8c490896d03be15ec0079321046a20043428666815f1e048ad80710052088c00781df015708b444540898f021d840c180290106021c4e3824303be088c1c740718f8e1dc43b08083010e0924057807104460d1c1a081090cae33d41578085011202aa038c0af00e20924014881f0f8e1dc43b086690106021c007840d26b2036c17c89c7108e235206dc3b70306020467a81811946047c08b887f20ea00ca057c071049200a43b08083010e02bc0078239138e233a057c44b0ec2088c89b80af08be036c46540af84862362038c24900e202bc232823a815f1dc4015807104460d1c08483410cae09243b08083010e33d405788d5054e2282057c7c7010a022429f4071830609243b8807108ce04b49ac80f709721f1c3b080850112020c04380ae81ef1dc4233935903061f1c3b080850112020c0438bd900a233d4057c2f9138e02ae29f88d480e3060c30d8071096e1154268407181021dc401582eb04921d8439787e10306020c043813d0caa01c414880ab255e005c22580af00020cf42ca81a6815f02040c180710522005c9578801010a022407e84cb1bfe0cf472b40ab81020bac038808103060a444854071864a19540148183010205fc05780ab175e03dc0588033155601c415c40af830602040428089010e39a488680f7016102ae0c180810966132c09682b900e200cc08b80f701563ffc1d880c3015d0ae6179802882ff0c9432a802901024abc0bf82b90996005c03882f3911e24ea15cc089010e3aec19e8e0682ff020c0438de3067a0002038c0290306020401683eb0b120e5440382450e66189c038413d849200ac014877107f21a241a18109255e011a07ec08103060a4401984cb02fe0e7c1d2817d01fa420417985850572196c09e42b983060ae4333417f805602140448e7114220e940be92d702fd0bce0158029111e454443542eb8cca0c8c1a181090c560d9c43f42498056209c3cf87710306020414482eb04921e640c183b5019a00ac179828904460d1c1a081090646266c8b08d3107820ffc0f5919304a50bae0c1877100520ed430e808105d613b4356840d04464f241a083231336061469986af0f7d0bae01588270f3e1dc40c182fb0446166c33283230cc60d0c17589f285f7060c3b8802905e61f1c1a086550cae192c7ac82f9810a022429f89ea85e704141118347068204241918305055b06cc2d942ab942a00aa06dc08301b600aa11cc7610056020c04381a7a2d623620c1c239005200ac1fc810d03061a4440e872f0f021f1c8a8839310e6145c0d3418380f200a203bc183005100ae014802b00ee060e33a8673125d01de01480770d1900ae01480770056060c933868d0ce21cca134c22d265d077e486915b12dd01de015802900ee1fdc0ef82690d9a0a7448a8f9a853f0c144af42698be608e634f81e70051077e01487f7103a1fcc3c08085010e077c77291710e66189c11c893b11b20cac3668683260e25ba11cc7f3010e02242ff856b00522b443b88761048608e445e42438106021c15741df80521fdc40e87710ec2020c04381df1292281c46e8709246a0d7415741df80521fdc0ef88d9117a15ec555881d0ee2088c11cd3951171077e01487f7103a1d840418087055a0abc1858223114a06b605d8e7e80ef00ac40e80770f021a5c0d68dc511d506b6014915b2526222a0d3c70922b625ea03bc81d034e1d840418087035a22049118077117106b640e81a70f02456c41186e10d2e3bec313888b28d6488c46141a78f0224348ad869712dd00ae47881a7118e020c04381ad103a1d8401582ae834f08e40d381de847300a44ce821d8d3e079e03c8712834f25540d341df835a20743c084b0835f26cc8d341ad80521a34339898e834f23c44938029021a020c04381ad118e069c4cb857b07c21d8c56882ae835b249c014810d010206b44cb81af07c21e0c2588b11131506be0148085010e458ca948953035e003a0d6c029124e19d408680850112111c346881d0f021f1c25884ed132614fc275898e834f020c04384aa830701e4348407786160ab2014c029062e2244014831711e2060c4938077118e020c1ba41838e3606b2014c077030621f401491510e6a1e743f44183805207bc18694110106021c98440298052213c33683170052216403b8849035a060c43484f10d960aac35683bf0112021c0d3869f10e6218425c8979073e346a0c1c3170052216403b8183109101de0d680290112077c365807710d2213c4328f4705561f343c4915b22ce215a03bc1ad0d96077c18b807703ce264c8a881ef0e621cb439a8fbf206e)) (q (ReplayFast.packedGroup 6 0x321c00689770d2e2f841f0880c827b04f44bb817102ee05fc0eb934b0316069c111822901de2aa44f841d7806a088c0d3c1a7244e1ddc10d86a4834f41149138bc882ff05c40bb83b30d9a05fc0c58229244e32e45b5418b961a489c3d4822302123734007417f954a0ff491341778ad21f5a0b8cb5115da05c477d86270d2e0f9461b4171815e013c9a58c9c827b04f45a88aed197e0c2c36d82750d3a1d3ca3b824502e2300c58f93e3198a18c41ac908682e31b6c13a8981186e0c9c2d283cb198a499c027413d827a256c4b6413d95ce2d2c1148377244e189c77d8bfc8233041c5c98b9f02322ee4548813d291e28ea09ecb8503de189470e411997722a445cf811901f617743fb8bb282331b3485b8a3b17722c0408c830b0c4a2ecc9a58bb50ce20f1c8298709094203bc5b28223049604f2083c10702e21b2c0048c6d136211940bb952b136614bc281417785b6187c2328d5b19062e4c596839b0d022f820b8c6cb0a563fcc6ae8171170a2ed4548830f02ee2dd46e1868116c905de3658ff3176a51fc5d9852b152235745c2830f02ee52d4944844b2322088c1da81dd1ea22d94a108055080905c6336852b1aba1b2c7f9947f02e20c0c0c1817f15ce2ba433b871b154a0c9493f82230462062c96e81a6831714ac3658ff315d251fc573856d156a1a8c903825b25a60424428417f861e317c62e83cb064e0c940bf4183a8de516459041718a5635743658ff328fe060c0b8818b18be2c841cd868117a9062ea3f86cb1fe614ac6ae818302e219f4a5a818b169a32ec114817526661b6c2cb87f90c4e330413a844b0ad61b0430b82990a05062e29594b528fe1b2c7f98d5d030605c49c28b4b07361a045fe417182e229f20c1c66d0a5635743658ff328fe060c5738ae9157e15b4a5a85912322112c111823103160ed40ee8f51154a508419283f3034f0f34575418b83062ad456b83270d463544aa041838a5635743658ff328fe060c65d806718bd060e2958d5d0d963fcca3f818318ba1c6c5fe8dc318660ed47a88c9883070f2c9c28327064a52d40bfcc1303ba2f52083c6cb175202dca3f852b1fe632a46ae8cab0ada31540838ade82ef0e34a5a8b8482e32b9c5748413157d050e2988d5c827f09c4822820b05d20f64214825680e307bc038413d861641845a04133882a0c62096c4911f19045e93084630bdd044e0c48251010d03f62f585ef0b42127a06dcbfb15ca0e6c5a440af98062bb41cd8b50810f1b3406d815901b61a140178683010e1b3432e80e5015e1b3418983150c7a03642ae86c681cb156ca8f86c680cb036c38e80350cfa00bc36686830cbe1974356922301a20b2415f82c50bd64bf43be807900ca07c42138d8302b6219c0b840db8d9a036c072807901fa00d48608dcb001103f607282230cde1a3407bc81d0ee211da072c6cd210200d441f823a81b719f43668683009e036c840883f26ca08ec33f85eb1a16367465040db8d0619f4027868501ca036c5568a9915060c9416d874d2a2a2bc206dc0db01ee2db40eb8b0681ef1a7c07b8b3f1b962cd207bc66d04a9039602780e50c52036a072c62915e9036e607870907362d62057c42701130534273402f815e022436686830d0a0d34212842301ca19f432f865d24461ab418d909520fe0bbc17a806503f6187c30c80d3006a036c0178187026654542f740db809e187c00384890ea2260a069cff722820daa057c0af0d9a1a0c342834d084a19f42f58f25028634ba057c0890d9a1a0c3428423084a19f40578c09155a2db411686ad0bd63a3c76740af81ca07ac36686850fee2fd442685530d8e45d40bb82f51259022636686830d0a0d340038423060619f433780890aa61b1c313878b014b013c58f8555015d022633e80db01ee2a643428aad0d9a10942118683069a0224541866f03d6034c0528007163e03f49cb8af121822b7207ec67d15321a14556832509d61a8432d876f0eee3074304857315e22bd430c8b5281ef1a0c342867d0d9a0d3400380db084a07ac044866f01a602941258b6d162608a407b823b1d9a3e0435c8813130503de33e80db0d0a1b348608bf081b71a1433786830cfa1b3421281eb069a022442680d2814b19f43428683009e03dc07e80db014a2ba207ec0a5176903de0528bfe81b71a0c33e804f014a149c5048b4c81a70d3406d80d3009e2b8c5a28bad17ee08a491340d38d42414c057cbfb01962b92044c6cd0d0a1a0c05787f701a6488c0448cb081b732ac5f980cb15bd034e34280af0fee1b3406992230d06022465d40d3815e07ac05240af8d9a19f4341804f2446022633e86830bd6022479988131f0102ae33e86830cb618842d58e0124c1022633e86830bd63ccc35c88c0810f551c00c4085a89225441d9915281070eec06983dd02f2044c0da81b71176478caa2401b8316062400d849481030f7c1dd86cd051e0a244e586e5013a0eb40f08e1a80f7042403d40718fb65242020c30b0e7500ae70d86bb03d100a6014802b00e21e5c40e8691008201de2b38400808300ac186802900e220743468673008223440148071103a01dc346867303060214043895512ca226c4eb82691201010604181830c3200a4038881d00ee1a3433887330b0219bc0408e231b6a0a1c04485e300824d2c09f84db125229d2044c02900e2) (q (ReplayFast.packedGroup 6 0x1e32008d223033a1b344f2818b002213c47fb914101a63784674401193ca067491193c9044613c4334942520de1a1428f86b91d2a00442928691103a1dc43069395208a2f1a0c5c4f11ece168c9f9417582ea2a220c1cb6d04962a620b4c479009e092c5ed81ef149104f62bd8aab044627540e840a7814e1a845da9515172d029e334880d103e05bc5a08b6880cf324c5d6813d0eee209c0338cb1014e277ca9589b324a21494348852f009d04f6053806719620c14084834704462b0a033c067009e05a45d640678e36019a090c27b13e9019e0cb8c59175a0834033804e814f2eb40908cb1168a065c62c92ad009e0c340534121827a2d140c58a63034e2fdc0cb8c5915c60c245d6866d282e08a41928fbf1c6247bc0c18847078230bc13a81211955062e571818b17ee069e1b480b68317065c62c81ef03162eb20cbd271032e32c409ec04f027a2eb20cbc04f175a08340b7881d0ee22b8c11690450d2e30ba033c06715c5062ea0b919720bd01b61928675244e088c007806d255d05fe336826e82ef08a445b417599162d720b9cb6304962eb202bc057284904ae11a8a4080ef01dc2bc812a82e31994191887b0a1101de03b81470e121a7c36a816e80ef01dc93380790e122e44339952680ef2e3c34480770af22aac3438fa102e62bfc070817082e73aac2bc8aab09ae3b420b8c5e7160105be34686730ce205bc0b98bad02e22eaa0b9c68d0d2205bc03c86710c8a05cc6b589ab069e03ba0b9c69100f2149434492670c623b7c0b8817306222334143804682e705bc3468673192105c634880790d1a19cc0a380b682df16340b7868d0ce61a4403c8671175a499c3188689008e3bf44818525119a2e720b7c6910d1a192c322864702de0d0c264825a82df1ddc0d84169a5262b8a0a1c23b081904fe30f94de827b04644f2412b95560466111810680ef0a74023866900fe01dc40e87610fb631bc08c800d04ea03bc11182a880ef1a448bc8b830c4a01da08cc64518de05bc3c541078b7e19143289034805300a43a440fda5f211ba078d21505fd02be2f581430bd902ae125830f1db9029e34e81750f2e4082040c3c9088100e6a04814a802b046401c80150102018405380ab001e088c05782d8819f04ec0a081ba815f003c31083b519be08dc11a8abc8157029c1da8621010254a4055934b19be084c086868507da50648fc812a81570db408c40a7823202ac05389b10542306a055c11918da003c11180af0d1a20743b890451849029e31080a701560bdc9a585e3083d029e03c8691103a1dc4053864b05ee0d041118db2815f0d4417b40a7832e029a055c68d103a1dc4077953104460d1c22f810905cd029e346881d0ee241142888c3480c300e400a8107023225dc0308c99015602bc65e8955014e343c5fe40afa62232a2055cbf91e8a32a2030c00902320934055806112aa0e0c236844b021225ac6e685cb047e1422030c0612af601e4a5d4061849a02bc03085ca815f0ed4a0c828507da35cc311838308da112c08488f5002d02ae08c92930d4652ec2938ade8103046491183b90d9a02ac11183b9010102ae913896d13da11c45fe40819ea200d2022c0fd0155005601c8119020e321c00a8081186e011466292bd0d9a25dc3ed86a50fd61ddc1788c03064a2bb46709499068232fc02782230fa502060838119190e011495e8cc512ee20343f18327116e3f441118081197e4cfc57640818c4202ba022c9fd008a32fc02c8c0102e501661ef80810ff50116011822715fa30da00ac107190e00e408c801515da01640228cbf046a08dc64e852d07b501665768023197e011602c86ed009e0d4c6004015820e321c01c8119198a005465f804518c62bb4187891d27c64cfc31487e70f3e1d543bb8e1d2092070c09f4045820e04646438169002b00a466292bd18c627dc14e89770b1a0d4402786a5105a09bc3bb8275019e1fc461b88c5076a50646018325272a01549d78937008a081c11980f1086e0052067d2bd0c420c9c45b8fd1044602be0848c94807304640838977027a05c401c8c8718c605dc067817f0316178c28f8975009e47e4057868506620fb41bf846926a5062e22f8bb6819f2d446318627019e25dc3b887db0ca250cc576418384323d020bfd2bd16a201cc0388a6682ef041c0234039827a00e408c8171020e060c0bb82a504520ddc1b992270c4e1d8c5f082a904ea0c1a0bbc047030605dc00782231fee05fc32285be82ff003c111868d0f1620743138761055209d44df8307021905de9a58177044608a407781a682ef4d2c91382f70d1a1e2c0bb881d0c4e2afc5ea8761060e09d4425417783a21a3419481a6807304f40b8838b02322cb459081771696060c53e8b3926962d343389399078e1b7c40e8823104e2d3c3b887530f3e03bc70e82230386489c1b8834704e60ba401c83d91ef601d20bbc13d020e12620b8c107023205c4023817f0316003c07781832696069c0bb8b4f078e2d320bbc22902ed069e57583c715d1062e0bf8b51186e318c186942b0ed6008c662417f844605fc5a88c3718c6411418687750ed61d9437081cb198905fe111817f116e2c5a0bfc22315fa304c0bb81d10ce630b20bbd57b0b7d05c660d8119020e321c0bb8008827b0464083813d190e00240b88c1b02ef065c45b4171820e) (ReplayFast.packedGroup 6 0x13410a8167091d01a61db808b013a028c25f817d02f204da013c3bd211a08ac01340658e461f6a031c40d044619a43ed81071b8d016e10982ac80af013c707818303290116008810c8083004c0a5402b8cb6197c015402f802651b2015d1610d76456200dcaad00822c4a009c01300360224381401b87be004c1d9808680270f7caa383b303fe07eca04927100260044366801b0cbe38cc7d481c9031203640168813052a00bc0ad81570056129463a402b8d060114057401b87be551c1d986cd28921b0c5d2805a8027004c0ff86830d9a18c4361840b080e0f7c76f81d30b02384c0de892a8033293452140138026006400d802b00221b340ac8053847603fa015c019002617aa00dc019002617ac20580130d9a006c363815702b62044004401b882e102c1c081f703fe10f470d40198cfa00641c387028033004c00c80af10d9006600d81d9003207fc70d401b9aba004c7e6840b11063ec2009c6cd00263a547e68407107d004e009801118e9004e0ff8e95244625d428f86190d9a004c7b3840908221b1c15a828d0f35004e4ba851f03920ad49898dbb004500460099223002600ac5618011002600ac2ee801b0a52015c27e80e88023004c015801b0d1254c405d80111df618dc50091eb0246199422b80570a11004602983df00360044366808112a1014e00981ad0026014c2bd80bb0056006c7c4861f0bba1a2494784650bde373427e89bd027d014e01580132a62018c4008053027d018e009857b0036450c333402b802200ac009800f1b763fdc4df957b03cd00ae366801b005601cc21a83df289200440f88fa3063500ae009800f00361b341ef86c32892551c1d980110d120bb47d489e91f5e199419c80bb11522edc7fb89250bdd006e0098683003639fc00880651b763fdc4df865d24a2018c009801b002201943418e7f1b76147c0158e210d7601a4071815d084101a634280130d06006c73f8065002236ec28f86bb0cb63fdc4df8063228200ac09a8e210d7218646c084b313de1974034813302aa09e407340698842037c26c85a12005018e0098683003639fc015801100ca36ec28f8e211fee26fc06e813e8057004c341801b002239fc0328dbb0a3e3a5400d8013002201943418e7f1b76147c83f80c10d721aec0319141031a54c4210802b029204ec959406580c6004c00d86830cbe1b341d983df1f5239fc8a086490225018e00986cd003618647b3401b80f219bc9ee86850d060044350869f18de5294a318cc107362baa009c0650fee006c00981f50d9a018c041801117f20eec84081e680c71b3400d801307ce11cc2db8069133d004e03287f70026004465e81e68027006c1dd86cd210216dc00d81fb00c6006c1dd86cd2ab6004c212889f013e19747b580691445027e36284e50d85018e03181fb0035018e1ef83c100ca1fdc00d83bb0d9a018c05482fd159a01e4345881d17421db46134069858600d2031c01b07be00441dd80631c5d019677d83e30d0a006c00886cd0baa019403486971ebe0f2477d83e307761b34728801320fe23cc06f825e80d3248c1f18685077600443668f6b0fae0f2401a81e1059206da032c01b07c61a141dd80110d9a0f24212401b803605bc40e8011007300543508cf280371fdc36680110012006c01c847d155e48dc00a403980220054350866900f200e4828816e8073004400a86a10fee2b349ee401b80720f7c1d9801100ca27a4034801b031200b40e4829480d300e403289e907be0ecc366864880cb1ca401cc6cd07be0044032868312a21b0c17880390c4e1fdc56680e480cb1b341d983df0b5a004403286cd07663d42032c0650cbe3ea4719840d166600e412940658d9a2e945a3403d887e36b2008c6cd013e0ee47a8809f007a01a403280110d9a103497e877d19d60564674409f802201942db80b50fee34ac04f40b5807a019400885b7096a1a141f18efb1caa13c448380b507022334485836700661bfc52f40b589e21a1418e8637016a0f54098833506fd027e566809f23f64daa04fcacd1756149ca9387090012116c0e0403d80d215742ad801103f6027c078803d0b6d03c6078889e813f1b34034801101f607ec1dd855b00ca004c21587fd113222fc2db809f133d01a603286cd030e050c0c580c105ba00440c38143029e062c2db81fd0182235c1dd861d113e027424880688317053c46b86cd113222ac363865d1ae2386a0a7c4bb22e61caa0a1c0110d9a061c03281430d8a0f9c16e840d0eba1b340ac81868287053c0a183b9010d050e0c380110cba25040a1414f830e19744a0840d0cb6019400883e70d76062c9c88853029d062e36681870d761ce432e8941081a0aec30286ac830f210c032801112461fdc391818b0cde061a0c5c19700ca248c3fb80110d9a1b141e0818a832f248c3fb801100ca1c8c21d418b8e4619a4352878924660df45e5418780f24f720a7c23d030d034e22d84d280cb0f7c36683b300ca1b0c31380112aba11c43fb8acd01a6052c072c3030f15034e1d983df2aba034c2a1815b029a1412069c0650ba501de03b85ee8023395427886890d9a54544f2818b032e00442d08cf5231205540a7811525aa034c1f383e32afe45d435e833a81a7168467a859f244613c436680e508424f9c8e9813f0bde4f4406941978d9a0ecc1ef91650b46)))) (q (q (ReplayFast.packedGroup 6 0x16ec5d8405d901a1f8c4168887126603e45ac83250ca5015e6658bbd14d630ec50c8b5480a7005435081e680870064021948f1b9a014408480530086372c00a805d1b9a015c08486a1003201b40708b0b05162a8a02ec0431b9a0424a4780511b96005400c805d00a604349a58e0f01c20e240038173151d0176008804380a23734a4781091b9600540218a4316fa2ec424985bb0f9a1cdc0cf80931595010e02e80431b96116c6e6805709a212a429685030cba13a408480150bf601ac04287c90a71021622d805709a214b428186650cba372c00c85530d9a4d5435686c5291218d407a807d082101ae00a8403068e1dbc7e485390aa6487202ec45b1b9a015c26884a90a5a140c33081091b96005400c934b209e013c06d8223068e1dbc7e48f468087015c22d852d0a0619846e6811d291e01446e58019077e1ab402e934b01d2413c707838920de001c28f80a50d66010a02ec04700af116ca7b85150a5a140c2748dcd0212523c0288dcb002a00642bf8f9d00a6017402b808500d62f3c33d8c30810b292433d8a6480d705b40358bfb17b615540f7819a80d719ec6de8c5a80bb00545218b8d16fa2db45d884930786155447740579b960054028948f1b9a042422d94f70a2a15fc7ce801900a6015c296850309d21a8402e8bcf2746089461f856d050e4f44027405d9b9600546e68109064e179202bca6b1bf62ef47e08c3a80a709340308acd17962fd45b3852724910146a47801a80870e2459382de804b45e47e381c68037372c00a801908b6006c12680450c3653dc01291670426090403084a906422fd2012c01900360114296861b08b6136422d850309ea19848c6861b29ee014436e88070c621b6200dc0251b960054350801908b6014c30d94f70a5a37340c988cd02120ecc1da80dd0c62010c0278dcd08b6186ca7b89191b96005435080191586383c1c480b900ae088c003824b0cda006a029cdcb004a005435080190a5a3734074810900872ef49d78c08804b372c22d858d0a5a3734281908f0cba19946768085008d006622d852d287e373408a8503211e047432e86610cca006430d808710de2b2c26884b3004a41c43058287042e2c5436e86d9152e499c02340258032186c5658dcd023a14b4847845b0a060454a1f8b3d004a1b7452e80ab094d009600c861b1b9a116c26884b3159614b42818661010e197433280a100d61b640a88139123e0de200cc52d08b650fc07480190476140c33286610cba37345298043004a09741ca8b3b01a60174a038fff1fe6030c7a7804727260a5a012d08f022a242c01288f880870064296845b287e03a402186a70d02011c2f5838100a601e417040438a5a116ca1f89bd09b1006607f845b0a5a423c529862309b2024ca1f8dcd0a06199467680e90212010c04b8018808714b44cc4019802a1a849b28019102e010c39a934281ff116c52980150cd205bc40f884681d333f407440fb953a074453840cd819a06ca058c0b107a1039609581ae81bb1624016801d1dfa201c1df40618cea0374346881d001219a46e591ff00c1037620682230692111c9138ba0817300245568a9915ba19b42bd845d162a02e41118aed01ca4e5205bc5ef251d02ae27190dc80ab4f14556400981560022006c0b71c39002606e80090cfa044c0068d5b106a1a6480d85e10bae26e2006c055172e03ec624866d17ca0374004800d01fe295c038852f166233f463840ff85b601545cb80dd001a04bc5988a2518e102dea87879680ab0154055c71b01b9015600480fb015602dc67e8c41001202ac05b8cfd05b60c3c5ee8dc300aa002405580b719fa2e3a02ac0dd00120154365867d0b5e02ec1e08c73182e10d413340b78a5e0372055c0fb001a048c07f812301f603742d7800d05b629cc217831905a2092c0038d0d0d2a3b84a4e8afb01760f040988e29016e251428980aa82634d8c09d81e51fc652c2091c0fb01ba00345af8bd1161219b48e187db0782200c7e68627024503fe5bf80ff1639048ea3582da8227002430f8b8f01f61aac35380090c32460c0898b1d189604c40918c10826303ec08980dd0012186435586a7230604c45e88b1d001a03fa098c6ab070a508a089c0dd0cda0034a4e81128247169416d41138d561a9c00491830c3e2ca207fc12f05b503ee93880dc81630274051895906620fa44cd8f5302fa02c2078c11b043d038ea358483243d03761518b9b18ea03c452d80dd189a19b44e1800d01c6308c352879f0ed20024a948b350526470c96083c103d603ec0848aef04520a9207dc3b7037606d4049817d22d60ac413a822321521742071c0f114b60024a9480e305b503ce2f780f281e30374626866d001a1f6c3cb87e90549037e13a826e81bb002406f857b01ba308c5cd8c7515fa413a06fcb9b01ba308c1b78b3501be323a06ec36f166a2e6c00691810eca03c406e8be881e30dbc59a8b9b130209d442582da81cf19b49cb80e59f7e211a071c1771669037e2d282a481bb04bc15240bb8cf241247ee8fce816b29bc57c87e91455029e52a80a702ea074457b824b14dd02be7c3937681131f6c34f81070e11021e04780912219020e19b907481030edc02285f303220044344829d0c3a458c276828906a601a476b82d523ea17ac1c48cdf0efa4bf477f8df5000e0b8c10490e71b3e) (q (ReplayFast.packedGroup 6 0x15607c9163006a54a402a808500f7088c34f93c5014d015611a822322c600d434f80f9009e0984067838900aa032c031862900f5033e1db868506620c041f681d506fe0af406740c98c42023405e80c905a64e0c18f4143876e48b40a1862122c63da423584590d6e11d4444414590024fca0a1c6212a52458c01a81430c52013c47080b6828754a402b952901f2188434f807b0baa01e209fc5c7022d04f6335842c8273003c28241378a66131209ac533031d00562a580148267153c00a4131897a0052096c55d002904ae2ad80148247060400a412189ee005208cc3b50865016ea98805a82271b2c227410d879e10f2070c3b701c1041e3358d9c81ff55543bd40fb8eb61de207cc0a5011103de7a380b081eb14b405b40ef810a013a076c22d00ad03a67c4848a81cb3db403c40e186722272069c3b504f902ae8bb80148007000c055405580060152066c00302d1013e001804e8173000c3a840b7800631d205ac003122d02c60018bb0814f000c5f8408f80062cfa044c003174d02060018c9680f3000c629406f80062982036c003171901960018b6c80c7000c5ed4061800630aa02ec0031625015e0018adc80a7000c5a4404580062c1a01ac003014a329a013c52d0011006e047817b053500469298014801f13c400a4003801e1a24008803500061a1400d80470c3215ec55580571fee41bc2f38480803700d40088689008e000c013801b001e015c3ec81be800700d400880270036003c3448009014a000c4ae81bf008d000e052868900220e2400480350006003c02386190af603bc22f8e0f04463fdc8378007014e069424040358036004400783bd1c8a002400c87ce804f006c007802712aa0202013c0090036004434489b5008d006e00d80a500b900964ec8f790259006e022816f103a003c01a80030d121a144aa801b2a6215ec0e2802500c5006e022802700222e1c0b788270f3e006c51e8e1c808b009c022806116cd011600180a5081a4be402980450d4629548294053801e15ec05280350366049400a84a90006029420692f900361a240088389000e0c840b940458006006c344844d0022065201ac003001e1a2400880471cfe088c08386890022011c001800f006a2e2409e8b04806b1a240018011008e003c73f822300364e6440e8823104e1d84370879f01c602d2012c019016d000e0018045001e187401280090b02004434186310a920d4c00c8d3b210e177c2469189088500960018035066205bc40e8025004e0f4c6134045804a1a242db80468073199c7a98125007252fa01ac035001d00e61da81250512151a01ac5810d0e05bc40e89470071000e00c8025001e1a242f88002804b00240a3800f808a01e40128057001e088c02280f702dd0096012804502de20743c087710022006c0138689006a01b45c38c6500de3054029806480df31940378c4e80db011401a816f104e1e7c40e80270cd2387443181eb2a6e327a01ac04502de20740138669006a218c5344035808a05bc413879f0fd201140b7881d0022009c334886318c900960088689008e01140b7881f0d0a19a402b800f0bce034a00dc6890cd202c401a802500da01cc0048045003605bc007881d04460222036c009006a03bc111857b0c3202c43348147041e01b40b783310d0a207c4a380d280db00d401280110d120e2455480fb000e01b40534025806a02c433480b92a6204140668223002a1a84012821301da2a8c8bf8a8e8173002400c821d15b500d60528035004e02c405c8a93263e04240a28153002902e601387448163009c0588ab70d46385a058c0a5001e088c0838a870d46127202bc0190d12015a01ac02700ba2a4a013c669041a05bc40f802709e2034a013c20d014a0384206802702de207c334851701a5009e01a8109004e03940b7881d0ee202c45bd950e816308b48238a591e8a2aca01ac02700f205bc40e87e10a12112c49e85910e12191c326937e804f0294070840d01720ef40b7881d0f021f842c6861d1a2e02c407485090a0a112c96885910ad603d4013891112c605740ad8a2302d6435c66b88ad03f200cc30a860f087209d415b81631af653b454a915f1571009e05280e1081a03a407a816f0a12112c05c82fd25a200d440f866901f2211c00a83bd0c3a345c2f98349053a0d9412c800702423bfc15b802681f303d428485050172187434384db227e4a6207ac58d0d12292c2f840e981c2029408d840c81cb01e428d4035814a00d4070c16f103a088c1af950e81bb13e4142926f0127115404940dba42a326a069c847002902e6008828281573284052c019001102860168246810f01a41e840658be64d940438cb502de019440e40878d3e3d14650406f8d3e0ed404393650d0a27441f6941902d60a14037801510c6205c40e87cb02de532204bc6232a960cc40548833007a024e233817a80df552c19886a906aa06144a3806f0d3618ac2c54087876a188c95f4085aa960cc4072407b8cda4b8203bc41d1aad01ae24f800880bb0464206405780ee0672029d045208e088c03d405181e6006600c852b12961994aa0845b1efa1b2c0a88ff3089e127a021caef275e040a00cd48f00a2372c00a80190a5a373408480430c3e188c30d805326ca1a8440b882d0f9640dc02b806b110e24cc02e80f90cf62d22035ca4316fa) (ReplayFast.packedGroup 6 0x6d4aad899f0baa1b34002838b00260f1405182c703e2255ca75813512c60282009c11b077603d45ad4003800613ac2aa8005011219b43c7806e80070224007801300221b341dc91830006034401a856f000a0c9c33686a3101a03b49eb4013811219b400286a3101a3efc047946700ad004605b800501121a8c00880030dda015a008c089000a19b403c80212a9e26d4037400789e6200400a86ab0105001600280610172023c0448057000e1934328869f286600d43ba87e50eca1b843fc80e30005001e00980890cda023c037800700e201e2003c0570112023c34b812f014d00160038061006a03e4336800500820c4c008804f16de197c06f8e32802303e4371802f00820c541ef810d0d06009401b863b025a02140018351016d001601a80f90d3e001403c806f0cda1a943cf801a800f001c030861d002203e41a9804f0cda00ac35083f30446005c35280030eee007a003c61d007201840088955076a0d4c14480fd0bd647241c48007019a3a7c410859880730184a98857b00b604941a99533066e04c409f4013802600140394029805a0cdc7d782111a62376a012c6cd0d8218e4455401380261864008401f8af600e49c4810480371fa402b40138026006c1db80050d2e007a011c0910265007e0fd811b133e06d402580b7233e14b40b0401b8d9a202a00ac03305222cf430a84df0945004e00280468023004400280730baa004c9e886831b6a18c400a8147015d0056254800500e6005435093650036205c3e580f680370014001827500e6005400d86a108fe0c3407380628037001400184a900e6005435088af1f923d1c0294013800a01cc00a86a10022013c009801b00ba0c9433c801f0356000a00fc051011d006e00980110036000c02880a70026006c001800500e6005435093c50446008c004401b809e00140398015045e005e3508106802b0edc9168123001e04cc041897102622222009c5d500da004403283b7000a01140278cf700e602c40098083002a1adc35a8711015613ac2aa801712ea12a44f7805f1a6a34f42da8d14802f1a840278679061a02d4001936511da412c0838099282651a4197832d086201240f6862d005100561db80b100260eac33289630011004e0b581230d4241943e5881702364d9441780f30111004600283b7060221dcaa6869700e60a44a0e817d0d0a0cc44378be700224d4c13b82e4802318d470d809b01e100161db80110d0a0cc41808285283a55341f68005014606a4449843f002d0016008868506620edc1808005050a553400a801f087e0512002c01300221a1419880ff07da0014001801b0ade1a9c29186c30fe6189c40180792946015a00ac3b7002255341f68301050a224c13a941d02fa048c1988be70d0a001403d862726a64474270801511fe0134a1f8486802b0044342833101fe0edc356811f06c9004e0088301050a1a1400d85f3012d004600d85f300220f7c009862301523dac358801502460e941d1888d007a29e405684d4802b004c1db80a92455004e00a8b2f000a000c00d856f01f2004c0914015802a00441f8801b01f20014001803b223a048c012403b810a04aa012c3b7245a0fbc35e83f1003617cc07c800500064474012883d001e04cc4ca9435141a0e841668223246248ec0b840258116321200ac0050006006c07c80850155004e040869f09d6029c33d92d28023004436688550026006c2f984750eb6005416085d4802b027c32e8791016d00463ad80250502004415982b7002a01a401d801b01f2001400183b7010a048c095848480d3009400882b3002a0edc002801b01f2197c1d58087024500ee03486c8802b1d6c06e4011804a005442d80110502006c2f9809302ca00ec0ed80c52239024e42d83b7050a1d6c4dd80bf01264fca008c623050a0a043ad83b702460eac36785c1067202cc01d8010802b009414082750eb6006c07c800500060edc034808702460eac33283230cbe005409986c3025604b425486a701b2452404e87f505ae06e47df833e810f000c042c56f0d3e19ac40680a70efe0202034c0050006006c2b7802504ea189c034407b800a000c00d856f00d319ac61c4025800a0edc1d683a902f2048c32f802500b21a9c06940598d8a015604f911c804b0014001801b01f2009431180a727c6015a012c3b70752197c33283ad024605e40708005004a0e2485789ad25e2416c72194d719fe057a012c0d705ea4474364401b800a0a741db8191006a18741a9808712aa0a2403480fd0bd6485476b805920ba0e240038eff1bea0b8c10490e71b3e0094978807d07de03ea008c011002a048424740058c42175407c916302860014180935304ea03bc313866d13fe00d2002c055076e050c064862101f2458c01a800501ae031406a8a79059e0b5c13a82850146006c0bf804e804301e4187805680371a0c6d8863b26ee10e400d400580aa0edc3108021000a0b5a010c6210286015403d9529076e0324051809d01b205e41f88875024e114c05b4005876e188402a814300f626b414291632a52032407c80350606001401080c307820eac042817d0cb61a0c08b40c38cda1a7c07240858d8a1b241b288250af22e646d84021800a00841db83a7036d01ee1db80c310ee0fbc167811905ea197c3644055876e54a48b1803501f2015443b93cd00f5))) (q (ReplayFast.packedGroup 5 0x4a201ecd5f1ac2043c6a14001964a01d437386e90eae1bd48058095000204440758dcf1ba20b8c831402384ca008a01ad30b004500be0a080228057055c01140278096008a012c02f0045006e011801b005e053403785048037008c0ad8052801f013402c400d8046009c24d8262800702940018007804a0022001c0070006009c01a800d0d421a8c3288139001e0424281844b15622dc40d18c26801b008c013802b001a19b402181090272142c423844b0fb63efc3cb801b0206287c03c80610a420684200401b827a29da006c023047600ac01e800d145e28ac03d8a31143e341c2a64007800602940048025000e042400d80430075006e003811d022a002401280a5004e1a8434f800f0092140c00d844b08a2042c6378c9f134a4c92021c0230056010a01dc00d146d001e0048003000e00ec02d80650046009c28284f50cba00ac005816080b70024013805b0a1500ee01180270a1600ac3c9803b02c2016e24d807e800f008c013850509ea1984004850b08c2000c0528139005602f406080c500fa1e4c6ed911d02c2001c03780688017013468040038046009c8b6800f0cca198432e811b00ae00ac026807f0016007c3c9807100e60edca6c84351faa3a4406c8e1b00ba016c00184190c2d002e011804d005603040f981e31eee002a01ec00d007902165508acf15b5004624490cf002100860a68022803f008400f40838042036a001c39d00050206089800280ff0b44001407b804201fa005c021001501e6010810080e31e54001406f80060084063406d804220640014069946a000a032c1d90005018e539800280c3008447d405fa786000a02ed4930005016e78c800280af508400140558042416a029c895000501467f98002809f3f34001404d8d96000a025c6930005012633e8002808f14ac001404580423192020c021189d00f60108a3280770084100403980420fda01bc02117ad00d60108318805f1a54001402b870a000a014c71b00050096a3f8002804749b40014015806221fc1428ffc801b0034004926500050036006800900322e8a006c00d0012008400c8b80802700543c8400d80061b2c3408a730a5e2254936867d03de00942c685ed0032008c00686a10d46003c09c801301d204ec0a68cd119f633e4671820504d60732006c00d151900960048003003251fc5d040238cd64e341ff86a10f2e003c3f08d6d0a0500869388002803f170c02a90912239006e0468022802f19946989041075d005629684f31002242c2a84013801e405a008c4f30a05000e0528002800b00a40078f88800702040018005001e258c05b40058006046c00883bb03f6) (q (ReplayFast.packedGroup 4 0x74014801507820a1419b804d076a034402880230032001400b82210a0614142b5844b0002042401d800f060602141a580110d3e301c02280bb198d00469d78391006d003e042802508f6159c136400b800e006c0148049009a003c0048051008e006402f8011001a000c03580830002004c016800b02c2046c01d401b8052035c06a803900b9003e00480290092013402880470032017c00680030106004c01680310016274c035800102c2042400792071561003e0cc802926d601043b887970eea1b84024830f20920f04923400188be114423080210a0a13d40148003010600cc007800104fe0a14036400188a2006401081390a0a1974001846109ea117c0418033001e3bf409b8203053a00bc01580290cca006c026804f00ca007c040806307160fbc64083b5002e01541648191000200d401f8077007a03ac021903f1a8a16d46a340439b1a043c6a6403f80ce18fc6d48da50a26359a01acd891b36364c6c88d7d0bea2f8a007c029003625cc2289575004204e4230850509ea197422f8003010600cc101829d005e00ac0268065003e003c01a838b19020ed414286bf000a0b2c0c88001007e35646a58d97021e362a01fcd63007e35546a78d53039e47b201fc03d01d6010c38b900b022200fc2b08d488087073c0758841049e) (ReplayFast.packedGroup 1 0x3f8001001a0022000c025000e00a400580090006020c009801d005a0054afb80050236015c0008160800b002c0128009000e009c00180830026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36910 : (runProg 6 (evenMask 217) (s36910,get4 s36910 0) p36910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h48 h52 h54 h56 h64 h76 h84 h90 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u56 (R u48 (R u40 Z2038 40) 48) 56)
  have u38 := (R u56 (R u48 (R u40 Z2044 40) 48) 56)
  have u36 := (R u56 (R u48 (R u40 Z2047 40) 48) 56)
  have u8 := (R u56 (R u48 (R u40 Z2050 40) 48) 56)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u112 112),Z4675,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2748,Z7078,Z2748,Z2748⟩⟩,⟨⟨Z194,(R (R Z4127 u84 84) u90 90),Z194,Z194⟩,⟨Z1051,(R Z5069 u84 84),Z1051,Z1051⟩,⟨(R Z1813 u107 107),(R Z5681 u36 36),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3048 121),Z7400,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4279 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5200 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2177 106),Z6323,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3384,Z7672,Z3384,Z3384⟩⟩,⟨⟨Z635,Z4416,Z635,Z635⟩,⟨(R u76 Z1426 76),(R (R Z5341 u38 38) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4905 u84 84) u90 90),Z859,Z859⟩,⟨Z1653,(R Z5528 u36 36),Z1653,Z1653⟩,⟨(R u126 Z2816 126),Z7198,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z289,(R Z4159 u84 84),Z289,Z289⟩,⟨Z1079,(R (R Z5091 u38 38) u84 84),Z1079,Z1079⟩,⟨(R Z1867 u104 104),(R Z5741 u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7457,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,Z4315,Z493,Z493⟩,⟨(R (R Z1234 u84 84) u120 120),Z5239,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2212,Z6503,Z2212,Z2212⟩,⟨Z3441,(R Z7735 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4463,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,(R (R Z5367 u38 38) u90 90),Z1484,Z1484⟩,⟨Z2602,Z6865,Z2602,Z2602⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3911 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z4948 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5587 u36 36) u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7248 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4198,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,(R Z5121 u84 84),Z1112,Z1112⟩,⟨Z1920,Z5828,Z1920,Z1920⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7514,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4351,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5277 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z6713,Z2332,Z2332⟩,Z3495⟩,⟨⟨(R u7 Z710 7),(R Z4507 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5410 u90 90),Z1553,Z1553⟩,⟨Z2643,Z6894,Z2643,Z2643⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4079 u38 38),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5010 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z1753 106),Z5628,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6131 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,Z7584,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z594 76),(R Z4380 u38 38),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1372,(R (R Z5316 u38 38) u90 90),Z1372,Z1372⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6753,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3528⟩,⟨⟨(R u71 Z746 71),(R Z4607 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5446 u36 36),Z1585,Z1585⟩,⟨Z2694,Z6926,Z2694,Z2694⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z5497,Z1637,Z1637⟩,⟨Z2758,(R Z7118 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R (R Z5075 u84 84) u90 90),Z1058,Z1058⟩,⟨(R Z1817 u107 107),(R Z5694 u36 36),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4283 u90 90),Z440,Z440⟩,⟨Z1193,(R Z5210 u36 36),Z1193,Z1193⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6359,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3390,(R Z7690 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z647,(R Z4426 u38 38),Z647,Z647⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5347 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6818,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R Z4919 u84 84),Z875,Z875⟩,⟨Z1657,(R Z5538 u38 38),Z1657,Z1657⟩,⟨(R u56 Z2826 56),Z7216,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z293,(R Z4170 u84 84),Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5097 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R Z5790 u107 107),Z1871,Z1871⟩,⟨(R u126 Z3203 126),Z7483,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4322 u36 36),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1245 57),(R (R Z5247 u36 36) u38 38),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6543 u28 28),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3447,(R (R Z7752 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z683,(R (R Z4480 u36 36) u107 107),Z683,Z683⟩,⟨(R Z1495 u125 125),(R (R Z5382 u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2610 u122 122),Z6880,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4964,Z924,Z924⟩,⟨(R u65 Z1704 65),(R Z5593 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2940 57),Z7258,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4206 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R (R Z5129 u36 36) u84 84) u107 107),Z1119,Z1119⟩,⟨Z1956,Z5855,Z1956,Z1956⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7520 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4355,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,(R Z5283 u107 107),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),Z6727,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R u7 Z719 7),(R Z4535 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z5423,Z1558,Z1558⟩,⟨Z2647,(R Z6899 u52 52),Z2647,Z2647⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5043,Z971,Z971⟩,⟨Z1757,Z5645,Z1757,Z1757⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7337,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4258 u90 90),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6195 u28 28),Z2083,Z2083⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z598 76),Z4391,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1377,(R Z5322 u90 90),Z1377,Z1377⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6767,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3534⟩,⟨⟨Z754,Z4626,Z754,Z754⟩,⟨Z1590,(R Z5452 u36 36),Z1590,Z1590⟩,⟨(R Z2713 u120 120),(R Z6972 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R Z5509 u36 36),Z1641,Z1641⟩,⟨(R Z2767 u125 125),Z7167,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z5080 u84 84) u90 90),Z1067,Z1067⟩,⟨Z1852,(R (R Z5719 u38 38) u107 107),Z1852,Z1852⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7420,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4295 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1203 u8 8),Z5218,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2196,(R Z6409 u28 28),Z2196,Z2196⟩,⟨Z3417,(R (R Z7695 u28 28) u52 52),Z3417,Z3417⟩⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨Z1464,(R (R (R Z5354 u36 36) u90 90) u107 107),Z1464,Z1464⟩,⟨(R (R Z2581 u52 52) u54 54),Z6832,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z4938 u90 90),Z884,Z884⟩,⟨(R u1 Z1666 1),(R Z5557 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2862 127),Z7224,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z298,(R Z4176 u84 84),Z298,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5104 u38 38) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1897 u39 39),(R Z5802 u107 107),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u127 Z3244 127),(R Z7491 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4336 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1274 121),(R Z5253 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2288 76),(R Z6567 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3454,(R Z7765 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4484 u36 36),Z695,Z695⟩,⟨(R Z1499 u125 125),(R (R Z5388 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2625,Z6886,Z2625,Z2625⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R (R Z4993 u36 36) u107 107),Z940,Z940⟩,⟨(R u106 Z1740 106),(R Z5604 u38 38),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2944 57),Z7307,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R (R Z5134 u36 36) u84 84),Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),Z5971,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3317,(R Z7530 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z586 76),Z4364,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1362 u28 28),Z5290,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2347 u125 125),Z6735,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3510⟩,⟨⟨(R u7 Z725 7),(R Z4548 u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5431 u36 36),Z1574,Z1574⟩,⟨Z2652,Z6905,Z2652,Z2652⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5058 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1779,(R (R Z5658 u36 36) u38 38),Z1779,Z1779⟩,⟨(R u57 Z3020 57),(R Z7356 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4263 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),(R Z5181 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6245,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z620,Z4400,Z620,Z620⟩,⟨Z1385,(R (R Z5329 u38 38) u90 90),Z1385,Z1385⟩,⟨(R u57 Z2516 57),(R Z6783 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3564⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4631,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u127 Z1595 127),(R Z5462 u38 38),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6990 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4714,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,(R (R Z5523 u36 36) u107 107),Z1646,Z1646⟩,⟨(R u126 Z2803 126),(R Z7178 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4154 u84 84) u107 107),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1074,(R (R Z5086 u84 84) u90 90),Z1074,Z1074⟩,⟨Z1859,(R Z5726 u38 38),Z1859,Z1859⟩,⟨(R Z3119 u122 122),(R Z7445 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4306 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5229,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2204,(R Z6455 u28 28),Z2204,Z2204⟩,⟨Z3425,Z7719,Z3425,Z3425⟩⟩,⟨⟨Z663,Z4450,Z663,Z663⟩,⟨Z1473,(R (R Z5359 u36 36) u90 90),Z1473,Z1473⟩,⟨Z2589,(R Z6837 u52 52),Z2589,Z2589⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1689 65),Z5573,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2868 127),(R Z7238 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4191 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1106,(R Z5110 u84 84),Z1106,Z1106⟩,⟨Z1905,(R Z5812 u107 107),Z1905,Z1905⟩,⟨(R u127 Z3254 127),Z7501,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4346,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1280 121),(R Z5260 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u46 46),(R Z6695 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3465,(R Z7792 u52 52),Z3465,Z3465⟩⟩,⟨⟨(R Z703 u110 110),(R Z4495 u36 36),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5395 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),Z6890,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,(R Z4998 u36 36),Z954,Z954⟩,⟨(R u106 Z1746 106),(R Z5620 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2948 57),Z7320,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4231,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5142 u38 38) u84 84),Z1129,Z1129⟩,⟨(R (R Z1976 u104 104) u110 110),Z6029,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z590 76),(R Z4375 u36 36),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1366 u28 28),Z5308,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2427 u39 39) u63 63),Z6745,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z3519⟩,⟨⟨(R u71 Z739 71),(R Z4600 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),Z5439,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2660,Z6919,Z2660,Z2660⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4115,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1044,(R (R Z5062 u38 38) u84 84),Z1044,Z1044⟩,⟨(R Z1791 u39 39),(R (R Z5674 u36 36) u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z3033 57),Z7385,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4270 u38 38) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5195 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6295,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z7627,Z3376,Z3376⟩⟩,⟨⟨Z628,Z4406,Z628,Z628⟩,⟨Z1390,(R Z5335 u90 90),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨(R u76 Z795 76),Z4642,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1606,(R Z5477 u107 107),Z1606,Z1606⟩,⟨(R Z2740 u54 54),Z7024,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4676,Z811,Z811⟩,⟨Z1633,Z5486,Z1633,Z1633⟩,⟨Z2749,Z7084,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z5071 u84 84),Z1053,Z1053⟩,⟨Z1814,(R Z5682 u36 36),Z1814,Z1814⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7401 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4280 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5202 u90 90),Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6335,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3385,(R Z7683 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z641,(R Z4422 u36 36),Z641,Z641⟩,⟨Z1427,(R (R Z5343 u90 90) u107 107),Z1427,Z1427⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z4907 u84 84),Z864,Z864⟩,⟨Z1654,(R Z5530 u36 36),Z1654,Z1654⟩,⟨(R u126 Z2818 126),Z7202,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R Z4166 u84 84),Z290,Z290⟩,⟨Z1082,(R (R Z5093 u84 84) u107 107),Z1082,Z1082⟩,⟨Z1868,(R Z5743 u38 38),Z1868,Z1868⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7458,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z506,Z4316,Z506,Z506⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨Z2213,Z6507,Z2213,Z2213⟩,⟨Z3443,(R Z7737 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z679,(R (R Z4470 u36 36) u38 38),Z679,Z679⟩,⟨Z1485,(R (R Z5368 u38 38) u90 90),Z1485,Z1485⟩,⟨Z2605,Z6866,Z2605,Z2605⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3919,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5589 u36 36) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2936 57),(R Z7250 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4199,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5123 u84 84),Z1114,Z1114⟩,⟨Z1921,Z5830,Z1921,Z1921⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7515,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4352,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5279 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z6714,Z2334,Z2334⟩,Z3498⟩,⟨⟨(R u7 Z713 7),(R Z4508 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5413 u90 90),Z1554,Z1554⟩,⟨Z2644,Z6895,Z2644,Z2644⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z5024 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1754,Z5630,Z1754,Z1754⟩,⟨(R u121 Z2962 121),(R Z7333 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4254 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z6175,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z7586 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z595 76),(R Z4386 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1373,(R (R Z5318 u90 90) u107 107),Z1373,Z1373⟩,⟨(R u48 Z2461 48),Z6757,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3530⟩,⟨⟨(R u71 Z748 71),(R Z4608 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1586 127),(R Z5448 u36 36),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2695,Z6947,Z2695,Z2695⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4687,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,Z5499,Z1638,Z1638⟩,⟨Z2761,Z7124,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R (R Z5076 u36 36) u84 84) u90 90),Z1060,Z1060⟩,⟨Z1846,(R Z5696 u36 36),Z1846,Z1846⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7413 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,(R Z4290 u90 90),Z446,Z446⟩,⟨(R u56 Z1195 56),(R Z5213 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6395 u52 52),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3412,(R Z7691 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z649,(R Z4427 u38 38),Z649,Z649⟩,⟨Z1447,(R Z5348 u90 90),Z1447,Z1447⟩,⟨Z2556,Z6826,Z2556,Z2556⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,(R Z4921 u90 90),Z877,Z877⟩,⟨Z1658,(R Z5540 u38 38),Z1658,Z1658⟩,⟨(R u56 Z2829 56),(R Z7217 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z294,(R Z4171 u84 84),Z294,Z294⟩,⟨(R Z1099 u54 54),(R Z5098 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z5791 u107 107),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u126 Z3208 126),(R Z7484 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4326 u38 38),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5249 u36 36) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2282 106),(R Z6555 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3449,(R (R Z7757 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨Z684,(R Z4481 u36 36),Z684,Z684⟩,⟨(R Z1496 u125 125),(R (R Z5384 u90 90) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2611 u122 122),Z6882,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z4967 u36 36),Z926,Z926⟩,⟨Z1712,(R Z5594 u36 36),Z1712,Z1712⟩,⟨(R u57 Z2941 57),Z7265,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4207 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R (R Z5130 u36 36) u84 84),Z1121,Z1121⟩,⟨Z1957,Z5858,Z1957,Z1957⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7524 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4356,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1352,Z5286,Z1352,Z1352⟩,⟨(R (R Z2344 u110 110) u125 125),Z6728,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u7 Z720 7),(R Z4539 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,Z5425,Z1559,Z1559⟩,⟨Z2648,Z6900,Z2648,Z2648⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5045,Z973,Z973⟩,⟨(R u106 Z1758 106),(R (R (R Z5654 u36 36) u38 38) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7340,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4259 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5168 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6199,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨Z1379,(R Z5323 u90 90),Z1379,Z1379⟩,⟨Z2507,Z6779,Z2507,Z2507⟩,Z3545⟩,⟨⟨Z758,Z4627,Z758,Z758⟩,⟨Z1591,(R (R Z5455 u38 38) u107 107),Z1591,Z1591⟩,⟨(R (R Z2714 u84 84) u120 120),Z6976,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1642,Z5513,Z1642,Z1642⟩,⟨(R Z2769 u125 125),(R Z7168 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z247,(R (R Z4142 u36 36) u84 84),Z247,Z247⟩,⟨Z1070,(R (R Z5082 u84 84) u90 90),Z1070,Z1070⟩,⟨Z1853,(R (R Z5720 u38 38) u107 107),Z1853,Z1853⟩,⟨Z3106,Z7440,Z3106,Z3106⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4296 u90 90),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1210,Z5220,Z1210,Z1210⟩,⟨Z2198,(R Z6411 u28 28),Z2198,Z2198⟩,⟨Z3418,(R Z7703 u52 52),Z3418,Z3418⟩⟩,⟨⟨Z653,Z4439,Z653,Z653⟩,⟨(R Z1469 u30 30),(R (R Z5355 u36 36) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6833,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z887,(R Z4939 u90 90),Z887,Z887⟩,⟨(R u1 Z1672 1),Z5560,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2863,(R Z7225 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z308 7),(R Z4182 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R (R Z5106 u84 84) u107 107),Z1103,Z1103⟩,⟨Z1900,(R Z5803 u107 107),Z1900,Z1900⟩,⟨(R u127 Z3245 127),Z7494,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z531,Z4338,Z531,Z531⟩,⟨(R u121 Z1276 121),(R Z5254 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6595 u52 52),Z2295,Z2295⟩,⟨Z3455,(R (R Z7766 u28 28) u52 52),Z3455,Z3455⟩⟩,⟨⟨(R Z700 u110 110),(R Z4490 u36 36),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5391 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2629,Z6887,Z2629,Z2629⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z4994 u36 36),Z941,Z941⟩,⟨Z1741,(R Z5606 u38 38),Z1741,Z1741⟩,⟨(R u57 Z2945 57),Z7308,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4220 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,(R (R Z5136 u36 36) u84 84),Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),Z5987,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3318,Z7535,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z587 76),Z4371,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1363 u28 28),Z5299,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6736,Z2401,Z2401⟩,Z3512⟩,⟨⟨Z728,(R Z4592 u107 107),Z728,Z728⟩,⟨(R Z1576 u63 63),(R Z5432 u38 38),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2656,Z6910,Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4107,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5059 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5659 u36 36) u38 38),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u57 Z3021 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u36 36) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5185 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6255 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,(R (R Z7595 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4402,Z621,Z621⟩,⟨Z1386,(R (R Z5331 u90 90) u107 107),Z1386,Z1386⟩,⟨(R u57 Z2518 57),Z6790,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3566⟩,⟨⟨(R u76 Z785 76),Z4635,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1597 127),(R Z5473 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2719,(R Z6995 u28 28),Z2719,Z2719⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4715,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1649,(R Z5524 u36 36),Z1649,Z1649⟩,⟨(R u126 Z2806 126),Z7188,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z284,(R (R Z4155 u84 84) u107 107),Z284,Z284⟩,⟨Z1075,(R Z5088 u84 84),Z1075,Z1075⟩,⟨Z1860,(R Z5728 u38 38),Z1860,Z1860⟩,⟨(R Z3120 u122 122),(R Z7446 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4307 u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5231,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2206,Z6471,Z2206,Z2206⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4451,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R (R Z5361 u36 36) u90 90),Z1475,Z1475⟩,⟨Z2592,Z6838,Z2592,Z2592⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4944 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2869 127),Z7240,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u39 39),Z4194,(R (R (R u7 Z317 7) u8 8) u39 39),(R (R (R u7 Z317 7) u8 8) u39 39)⟩,⟨Z1107,(R Z5111 u84 84),Z1107,Z1107⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u127 Z3255 127),Z7506,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4347,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1282 u90 90),(R Z5262 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2318 u46 46),(R Z6703 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,(R Z7849 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z704 u110 110),(R Z4498 u36 36),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1542 126),(R Z5404 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2638 u52 52),(R Z6891 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z956,(R Z5000 u36 36),Z956,Z956⟩,⟨(R u106 Z1749 106),(R Z5623 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4235,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5144 u38 38) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z591 76),(R Z4376 u36 36),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1368,(R Z5313 u90 90),Z1368,Z1368⟩,⟨(R u127 Z2441 127),Z6747,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3522⟩,⟨⟨(R u71 Z740 71),(R Z4602 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,Z5441,Z1580,Z1580⟩,⟨Z2661,Z6920,Z2661,Z2661⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z4116,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1046,(R (R Z5064 u84 84) u107 107),Z1046,Z1046⟩,⟨Z1792,(R (R Z5675 u36 36) u107 107),Z1792,Z1792⟩,⟨(R u57 Z3034 57),(R Z7386 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4271 u38 38) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5196 u36 36) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2164 106),Z6299,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3378,Z7637,Z3378,Z3378⟩⟩,⟨⟨Z629,Z4407,Z629,Z629⟩,⟨Z1391,(R Z5336 u90 90),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z6804 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3575⟩,⟨⟨(R u76 Z796 76),Z4643,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1614,(R Z5479 u107 107),Z1614,Z1614⟩,⟨(R Z2741 u54 54),(R Z7032 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4678,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,Z5494,Z1634,Z1634⟩,⟨Z2755,(R Z7097 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z5073 u84 84) u90 90),Z1054,Z1054⟩,⟨(R Z1815 u107 107),(R Z5683 u36 36),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7407,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4281 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1183,(R Z5203 u90 90),Z1183,Z1183⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6343 u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3386,(R Z7688 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z644,(R Z4423 u36 36),Z644,Z644⟩,⟨(R u76 Z1430 76),(R Z5344 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,(R (R Z4909 u36 36) u84 84),Z868,Z868⟩,⟨Z1655,(R Z5534 u38 38),Z1655,Z1655⟩,⟨(R Z2821 u120 120),Z7204,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z291,(R Z4167 u84 84),Z291,Z291⟩,⟨Z1088,(R Z5094 u84 84),Z1088,Z1088⟩,⟨(R Z1869 u104 104),(R Z5745 u38 38),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7470,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨(R u57 Z1239 57),Z5243,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6519,Z2242,Z2242⟩,⟨Z3445,(R (R Z7739 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4472 u36 36) u38 38),Z680,Z680⟩,⟨Z1487,(R (R Z5369 u38 38) u90 90),Z1487,Z1487⟩,⟨(R Z2607 u122 122),Z6868,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3927 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z4954 u36 36),Z917,Z917⟩,⟨(R u65 Z1701 65),(R Z5590 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2938 57),(R Z7253 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4200,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1115,(R Z5125 u84 84),Z1115,Z1115⟩,⟨Z1922,Z5833,Z1922,Z1922⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7516,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4353,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1312 u28 28),(R Z5280 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u7 Z714 7),(R (R Z4520 u38 38) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1555,(R Z5419 u36 36),Z1555,Z1555⟩,⟨Z2645,Z6897,Z2645,Z2645⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z5027 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u106 Z1755 106),Z5639,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2963 121),Z7334,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4255 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z6183,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z7587,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z596 76),(R Z4387 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6760,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3531⟩,⟨⟨(R u71 Z749 71),(R Z4614 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1588 127),(R Z5449 u36 36),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2700,(R Z6957 u52 52),Z2700,Z2700⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1639,Z5501,Z1639,Z1639⟩,⟨Z2764,(R Z7126 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1062,Z1062⟩,⟨Z1847,(R Z5700 u36 36),Z1847,Z1847⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7416,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z457,(R Z4291 u90 90),Z457,Z457⟩,⟨(R u56 Z1197 56),Z5214,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2191,Z6405,Z2191,Z2191⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z650,(R Z4434 u107 107),Z650,Z650⟩,⟨Z1458,(R Z5350 u90 90),Z1458,Z1458⟩,⟨Z2560,Z6828,Z2560,Z2560⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,Z4931,Z879,Z879⟩,⟨Z1659,(R Z5551 u107 107),Z1659,Z1659⟩,⟨(R u56 Z2832 56),Z7220,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z295,(R Z4172 u84 84),Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5100 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5792 u107 107),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7486 u52 52),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4334 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5250 u36 36),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6559 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3451,(R Z7763 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z686,(R Z4482 u36 36),Z686,Z686⟩,⟨(R Z1497 u125 125),(R (R Z5385 u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2612 u122 122),Z6884,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4058 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z4977,Z935,Z935⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5596 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u57 Z2942 57),Z7295,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4208 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R (R Z5132 u36 36) u84 84),Z1123,Z1123⟩,⟨Z1960,Z5864,Z1960,Z1960⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7528 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4362,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,Z5287,Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),Z6730,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u7 Z722 7),(R Z4546 u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5427,Z1564,Z1564⟩,⟨Z2649,Z6901,Z2649,Z2649⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z5049,Z976,Z976⟩,⟨Z1761,(R (R Z5655 u36 36) u38 38),Z1761,Z1761⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7342,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4260 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z6227 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z609,Z4398,Z609,Z609⟩,⟨Z1381,(R Z5325 u90 90),Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z6780,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩,⟨⟨(R u48 Z768 48),Z4628,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u127 Z1592 127),(R Z5458 u38 38),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6980 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z5515,Z1643,Z1643⟩,⟨(R Z2770 u125 125),Z7174,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4146 u38 38) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1072,(R (R Z5083 u84 84) u90 90),Z1072,Z1072⟩,⟨Z1854,(R (R Z5721 u38 38) u107 107),Z1854,Z1854⟩,⟨Z3117,Z7441,Z3117,Z3117⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4299 u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1222,(R Z5223 u36 36),Z1222,Z1222⟩,⟨Z2200,Z6437,Z2200,Z2200⟩,⟨Z3422,Z7708,Z3422,Z3422⟩⟩,⟨⟨Z654,Z4440,Z654,Z654⟩,⟨(R Z1470 u30 30),(R (R Z5357 u36 36) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2585 u54 54),Z6835,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z897,(R (R Z4940 u36 36) u90 90),Z897,Z897⟩,⟨(R u1 Z1675 1),Z5562,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2865 127),(R Z7228 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4183 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,(R Z5107 u84 84),Z1104,Z1104⟩,⟨Z1902,(R Z5805 u107 107),Z1902,Z1902⟩,⟨(R u127 Z3246 127),Z7497,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4339,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),(R Z5256 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6641,Z2310,Z2310⟩,⟨Z3456,(R (R Z7768 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨(R Z701 u110 110),(R Z4492 u36 36),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1535 126),(R Z5392 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R Z4996 u36 36),Z942,Z942⟩,⟨(R u106 Z1743 106),(R Z5617 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 Z2946 57),Z7309,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R (R (R Z5139 u38 38) u84 84) u107 107),Z1127,Z1127⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5991 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z588 76),(R Z4373 u36 36),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2402 48),Z6737,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3515⟩,⟨⟨(R u71 Z733 71),(R Z4598 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),Z5435,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2657,Z6911,Z2657,Z2657⟩,Z3759⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4108,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1023,(R Z5060 u84 84),Z1023,Z1023⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5661 u36 36) u38 38),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u57 Z3022 57),Z7364,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4268 u36 36) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5188 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6271,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z625,Z4403,Z625,Z625⟩,⟨Z1388,(R Z5332 u90 90),Z1388,Z1388⟩,⟨(R u57 Z2522 57),Z6795,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3568⟩,⟨⟨Z787,Z4636,Z787,Z787⟩,⟨(R u127 Z1598 127),(R Z5475 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2735,(R (R Z6999 u28 28) u52 52),Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4716,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1650,(R Z5526 u36 36),Z1650,Z1650⟩,⟨(R u126 Z2807 126),Z7189,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z287,(R (R Z4156 u84 84) u107 107),Z287,Z287⟩,⟨Z1076,(R Z5089 u84 84),Z1076,Z1076⟩,⟨Z1864,(R Z5730 u38 38),Z1864,Z1864⟩,⟨(R Z3121 u122 122),(R Z7447 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4308 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1232 u120 120),(R Z5235 u36 36),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,(R Z6487 u52 52),Z2207,Z2207⟩,⟨Z3428,(R Z7728 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4455,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1476,Z1476⟩,⟨Z2598,(R Z6845 u28 28),Z2598,Z2598⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R Z4946 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1694 65),Z5579,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2874 u120 120),Z7244,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4195,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5115 u36 36) u84 84),Z1108,Z1108⟩,⟨Z1914,Z5824,Z1914,Z1914⟩,⟨(R u127 Z3256 127),(R Z7510 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z576 76),Z4348,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1296,(R Z5264 u38 38),Z1296,Z1296⟩,⟨(R Z2319 u46 46),Z6705,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3471,(R Z7851 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z4505 u36 36),Z705,Z705⟩,⟨(R u126 Z1546 126),(R Z5406 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2640,Z6892,Z2640,Z2640⟩,Z3670⟩⟩,⟨⟨⟨Z87,(R Z4076 u36 36),Z87,Z87⟩,⟨Z958,(R Z5006 u38 38),Z958,Z958⟩,⟨Z1750,Z5626,Z1750,Z1750⟩,⟨(R u121 Z2956 121),Z7326,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4239,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5146 u38 38) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6063 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z592 76),(R Z4378 u38 38),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1369,(R Z5314 u90 90),Z1369,Z1369⟩,⟨(R u127 Z2443 127),Z6751,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3524⟩,⟨⟨(R u71 Z742 71),(R Z4603 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R (R Z5443 u36 36) u38 38),Z1582,Z1582⟩,⟨Z2663,Z6921,Z2663,Z2663⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4123 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1049,(R Z5065 u84 84),Z1049,Z1049⟩,⟨Z1794,(R (R Z5676 u36 36) u107 107),Z1794,Z1794⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7393 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4272 u38 38) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5197 u38 38) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2166 106),Z6307,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3380,(R Z7641 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z631,Z4408,Z631,Z631⟩,⟨Z1392,(R Z5338 u90 90),Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z6807,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩,⟨⟨Z798,Z4644,Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2743 u54 54),Z7042,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4679,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,Z5495,Z1635,Z1635⟩,⟨Z2757,Z7112,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4131 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z5074 u84 84) u90 90),Z1056,Z1056⟩,⟨(R Z1816 u107 107),(R Z5685 u36 36),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z3059 121),Z7408,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4282 u90 90),Z436,Z436⟩,⟨(R u56 Z1189 56),(R Z5206 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6357,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3388,(R Z7689 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z646,(R Z4425 u38 38),Z646,Z646⟩,⟨(R u76 Z1439 76),(R Z5346 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2550 121),(R Z6816 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R Z4915 u84 84),Z873,Z873⟩,⟨Z1656,(R Z5536 u38 38),Z1656,Z1656⟩,⟨Z2825,Z7208,Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4168 u84 84),Z292,Z292⟩,⟨(R Z1097 u30 30),(R Z5096 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1870 u104 104),(R Z5748 u38 38),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z3201 126),Z7475,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4319,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),Z5245,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2248 48),(R Z6527 u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3446,(R (R Z7746 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z681,(R (R Z4478 u36 36) u107 107),Z681,Z681⟩,⟨Z1490,(R (R Z5371 u38 38) u90 90),Z1490,Z1490⟩,⟨(R Z2608 u122 122),Z6878,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z919,Z4962,Z919,Z919⟩,⟨(R u65 Z1703 65),(R Z5592 u36 36),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2939 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1118,(R (R (R Z5127 u36 36) u38 38) u84 84),Z1118,Z1118⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7518,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4354,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5281 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,Z6724,Z2339,Z2339⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R Z4531 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,(R Z5420 u38 38),Z1556,Z1556⟩,⟨Z2646,Z6898,Z2646,Z2646⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5034,Z969,Z969⟩,⟨(R u106 Z1756 106),Z5641,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7336,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4256 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),Z6191,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z597 76),Z4390,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6763,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3533⟩,⟨⟨(R u71 Z751 71),(R Z4615 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1589 127),(R Z5450 u36 36),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2706,(R Z6961 u28 28),Z2706,Z2706⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4695,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z5504,Z1640,Z1640⟩,⟨(R Z2766 u125 125),(R (R Z7135 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1064,Z1064⟩,⟨Z1848,(R Z5703 u36 36),Z1848,Z1848⟩,⟨(R (R Z3094 u28 28) u64 64),Z7419,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4294 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u56 Z1200 56),Z5216,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2194,Z6407,Z2194,Z2194⟩,⟨Z3415,(R Z7694 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z651,(R Z4435 u107 107),Z651,Z651⟩,⟨Z1461,(R (R (R Z5352 u36 36) u38 38) u90 90),Z1461,Z1461⟩,⟨Z2570,(R Z6829 u28 28),Z2570,Z2570⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z4937 u90 90),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z5554 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2851 u39 39) u63 63),Z7223,(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩⟩,⟨⟨Z296,(R Z4174 u84 84),Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5103 u36 36) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1895 u38 38) u39 39),(R Z5794 u107 107),(R (R Z1895 u38 38) u39 39),(R (R Z1895 u38 38) u39 39)⟩,⟨(R u127 Z3242 127),Z7490,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z519,(R Z4335 u107 107),Z519,Z519⟩,⟨(R u57 Z1251 57),(R Z5252 u36 36),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6563 u28 28) u52 52),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3452,(R (R Z7764 u28 28) u52 52),Z3452,Z3452⟩⟩,⟨⟨Z692,(R Z4483 u36 36),Z692,Z692⟩,⟨(R Z1498 u125 125),(R (R Z5386 u90 90) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4059 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z4979 u36 36),Z938,Z938⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5602 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 Z2943 57),Z7301,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4211 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,(R (R Z5133 u36 36) u84 84),Z1124,Z1124⟩,⟨Z1969,Z5963,Z1969,Z1969⟩,⟨(R u126 Z3303 126),(R (R Z7529 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z585 76),Z4363,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1359,Z5288,Z1359,Z1359⟩,⟨(R (R Z2346 u110 110) u125 125),Z6731,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3509⟩,⟨⟨(R u7 Z723 7),(R Z4547 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,Z5429,Z1565,Z1565⟩,⟨Z2651,Z6904,Z2651,Z2651⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5057 u84 84) u90 90),Z982,Z982⟩,⟨Z1765,(R (R Z5657 u36 36) u38 38),Z1765,Z1765⟩,⟨Z3018,Z7347,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z395 1),(R Z4262 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1158 71),(R Z5179 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6231,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨Z1384,(R (R Z5328 u36 36) u90 90),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6782,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3563⟩,⟨⟨(R u48 Z774 48),Z4630,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u127 Z1594 127),(R Z5460 u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6986,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,(R (R Z5521 u36 36) u38 38),Z1644,Z1644⟩,⟨(R Z2771 u125 125),Z7176,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4147 u38 38) u84 84),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1073,(R (R Z5084 u84 84) u90 90),Z1073,Z1073⟩,⟨Z1858,(R (R Z5723 u38 38) u107 107),Z1858,Z1858⟩,⟨(R Z3118 u122 122),(R Z7442 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4305 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1229 u84 84),Z5227,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2202,(R Z6443 u52 52),Z2202,Z2202⟩,⟨Z3424,Z7714,Z3424,Z3424⟩⟩,⟨⟨Z657,Z4447,Z657,Z657⟩,⟨(R Z1472 u30 30),(R (R Z5358 u36 36) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6836,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R (R Z4941 u38 38) u90 90),Z909,Z909⟩,⟨(R u1 Z1677 1),Z5564,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u127 Z2866 127),Z7231,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4184 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,(R Z5109 u84 84),Z1105,Z1105⟩,⟨Z1903,(R Z5809 u107 107),Z1903,Z1903⟩,⟨(R u127 Z3247 127),(R Z7499 u52 52),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4340,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1279 121),(R (R Z5259 u38 38) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z6647 u52 52),Z2313,Z2313⟩,⟨Z3458,Z7791,Z3458,Z3458⟩⟩,⟨⟨(R Z702 u110 110),(R Z4494 u36 36),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5393 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2633,Z6889,Z2633,Z2633⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z4997 u36 36),Z943,Z943⟩,⟨Z1744,(R Z5619 u107 107),Z1744,Z1744⟩,⟨(R u57 Z2947 57),Z7314,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4224,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R (R Z5140 u38 38) u84 84),Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6015,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z589 76),(R Z4374 u36 36),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1365 u28 28),Z5305,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2408 48),Z6741,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3517⟩,⟨⟨(R u71 Z736 71),(R Z4599 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),Z5437,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2658,Z6918,Z2658,Z2658⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4114,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1032,(R (R Z5061 u36 36) u84 84),Z1032,Z1032⟩,⟨(R (R Z1790 u36 36) u39 39),(R (R Z5672 u36 36) u107 107),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u57 Z3032 57),Z7384,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4269 u38 38) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5193 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6281,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,Z7615,Z3375,Z3375⟩⟩,⟨⟨Z626,Z4404,Z626,Z626⟩,⟨Z1389,(R Z5334 u90 90),Z1389,Z1389⟩,⟨Z2530,(R Z6796 u28 28),Z2530,Z2530⟩,Z3570⟩,⟨⟨(R u76 Z790 76),Z4641,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1600,(R Z5476 u107 107),Z1600,Z1600⟩,⟨Z2738,Z7016,Z2738,Z2738⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4904 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1652,(R Z5527 u36 36),Z1652,Z1652⟩,⟨(R u126 Z2815 126),(R Z7192 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z288,(R Z4158 u84 84),Z288,Z288⟩,⟨Z1077,(R (R Z5090 u36 36) u84 84),Z1077,Z1077⟩,⟨(R Z1866 u104 104),(R Z5739 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u106 Z484 106),Z4314,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5238 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,(R Z6495 u28 28),Z2210,Z2210⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4462,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1481,(R (R Z5365 u38 38) u90 90),Z1481,Z1481⟩,⟨Z2599,(R (R Z6846 u28 28) u52 52),Z2599,Z2599⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4947 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1695 65),Z5582,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7246 u52 52),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4196,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1109,(R Z5119 u84 84),Z1109,Z1109⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨(R u127 Z3257 127),(R Z7512 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4350,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5266 u38 38),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),(R Z6711 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3472⟩,⟨⟨(R u7 Z707 7),(R Z4506 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u90 90),(R Z5408 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2642,Z6893,Z2642,Z2642⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R Z4078 u38 38),Z88,Z88⟩,⟨(R Z964 u84 84),(R Z5008 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z1752 106),Z5627,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2957 121),Z7329,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4247,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6095 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7582,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z593 76),(R Z4379 u38 38),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1370,(R (R Z5315 u36 36) u90 90),Z1370,Z1370⟩,⟨(R (R Z2449 u107 107) u112 112),Z6752,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3527⟩,⟨⟨(R u71 Z745 71),(R Z4604 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),(R (R Z5445 u36 36) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,Z3767⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4126 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1050,(R Z5067 u84 84),Z1050,Z1050⟩,⟨Z1797,(R (R Z5678 u36 36) u107 107),Z1797,Z1797⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4278 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2171 106),(R Z6311 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3382,(R (R Z7650 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨Z632,Z4415,Z632,Z632⟩,⟨Z1393,(R (R Z5340 u36 36) u90 90),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R u76 Z801 76),Z4674,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2744 u54 54),Z7062,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36910 ok36910)
