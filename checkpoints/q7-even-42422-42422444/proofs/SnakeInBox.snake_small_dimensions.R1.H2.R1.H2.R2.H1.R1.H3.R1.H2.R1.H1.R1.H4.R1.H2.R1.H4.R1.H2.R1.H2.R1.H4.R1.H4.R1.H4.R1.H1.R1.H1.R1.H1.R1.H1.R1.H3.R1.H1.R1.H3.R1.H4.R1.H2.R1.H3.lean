import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33556 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506547) (lf 101166210678822) (lf 155653)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 9371954915616207143002) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 8191210129628363997196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 1008900880973791243) (lf 999907981276201030) (lf 1269899)) (node (lf 103915728511147) (lf 9372062976718496792620) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 882796794684669990) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 909820593149919274) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1026926277485690944) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 900822185827434554) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644776136) (lf 693629116385280008) (lf 16644776136) (lf 16644776136)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 1035951068658057312) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557171377) (lf 981894675969966152) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 936823496263729160) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473729) (lf 7969849211738563002400) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3539325) (lf 7969930279830390702118) (lf 1204363)) (node (lf 6912532515) (lf 981879282806997036) (lf 6912532515) (lf 6912532515)) (node (lf 114912455598217) (lf 134703328747588) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973564586) (lf 101165137297430) (lf 15973564586) (lf 15973564586))) (node (node (lf 253969) (lf 5100716043) (lf 936853183077679166) (lf 253969)) (node (lf 3288719399) (lf 1026926274868150326) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1103490773510832196) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 891817189756682302) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832446984211) (lf 1026930675263766600) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916399583387) (lf 1116994970223034426) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 7674584199774221926408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7969903249436533407766) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 1144050653250650123) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9371927884122838220872) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 909808497985142796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440973) (lf 7305658340891777351716) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 900805696441352220) (lf 855785096081817648) (lf 10000375941)) (node (lf 7046832165) (lf 900814489246040108) (lf 7046832165) (lf 7046832165)) (node (lf 14698504387) (lf 134700241944598) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 738678309751390240) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695919) (lf 136347495350283) (lf 972888577166475338) (lf 1695919)) (node (lf 12819226791) (lf 136347495530550) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 7674476113383164837896) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007725) (lf 999910177883537482) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 126450682920971) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 7453277314084833198088) (lf 761933) (lf 761933)) (node (lf 3260715) (lf 7305676349792728727578) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 837755298369716252) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 139646433149004) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747)) (node (lf 3490135) (lf 855785095276511268) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73733) (lf 1116978478823964700) (lf 909823888732012592) (lf 73733)) (node (lf 12550758563) (lf 1026915279752052780) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 1103475377529241626) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007715) (lf 855774099086491684) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 1026922978950807610) (lf 10805715081) (lf 10805715081)) (node (lf 450611) (lf 1144037459110920246) (lf 450611) (lf 450611)) (node (lf 5973401673) (lf 999880490264281096) (lf 5973401673) (lf 5973401673)) (node (lf 140204310257855) (lf 7010501420816051503126) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8043618172539877081226) (lf 139647037456470) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019871287689390) (lf 1144019866924793920) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105785658223678075989245982) (lf 7453367386077380771848) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 738678306798600224) (lf 3408183) (lf 3408183))) (node (node (lf 8265006124671624773776) (lf 9150485866255372320796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 1035947767908483158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 999889284209819684) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 7305793449980110340134) (lf 286739)) (node (lf 6778363941) (lf 9150593952646429409308) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 9150621008329054142554) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 8191246158425383026700) (lf 8121032807) (lf 8121032807))) (node (node (lf 42334217805837) (lf 1026915282369413164) (lf 999913478834339920) (lf 42334217805837)) (node (lf 103915460059277) (lf 102260353220662) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 1071947979034574886) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 909823891684802608) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1116998269764829248) (lf 85771907383428) (lf 85771907383428)) (node (lf 2031801) (lf 8486403096093294919738) (lf 2031801) (lf 2031801)) (node (lf 52232909840411) (lf 7010483398720960593928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 101165136936982) (lf 3244303) (lf 3244303))) (node (node (lf 6936696433977169445004) (lf 1144037459715145824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118384) (lf 1117002666804346952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517664) (lf 999873891047030792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227973) (lf 891800694129475616) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3441023) (lf 999890383721447462) (lf 1597587)) (node (lf 95668720124038) (lf 1144008871808253996) (lf 95668720124038) (lf 95668720124038)) (node (lf 7969930299079227113608) (lf 1103489669972656136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 972859992816943126) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 9328836662) (lf 891820485338775620) (lf 1187975)) (node (lf 4228243499) (lf 109956934729782) (lf 4228243499) (lf 4228243499)) (node (lf 712787) (lf 972885279906660420) (lf 712787) (lf 712787)) (node (lf 1693419988264484952) (lf 104463537602622) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86871553228934) (lf 1117002667811340360) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221098) (lf 9150566947541339553850) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 6494001586253917896712) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 7969930271034297679894) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 9371954905720602493000) (lf 15235342531) (lf 15235342531)) (node (lf 1013430876934635680) (lf 81373256548364) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211601) (lf 8191102056431446442020) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 85771235721244) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 1333122667527831560) (lf 8486403088396713525292) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 44535388921869) (lf 134701584121898) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 101165808386080) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 139647305891894) (lf 1071978764487688286) (lf 2214731789)) (node (lf 4362477613) (lf 125351037157430) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 720657313366802440) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007261) (lf 114359142252624) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 139647305891916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 9371846814931498893376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 855785093397463048) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 909828290133966874) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293661) (lf 7379562406379015110684) (lf 53330676293661) (lf 53330676293661)) (node (lf 125357748953220) (lf 1144034160575987788) (lf 125357748953220) (lf 125357748953220)) (node (lf 55531981545509) (lf 8781343810401557757964) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 101166076461092) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79174032212100) (lf 94567328563244) (lf 909831590682116158) (lf 79174032212100)) (node (lf 26941055131661) (lf 8265123224305089069100) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 747685507328426016) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 936838892379308068) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1117019159478976566) (lf 12550824083) (lf 12550824083)) (node (lf 794713) (lf 6124994647185017716744) (lf 794713) (lf 794713)) (node (lf 140204243140798) (lf 6494001593950499291158) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1279039888305635340) (lf 1008926169741606923) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019321196232862) (lf 9150566950839874437184) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202833862863) (lf 7453376393276635529224) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391803) (lf 7453232291282698944544) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1035913683047907356) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1035951066443415638) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 7010555458514021908492) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391845) (lf 7305703377987562766374) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7674737338654227218470) (lf 1138821)) (node (lf 125905692565637) (lf 9371972895929856196636) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 9371972933313251541088) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 8781559983183671934988) (lf 7047258185) (lf 7047258185))) (node (node (lf 95117487743109) (lf 1116987274916986924) (lf 122058139566174) (lf 95117487743109)) (node (lf 103915460010125) (lf 1035930175722176566) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396576851988690042896) (lf 134701986414640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 107764488765508) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 109960223096904) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115739) (lf 981886979388571706) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 7969714090555602108424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927))) (node (node (lf 8117414155484147122316) (lf 1117018059967332363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869298094524989600) (lf 1026930672914841672) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025212065) (lf 738671712144752652) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260743) (lf 909815092638990368) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 126452897726475) (lf 909828291207708714) (lf 872488965)) (node (lf 1035923583015338118) (lf 8412553061706957799468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211803272) (lf 134699302060040) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1648386740299874350) (lf 747682210471264282) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302667) (lf 123151745204235) (lf 936856481612562500) (lf 1302667)) (node (lf 7449600047) (lf 1035937872303685686) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 134703462809670) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 972885281584382020) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959255) (lf 9328836684) (lf 5972959255) (lf 5972959255)) (node (lf 855786745484361882) (lf 8486529196882861523002) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 8781623039076013375510) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 85767007682588) (lf 14966595743) (lf 14966595743)) (node (lf 5167980613) (lf 9150620998433449492552) (lf 5167980613) (lf 5167980613)) (node (lf 13060754226330580041762) (lf 7010438364923710062604) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3391829) (lf 7453250307880231714852) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 7453367408067613327408) (lf 188423)) (node (lf 10994520702001000833034) (lf 981879282807177260) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 134704671129688) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949872) (lf 909815095591780384) (lf 1949872) (lf 1949872))) (node (node (lf 5435957257) (lf 102259682131979) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 1008926169741606966) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 792714907404861448) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7453178242589612261398) (lf 2089087) (lf 2089087))) (node (node (lf 120407060603027) (lf 123154362794070) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1026926274868248640) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 936849886690279432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 7453340374375221149722) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 9150449837458353291292) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 1035953265466703948) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134568226422340206660) (lf 7010501415318493364236) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211615) (lf 7674701308757696561188) (lf 3211615) (lf 3211615)))) (node (node (node (lf 109960827576454) (lf 900814488306286603) (lf 104465953521726) (lf 109960827576454)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1103475378200330276) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 792724803814817830) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 900825487919087680) (lf 1812127763) (lf 1812127763)) (node (lf 20669939748) (lf 864793388137316410) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769417) (lf 7305586267904576503816) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 8191102048734865047574) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873654468620) (lf 1035947767908483083) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028256) (lf 9371954901322555981888) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479630) (lf 891787499989942280) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522875) (lf 7453277327278972731424) (lf 3522875) (lf 3522875))) (node (node (lf 6644097059) (lf 1008892084881113116) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 1117018059967332438) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 882806691430170636) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 792724800862027814) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7674755353052736733222) (lf 1138823)) (node (lf 125355399856260) (lf 864785690750533676) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013063) (lf 9150621013826612281444) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040681643) (lf 738672812193251350) (lf 16040681643) (lf 16040681643))) (node (node (lf 702640716170477700) (lf 102263909990454) (lf 891817186803892286) (lf 702640716170477700)) (node (lf 846771849111306380) (lf 105558217064502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448521) (lf 16443179112) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 118759605043288) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659603) (lf 981894675969933323) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957843482) (lf 1144016568389828666) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439179) (lf 6493992579054663139336) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 7674737329858134196246) (lf 3490073) (lf 3490073))) (node (node (lf 2214846487) (lf 1117019160754192486) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8265123239698251857992) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 101165003014156) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244363) (lf 972865487422292000) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 85771235541020) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 3288653833) (lf 864785692227010604) (lf 3288653833) (lf 3288653833)) (node (lf 12175256455500821782538) (lf 747674512212148236) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1958095) (lf 855768601528352794) (lf 1958095) (lf 1958095))) (node (node (lf 1433735) (lf 126452897726518) (lf 8191327255104513048646) (lf 1433735)) (node (lf 16040468655) (lf 119852807847990) (lf 16040468655) (lf 16040468655)) (node (lf 186922882973764) (lf 666609719791681544) (lf 186922882973764) (lf 186922882973764)) (node (lf 136905573990584) (lf 999907978860281926) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 153937533730838) (lf 123154631229516) (lf 153937533730838) (lf 153937533730838)) (node (lf 12953559213) (lf 9371981919621785370682) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 7453250292487068925960) (lf 6241869853) (lf 6241869853)) (node (lf 3375401) (lf 6272640667264605274138) (lf 3375401) (lf 3375401))) (node (node (lf 12819095703) (lf 1026906483658768412) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 123151745466444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 7969669056758351577100) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 7305703376888051138596) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 1026906483658555403) (lf 891809490222497840) (lf 1237127)) (node (lf 102815948431523) (lf 1116987273641558060) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 1103492969447112726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007735) (lf 747687708029403172) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 102263910219834) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1144034160575987766) (lf 11879686289) (lf 11879686289)) (node (lf 729175) (lf 891794099207192584) (lf 729175) (lf 729175)) (node (lf 14093884496544902398014) (lf 720658410730946582) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073868947) (lf 126452897726550) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 1008911876090413120) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 7674701293364533772296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 909811794104107034) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454609) (lf 8043681221830785957916) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 1144040757645852748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134155788370116) (lf 7453232280287582666764) (lf 134155788370116) (lf 134155788370116)) (node (lf 3375457) (lf 7969885242734605287460) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 94563771711499) (lf 972885284000301124) (lf 221195)) (node (lf 11068532859376786292748) (lf 9150611975841031946284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448519) (lf 134701181108260) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 972868788909965350) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 105558888153099) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8412580091001303466042) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 8191029983444245594120) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 828759098526138390) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 1144034160575987723) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 9150620994035402981440) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621381278) (lf 909801898499457032) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 909828290536620064) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 1144000075715493916) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1144050653250650198) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071983720075411622) (lf 7231979437793722482700) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 1071957877524906022) (lf 155659)) (node (lf 15235113123) (lf 9371927859933582409756) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 8486529214475047567450) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 855760901994168332) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 1008900883859898412) (lf 108864000032838) (lf 1400971)) (node (lf 97318390292621) (lf 864793387331960886) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 891803993939427366) (lf 16040714443) (lf 16040714443)) (node (lf 1108019663920054450) (lf 101166882127920) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013756563) (lf 1035933476472012864) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 8043681238323460374586) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007624) (lf 6051252706886319079432) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326221) (lf 909828289865531414) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1035951066443415563) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 1008916274136842312) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 8191327221019652587528) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 7305793446681575456800) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3359103) (lf 936839988938145830) (lf 1335435)) (node (lf 6912598055) (lf 1008900880973873196) (lf 6912598055) (lf 6912598055)) (node (lf 119310502109321) (lf 134700107628552) (lf 119310502109321) (lf 119310502109321)) (node (lf 15168258218) (lf 855766402505097238) (lf 15168258218) (lf 15168258218))) (node (node (lf 647215) (lf 9328754742) (lf 972881980096708670) (lf 647215)) (node (lf 4228259887) (lf 1035933474257109046) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 891820486613844036) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 909831588266197054) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 1026930675532202056) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911276715) (lf 1144016568389910586) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7969732104954111623176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 8191264178321450680342) (lf 3326235) (lf 3326235))) (node (node (lf 6375596059) (lf 1144050654123114616) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8412724213885960978504) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 936830095749414924) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 7453232293481722200100) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 900805692213133323) (lf 909828291610361904) (lf 11074117765)) (node (lf 7046733833) (lf 8043681230626878980140) (lf 7046733833) (lf 7046733833)) (node (lf 981897982089117834) (lf 82473305202710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718383) (lf 747685509006147616) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842271574581133446) (lf 136348770959414) (lf 999910174930747466) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 139646433067062) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 630578721601978376) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007709) (lf 111060607369290) (lf 1007709) (lf 1007709))) (node (node (lf 85231410240267290920763402) (lf 136347495530507) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 8412616123096857378880) (lf 69823350956091) (lf 69823350956091)) (node (lf 761885) (lf 7969786148149640167432) (lf 761885) (lf 761885)) (node (lf 3309867) (lf 7453250302382673575962) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749213) (lf 8264979100320919928860) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026930679425286276) (lf 1008926169741606988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 882806693040783396) (lf 3539287) (lf 3539287)))) (node (node (node (lf 139273) (lf 1144000075715018763) (lf 8191327243009885143088) (lf 139273)) (node (lf 6862972516324592599178) (lf 1035922479141011500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 101165405528090) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 882795696850763812) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 1035930175722176523) (lf 11879456905) (lf 11879456905)) (node (lf 483379) (lf 1035953265466703926) (lf 483379) (lf 483379)) (node (lf 8120901719) (lf 81372988112904) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 7453223278585886048278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 139646433148939) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689374) (lf 8265123235300205346880) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123710025195727) (lf 7674728314962298044424) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 6494001599448057430048) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079184) (lf 9371846795140289593372) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035937878814244998) (lf 1117012562409111638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029942616135) (lf 7969759128750899150860) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 7453367402570055188518) (lf 548899)) (node (lf 827429) (lf 9371954881531346681884) (lf 827429) (lf 827429)) (node (lf 57730333810761) (lf 9372063002007264231514) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 8781541968785162420236) (lf 7047274569) (lf 7047274569))) (node (node (lf 80999653353768227677749252) (lf 1035922479140667403) (lf 114361558171728) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 981886979388424246) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 134702523875376) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 972874286468104240) (lf 8523817079) (lf 8523817079))) (node (node (lf 85771907383428) (lf 1116998268757737483) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 9150485882748046737466) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 7305631303900850290696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 7453340372176197894166) (lf 3260687) (lf 3260687))) (node (node (lf 8117288054694580748428) (lf 1144037459110920203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 1144024264971223112) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738332016672) (lf 675621317361451020) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162439) (lf 7674755349754201849888) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3506559) (lf 8781650069469870669862) (lf 1597603)) (node (lf 1035923583015338118) (lf 837764093791649836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1103490769484300296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 999881590581215254) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 119852807667723) (lf 8781541999571487998020) (lf 1302673)) (node (lf 7449468971) (lf 981894675969933366) (lf 7449468971) (lf 7449468971)) (node (lf 745555) (lf 999906877670932548) (lf 745555) (lf 745555)) (node (lf 206716307161192) (lf 891820488291565636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134634630) (lf 1117002666804314123) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844221082) (lf 8412724206189379584058) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473693) (lf 936831192845123606) (lf 3473693) (lf 3473693))) (node (node (lf 10805829787) (lf 837755296490635292) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8486529204579442917448) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1071938084570775564) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 747687705076613156) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 85770967367708) (lf 7969849220534656024624) (lf 13221798021)) (node (lf 1400875) (lf 9150485875051465343020) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 16443179156) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773452463) (lf 855771900063236128) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 864793387331960843) (lf 3288473613) (lf 3288473613)) (node (lf 4362477585) (lf 126450683002934) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 738671711876317192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007229) (lf 999917874464931928) (lf 2007229) (lf 2007229))) (node (node (lf 102815008792731) (lf 119855827861590) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608856825886) (lf 105558888251456) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304989) (lf 882806691161735176) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 936849887898239002) (lf 3457325) (lf 3457325))) (node (node (lf 6510092321) (lf 8043645193033766928412) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 1026943867054456908) (lf 1630279) (lf 1630279)) (node (lf 59930430971973) (lf 7453205258689818394636) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473755) (lf 7231979450987862016036) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 837764092583575563) (lf 936853188446388286) (lf 900799099506311300)) (node (lf 59926672416811) (lf 8412697176895033917484) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 1103478676466827296) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 972867689398337572) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1144016568389681163) (lf 14027202705) (lf 14027202705)) (node (lf 102266595197074) (lf 1144040757645852726) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120901705) (lf 6493929528659879837704) (lf 8120901705) (lf 8120901705)) (node (lf 140203706269886) (lf 828753600967917590) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10478164982626875817996) (lf 1008926172627337306) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 7674737322161552801800) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440955) (lf 7969741125347505913888) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 1116978477548535836) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1117015860944044118) (lf 44535120453701) (lf 44535120453701)) (node (lf 56631493189671) (lf 7453277316283856453644) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 7453277330577507614758) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7969885243834116915238) (lf 1204357)) (node (lf 94569074278532) (lf 9150620974244193681436) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 9150621011627589025888) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 8781650055176219508748) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293082253) (lf 1144008871808172043) (lf 7453367415764194721854) (lf 95118293082253)) (node (lf 846773498580123812) (lf 1116994970222805046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396644407632502292496) (lf 134703329247300) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 108864000393286) (lf 8523800679) (lf 8523800679))) (node (node (lf 10470203524) (lf 109960223178824) (lf 10470203524) (lf 10470203524)) (node (lf 34638576050203) (lf 1008908577555447866) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825607806998102042) (lf 8191075019440519381000) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 7674728322658879438870) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615890572) (lf 1117018061242564708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1035937872303800392) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 747678911399510028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 8781559994178788212768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 101166479114282) (lf 2483134469)) (node (lf 3288653861) (lf 9150422824656682041388) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 74775045931016) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 765696608980779034) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 123154631229494) (lf 972885278631592004) (lf 1433739)) (node (lf 11879702699) (lf 1117002666804314166) (lf 11879702699) (lf 11879702699)) (node (lf 119860928987282) (lf 1103500669518282826) (lf 119860928987282) (lf 119860928987282)) (node (lf 136905708437720) (lf 909835986312708166) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972877321) (lf 119852807847947) (lf 5972877321) (lf 5972877321)) (node (lf 12953559227) (lf 9150611983537613340730) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 7969741112153366380552) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 999881587628425238) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 85767678771228) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 9371981927318366765128) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 7969759141945038684196) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 981870490002604060) (lf 7969876242132420296752) (lf 319495)) (node (lf 10994520702000933650442) (lf 1008900880974053420) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140365) (lf 118757188919384) (lf 51132727140365) (lf 51132727140365)) (node (lf 15973613744) (lf 936836693356052512) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288604689) (lf 102263910137914) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 1026940568519524406) (lf 12953460911) (lf 12953460911)) (node (lf 6510288983) (lf 101165002981384) (lf 6510288983) (lf 6510288983)) (node (lf 69826438225983) (lf 6125039690877872898070) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073885339) (lf 123151745466379) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1116998268757835840) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 999900281473581064) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 855768598575562778) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 9371810766343270563868) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687948871) (lf 1117018059967332428) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568226422340206628) (lf 7453223273088327909388) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3277151) (lf 855774096133701668) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109960827576452) (lf 900814492802809900) (lf 891820490707484740) (lf 109960827576452)) (node (lf 59926403915789) (lf 8412724198492798189612) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1103478676735262756) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 101166211039270) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 105562176585792) (lf 5570256915) (lf 5570256915)) (node (lf 2523172) (lf 864793388808405050) (lf 2523172) (lf 2523172)) (node (lf 6510288969) (lf 7453160220494521352200) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 747680008495218710) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873855819788) (lf 1117012562409111563) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1441187619047604256) (lf 8486529200181396406336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708908190) (lf 7674755336560062316552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211583) (lf 7969786161343779700768) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 1026906483659030556) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 1144039658134208598) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 909828289194442764) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 7969903258232626429990) (lf 1204359)) (node (lf 1026915284114751620) (lf 900814488306368556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 9371981942711529554020) (lf 114912455614601) (lf 114912455614601)) (node (lf 15235375275) (lf 747680011448008726) (lf 15235375275) (lf 15235375275))) (node (node (lf 774698310208405636) (lf 105562176487478) (lf 7674755366246876266558) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 105558888153142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206735) (lf 1103489673596534846) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 122058139926622) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 981894679258415176) (lf 3691241495) (lf 3691241495)) (node (lf 11585104749883086422042) (lf 1008908577555529786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733439131) (lf 828752500516749320) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522841) (lf 7969885235038023893014) (lf 3522841) (lf 3522841))) (node (node (lf 4228128799) (lf 1144040758250029158) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 8412697192288196706376) (lf 6644359235) (lf 6644359235)) (node (lf 123709890961569) (lf 855765302456598540) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260747) (lf 6494001601647080685604) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 837755296490422283) (lf 7674755355251759988778) (lf 10000343173)) (node (lf 7046832167) (lf 8412580083304722071596) (lf 7046832167) (lf 7046832167)) (node (lf 12175256455500754599946) (lf 1103475376589717516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958063) (lf 891797398547382298) (lf 1958063) (lf 1958063))) (node (node (lf 1695879) (lf 126450682740747) (lf 972886378143219782) (lf 1695879)) (node (lf 11745452199) (lf 123151745384502) (lf 11745452199) (lf 11745452199)) (node (lf 186923151409220) (lf 7231754255613330292744) (lf 186923151409220) (lf 186923151409220)) (node (lf 1040507) (lf 108861584113734) (lf 1040507) (lf 1040507))) (node (node (lf 153937533648904) (lf 125351037075467) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953559197) (lf 9372062984415078187066) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 765686710423339016) (lf 794717) (lf 794717)) (node (lf 3408169) (lf 828753601236353050) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 1144000075715231772) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 125351037157452) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 8191029985643268849676) (lf 1892579) (lf 1892579)) (node (lf 3359063) (lf 7453277329477995986980) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 1026906486276390940) (lf 7674755358550294872112) (lf 1368199)) (node (lf 11611234467) (lf 1144008871808434220) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 909809596355919894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974947) (lf 765702106538917924) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 981886979388424203) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 1026943867054456886) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 909808497716707336) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544365527102) (lf 6125057705276382412822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6862900449933387776138) (lf 126450683002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 1026926274868330560) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451407) (lf 7969849198544423469064) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 8781559990880253329434) (lf 3506485) (lf 3506485))) (node (node (lf 864779649745649808) (lf 8265042150715703230492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 1144050653250650188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788370084) (lf 8191102043237306908684) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408225) (lf 8191246171619522560036) (lf 3408225) (lf 3408225)))) (node (node (node (lf 352267) (lf 94567328825388) (lf 107764488405060) (lf 352267)) (node (lf 11068532857727317475340) (lf 9371972904725949218860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966989007) (lf 1103478676869480486) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 999890386674237478) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 981890277923356683) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 8486367067296275890234) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 675614717875765256) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 7453277321781414592534) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1144034161448697946) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389105) (lf 9371981922920320254016) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144036915530023070) (lf 8781559980984648679432) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375425) (lf 936849888300892192) (lf 3375425) (lf 3375425))) (node (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 8412724223781565628506) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108012517094375590) (lf 7305766414088694906892) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359091) (lf 936849888703545382) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3375481) (lf 7453340380972290916390) (lf 286731)) (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 9150612001129799385178) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 7969876222341210996748) (lf 7047274597) (lf 7047274597))) (node (node (lf 1663115) (lf 1026915282100977708) (lf 936859785516154954) (lf 1663115)) (node (lf 103915460059301) (lf 900822184887795766) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 936839990213214246) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 855780696156258352) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 1035933474257109003) (lf 14161240211) (lf 14161240211)) (node (lf 1573049) (lf 8265042167208377647162) (lf 1573049) (lf 1573049)) (node (lf 136354476007624) (lf 6125039683181291503624) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 1117015861950873696) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557105825) (lf 1026930672914759752) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332287299617) (lf 972852293282758664) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 882793494874718240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8191327237512327004198) (lf 1597579)) (node (lf 6912663591) (lf 1026915279751790636) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013001) (lf 1103478674856214536) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857051963562) (lf 891795199524126742) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81605370723245044590002182) (lf 9060401206) (lf 7674737355146901635140) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1144019866924613686) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 909834885123358788) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139654621749478) (lf 936853186030469182) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 84023517546408279781031942) (lf 1035937874518523976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 8412697184591615311930) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8191093033839028895752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 909809595080851478) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 8486511190180933402696) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 972858892768444428) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490125) (lf 7674593222366639472676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 900805696709787676) (lf 936849889374634032) (lf 13221601413)) (node (lf 7046832137) (lf 8265042159511796252716) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 134700913033248) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 765699907515662368) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 139647037456438) (lf 972891875701358672) (lf 1187857)) (node (lf 16040583343) (lf 119852807929910) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 675621317093015560) (lf 47834326425623) (lf 47834326425623)) (node (lf 893021) (lf 1071967771921596490) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 136348770959436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 8486403099391829803072) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241755165) (lf 8191147077034557440008) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 8781415875692177211418) (lf 3375405) (lf 3375405))) (node (node (lf 4362346525) (lf 9150422815860589019164) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 1026940568519524428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162520133) (lf 7453178237092054122508) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359067) (lf 891813892295540772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598025) (lf 1144000076588236828) (lf 882809992917844030) (lf 598025)) (node (lf 1417261) (lf 1116987273641639980) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1103492969715548186) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 891802896105521188) (lf 1007667) (lf 1007667))) (node (node (lf 14026940553) (lf 1035930178205564986) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1117018059967332406) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 5903633718300100444168) (lf 6510288969) (lf 6510288969)) (node (lf 140204243271902) (lf 7969732112650693017622) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888236557) (lf 139647305891926) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 8412697187890150195264) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862875) (lf 7969876220142187741192) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 828753601639006240) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453062800) (lf 1008892084881031196) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177416278150) (lf 1144034160575987798) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616103) (lf 8191120057635816423436) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195235) (lf 7453250308979743342630) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 8486529180390187106332) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 8486529217773582450784) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 7674755338759085572108) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 1035922481624170540) (lf 999917876880851032) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1008908577555300406) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1103489672657010736) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 96766956208176) (lf 8121147495) (lf 8121147495))) (node (node (lf 10470203538) (lf 1144019867529101376) (lf 10470203538) (lf 10470203538)) (node (lf 16644571321) (lf 9371846811632964010042) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 7453205256490795139080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 7969849206241004863510) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939732) (lf 1144037459983581280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305052832) (lf 981894675970048072) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025212121) (lf 693635715870965772) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211591) (lf 7969903254934091546656) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7453277332776530870314) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 8043618180232095678508) (lf 126455045701766) (lf 126455045701766)) (node (lf 972888033719779464) (lf 1103492968507588616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 82473305047062) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 119856096297014) (lf 909834883848290372) (lf 1433745)) (node (lf 4228243495) (lf 1008916274136809526) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 134703328591940) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 909834886801080388) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10604437638) (lf 1144024265844047944) (lf 10604437638) (lf 10604437638)) (node (lf 855787295844155546) (lf 9150593969139103825978) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 7305658325498614562824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490077) (lf 8191327228716233981974) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 864776894657511452) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 6494019616045590200356) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 85767678558219) (lf 855780693203468336) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9371846803936382615596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 134702926299198) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 882793497827508256) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 900822184887795723) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 136347495612470) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 747678911131074568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1810621) (lf 118757188763736) (lf 1810621) (lf 1810621))) (node (node (lf 120407194837147) (lf 119852807929867) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 981890277923455040) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160135155868) (lf 891813890416492552) (lf 123160135155868) (lf 123160135155868)) (node (lf 3506477) (lf 999900282681540634) (lf 3506477) (lf 3506477))) (node (node (lf 106113677910173) (lf 8412580074508629049372) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 1117015860944044108) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 6125057699778824273932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 7305766427282834440228) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 837764098019508268) (lf 972881985465417790) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8486484153190006341676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 134702523744288) (lf 5302214727) (lf 5302214727)) (node (lf 13651140118577370775602) (lf 999889287162609700) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7674638256168252833928) (lf 1144016569262653498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 20669939748) (lf 1144050653250650166) (lf 20669939748) (lf 20669939748)) (node (lf 729161) (lf 828744803935240200) (lf 729161) (lf 729161)) (node (lf 3195139) (lf 7453232285785140805654) (lf 3195139) (lf 3195139))) (node (node (lf 1279072873855819802) (lf 1026940568519524363) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 7969885227341442498568) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473723) (lf 747685506053357600) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 1144000075715411996) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1144037459110920278) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 7969786150348663422988) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 7969786164642314584102) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 8191246172719034187814) (lf 1335429)) (node (lf 125355869642914) (lf 9371981903129110954012) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 9371981940512506298464) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040878283) (lf 693636815919464470) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293049477) (lf 102263641554998) (lf 882809987549134910) (lf 95118293049477)) (node (lf 792728653582860428) (lf 1144016568389681206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 134703463465030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 111063023648842) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 109960491614280) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 1026922976333365306) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 720650714149552136) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 882787997316579350) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1144039658134208523) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1117002666804428872) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 765693309909024780) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 936836690403262496) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 2617548809) (lf 9371783753541599313964) (lf 2617548809) (lf 2617548809)) (node (lf 99739700883462732043010058) (lf 675616918174089228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958119) (lf 792718206745051162) (lf 1958119) (lf 1958119))) (node (node (lf 1695883) (lf 125351036895243) (lf 7969930297422576746566) (lf 1695883)) (node (lf 11879702695) (lf 1144024264971190326) (lf 11879702695) (lf 11879702695)) (node (lf 1531274456747098180) (lf 134704133898320) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 136905708437688) (lf 936857584076980294) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5972959241) (lf 119856096297036) (lf 5972959241) (lf 5972959241)) (node (lf 12685107373) (lf 9371972912422530613306) (lf 12685107373) (lf 12685107373)) (node (lf 761947) (lf 8191102041038283653128) (lf 761947) (lf 761947)) (node (lf 3260711) (lf 7453205266386399789082) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 981870486713974812) (lf 12819095707) (lf 12819095707)) (node (lf 6778593349) (lf 9372062992111659581512) (lf 6778593349) (lf 6778593349)) (node (lf 1876195) (lf 7453160222693544607756) (lf 1876195) (lf 1876195)) (node (lf 3473749) (lf 828759099465662500) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 7453376415266868084784) (lf 581639)) (node (lf 102816082665643) (lf 1026915279751970860) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162573) (lf 134702523662358) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973613744) (lf 972865490375082016) (lf 15973613744) (lf 15973613744))) (node (node (lf 5436088337) (lf 102263641784378) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1035947767908483126) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 855765302188163080) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902529118) (lf 7010483406417541988374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120407194820755) (lf 123154631229526) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117051) (lf 1144019866924712000) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 101164197412872) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 7674755346455666966554) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 900805692481929244) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1144039658134208588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568224772871192612) (lf 7969732107153134878732) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3318163) (lf 7969876235535350530084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 94563100622859) (lf 909834889216999492) (lf 1138699)) (node (lf 11068262641749675245580) (lf 9150593961442522431532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 855775198598119462) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 105558217064459) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 8043645209526441345082) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 7674521149379438624776) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 7453250300183650320406) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 1117012563684425818) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 9150611986836148224064) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621479582) (lf 7969903241739952013320) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 792721502327144480) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 1035913683047989276) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 1117019159478976598) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846534) (lf 936849886958714892) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309935) (lf 882806693175001126) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 8191264187117543702566) (lf 1335431)) (node (lf 125355869642884) (lf 94563100704812) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125705) (lf 9372063007504822370404) (lf 119310502125705) (lf 119310502125705)) (node (lf 15973761226) (lf 765694409957523478) (lf 15973761226) (lf 15973761226))) (node (node (lf 774704907479523466) (lf 105557411676171) (lf 7969903271426765963326) (lf 774704907479523466)) (node (lf 1433647) (lf 981890277923356726) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1103492972131467326) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 12349243496) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 1008916276754251848) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559979) (lf 1026922976333447226) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 7305649318299359805448) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 1144040757645852683) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 8486484168583169130568) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 882786900220870668) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342667) (lf 828753601907441700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 837755301926486044) (lf 7969903260431649685546) (lf 11074084997)) (node (lf 7046750217) (lf 9150449846254446313516) (lf 7046750217) (lf 7046750217)) (node (lf 13893198019) (lf 855760903269236748) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 909811797056897050) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 126453166161974) (lf 999907975907491910) (lf 1433759)) (node (lf 12819226795) (lf 125351037075510) (lf 12819226795) (lf 12819226795)) (node (lf 186923151458372) (lf 7305541231908302716936) (lf 186923151458372) (lf 186923151458372)) (node (lf 1007707) (lf 936859783100235850) (lf 1007707) (lf 1007707))) (node (node (lf 153937533730824) (lf 125353654517836) (lf 153937533730824) (lf 153937533730824)) (node (lf 12684992669) (lf 900825483691229248) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 828759097586614280) (lf 6510321741) (lf 6510321741)) (node (lf 3195179) (lf 7010510430214329516058) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 126450683002956) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 8781325796003048243212) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 7969786163542802956324) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 1035913683047514123) (lf 7969903263730184568880) (lf 1630343)) (node (lf 12550774955) (lf 981879282807259180) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 134700241584150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974931) (lf 792723704303190052) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1008908580441292858) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1035951066443415606) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 936830095480979464) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388959) (lf 6493992586751244533782) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 1035933474257289280) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364418639) (lf 855758702970912776) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522869) (lf 6125057710773940551712) (lf 3522869) (lf 3522869))) (node (node (lf 1008894837821505680) (lf 8412616103305648078876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 1008926169741606998) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099004218327990436) (lf 7010528436916257636364) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440993) (lf 936838889426518052) (lf 3440993) (lf 3440993)))) (node (node (node (lf 614411) (lf 981879282806915083) (lf 909835988728627270) (lf 614411)) (node (lf 11068532859376786243596) (lf 9150620983040286703660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040730831) (lf 134702523793446) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 91269398069286) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1008911876090232843) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9150449853951027707962) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034163400) (lf 7305604282303086018568) (lf 15034163400) (lf 15034163400)) (node (lf 3195149) (lf 7969786155846221561878) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 1026943867054456843) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 9372062987713613070400) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 999900283084193824) (lf 3408193) (lf 3408193))) (node (node (lf 12013854883) (lf 8412697168098940895260) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 8486511200076538052698) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 7453340366678639755276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391859) (lf 972878685722574886) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548875) (lf 3408249) (lf 7969849215037097885734) (lf 548875)) (node (lf 368677) (lf 8486511165991677591580) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 9371972930014716657754) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 7453376395475658784780) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 972891881070067792) (lf 1155085)) (node (lf 95119232770189) (lf 102259682132022) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 134701315325990) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 891809493175287856) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 1035933476740448320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 8412616119798322495546) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 6493974564656153624584) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 999900282413105174) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 1117015860944044043) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 1035937872303718472) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 8781623031379431981064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178821) (lf 7674737335355692335136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3408255) (lf 972868785957175334) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1116987273641377836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 134702523547656) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693645) (lf 909809598033641494) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 5771804683) (lf 7969885260326791331908) (lf 1187979)) (node (lf 3154468903) (lf 109956263641142) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 972881983049498686) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 1035937872303685643) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 8486484160886587736122) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 738665112659066888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 8781559988681230073878) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 8412490002516081475612) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 9150593976835685220424) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 999880490532716556) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178833) (lf 7969741127546529169444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 85767007469579) (lf 101166881767472) (lf 11074183301)) (node (lf 1333122666856742920) (lf 8412616112101741101100) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 59928820162635) (lf 134701181468708) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718415) (lf 792721505279934496) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 139646432886795) (lf 999917871512141912) (lf 1140957193)) (node (lf 1450033) (lf 123151745466422) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 693635715602530312) (lf 52232641372183) (lf 52232641372183)) (node (lf 208915397443676) (lf 972891878654148688) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 85232590957989897477251082) (lf 139646433067019) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 9150485886046581620800) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 792708308187611144) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 7453277323980437848090) (lf 3391789) (lf 3391789))) (node (node (lf 6509830173) (lf 9371783744745506291740) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 1117012562409111628) (lf 125357547602052) (lf 125357547602052)) (node (lf 59930162520101) (lf 8191048000041778364428) (lf 59930162520101) (lf 59930162520101)) (node (lf 3391835) (lf 936849888569327652) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110510650499205) (lf 94561624227851) (lf 891817192172601406) (lf 110510650499205)) (node (lf 26941055131685) (lf 1144008871808516140) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1103500666297057306) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 909817294615035940) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1144039658134208566) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 6051207670890045292552) (lf 8120967257) (lf 8120967257)) (node (lf 140204243271870) (lf 738672809240461334) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 51129505521677) (lf 1008926169741606919) (lf 51129505521677) (lf 51129505521677)) (node (lf 1144019871287591070) (lf 8486484164185122619456) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025195679) (lf 882780300735184904) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 7305658338692754096160) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 1026906483658948636) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1026943867054456918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 8781415867995595816972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 828759099599880230) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 7453376409769309945894) (lf 1106053)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 9150612004428334268512) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 909804097522712588) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 118759604682840) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1026922976333217846) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 1103500667773452336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147479) (lf 104465953882174) (lf 8121147479) (lf 8121147479))) (node (node (lf 10000416900) (lf 1144019866924613643) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 102260353368122) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 7674566185375712411656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 855766399552307222) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939724) (lf 1035953265466703883) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194036617376) (lf 1008916274136924232) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212113) (lf 720657313635237900) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227975) (lf 8191264183819008819232) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 9060139019) (lf 7969786166841337839658) (lf 1089541)) (node (lf 126455515504774) (lf 8264979109117012951084) (lf 126455515504774) (lf 126455515504774)) (node (lf 972891882211819656) (lf 1103500665089097736) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648378493358686254) (lf 738675011216506906) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 123154362794038) (lf 7969930296323065118788) (lf 1695889)) (node (lf 7449468967) (lf 1026930672914726966) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1103500669249847366) (lf 14698569923) (lf 14698569923)) (node (lf 206716307046488) (lf 936856484565352516) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214780937) (lf 5771984907) (lf 2214780937) (lf 2214780937)) (node (lf 846779546229620890) (lf 9371954898024021098554) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 7453232278088559411208) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 972859989864153110) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 900805692213346332) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9371972920119112007752) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 828744804203675660) (lf 6778806307) (lf 6778806307)) (node (lf 3375445) (lf 7010528450110397169700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 85771235803164) (lf 7305793455477668479024) (lf 73735)) (node (lf 10994466657705893576714) (lf 94563771973676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162629) (lf 107762072641604) (lf 59928820162629) (lf 59928820162629)) (node (lf 1949904) (lf 891800697082265632) (lf 1949904) (lf 1949904))) (node (node (lf 3288473609) (lf 900822189384204346) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 139646433148982) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 765693309640589320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16376365244) (lf 122055723647070) (lf 16376365244) (lf 16376365244))) (node (node (lf 102814874558611) (lf 119856096297046) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251522628260181950494) (lf 1008911876090331200) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 909828288926007304) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7305766421785276301338) (lf 3522861) (lf 3522861))) (node (node (lf 123705863954589) (lf 8486367050803601473564) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151012419) (lf 1144037459110920268) (lf 56630151012419) (lf 56630151012419)) (node (lf 59930162274341) (lf 828752500785184780) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539291) (lf 7453340379872779288612) (lf 3539291) (lf 3539291)))) (node (node (node (lf 109960357789828) (lf 864785690750451723) (lf 999903583229689918) (lf 109960357789828)) (node (lf 59926403964941) (lf 9150566939844758159404) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 134700912672800) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 90169886441508) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 2523186) (lf 7379562422871689527354) (lf 2523186) (lf 2523186)) (node (lf 991321) (lf 7010438362724686807048) (lf 991321) (lf 991321)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 1026940571136852058) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 9150593972437638709312) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 8191246156226359771144) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506491) (lf 7453250305681208459296) (lf 3506491) (lf 3506491))) (node (node (lf 3422871587) (lf 981870486714236956) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 1035953265466703958) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 855785093665898508) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 8191147093527231856678) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 891803992664358950) (lf 1597573)) (node (lf 1026915284114751620) (lf 9372062967922403770396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 9372063005305799114848) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040878251) (lf 720658413683736598) (lf 16040878251) (lf 16040878251))) (node (node (lf 6346382602072256233604) (lf 102258474139659) (lf 7453376422963449479230) (lf 6346382602072256233604)) (node (lf 846773498580123788) (lf 900825483422728246) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085573321) (lf 134704671424600) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 114361558532176) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691175955) (lf 981894675969933319) (lf 3691175955) (lf 3691175955)) (node (lf 11585104751532957909018) (lf 1116994970222952506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 6125057697579801018376) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 7453376400973216923670) (lf 3408153) (lf 3408153))) (node (node (lf 2214846491) (lf 1117019159478976523) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1144024264971305032) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 792714907673296908) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 8191327234213792120864) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 85765531074571) (lf 7453367404769078444074) (lf 4630814725)) (node (lf 7046750245) (lf 864785691555921964) (lf 7046750245) (lf 7046750245)) (node (lf 12175202411205714526218) (lf 1103466580496564236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089199) (lf 101165405732890) (lf 2089199) (lf 2089199))) (node (node (lf 1302663) (lf 125353654517814) (lf 936857581124190278) (lf 1302663)) (node (lf 12819243183) (lf 5771984950) (lf 12819243183) (lf 12819243183)) (node (lf 186923151458386) (lf 134704670769240) (lf 186923151458386) (lf 186923151458386)) (node (lf 1121531563521802424) (lf 972886381096009798) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 153933775552520) (lf 123151745384459) (lf 153933775552520) (lf 153933775552520)) (node (lf 12685107357) (lf 9150620990736868098106) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 747672311913824264) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 7453223280784909303834) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 1008892084880850972) (lf 14966579355) (lf 14966579355)) (node (lf 6778626117) (lf 119852807929932) (lf 6778626117) (lf 6778626117)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 1008892087766876188) (lf 7969885249331675054128) (lf 1122439)) (node (lf 11745468587) (lf 1035922479140929580) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 882787998591647766) (lf 59928551661581) (lf 59928551661581)) (node (lf 1704112) (lf 87970863185952) (lf 1704112) (lf 1704112))) (node (node (lf 5436219409) (lf 102260353220619) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1117012562409111606) (lf 12953460909) (lf 12953460909)) (node (lf 8120901719) (lf 882786899952435208) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544902529086) (lf 7453205264187376533526) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120409073901723) (lf 125353386082390) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117039) (lf 981890277923536960) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 7453340364479616499720) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 8191264180520473935898) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454621) (lf 900805693153017884) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1117019159478976588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422339960868) (lf 828753600296828940) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342687) (lf 7674737337554715590692) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106507) (lf 94567060389932) (lf 936856486981271620) (lf 106507)) (node (lf 11068532859376786292772) (lf 8486529189186280128556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448523) (lf 1103500666968145956) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 909818394126663718) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 105562176667712) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 8265006138411358617658) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 7969669054559328321544) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 8191120063133374562326) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1144034161180262490) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 9371972915721065496640) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918371161129118) (lf 8191264170624869285896) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 855785095008075808) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 1116978477548617756) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 1144040757645852758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 101164465848332) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 891813892429758502) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 909818391173873702) (lf 1597575)) (node (lf 1368103) (lf 94563771793452) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 9372063008604333998182) (lf 119311039013061) (lf 119311039013061)) (node (lf 15973761194) (lf 792716007721795606) (lf 15973761194) (lf 15973761194))) (node (node (lf 774704907278172292) (lf 109960223064118) (lf 8191264200311683235902) (lf 774704907278172292)) (node (lf 3288719403) (lf 1008911876090232886) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 134702925938750) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114800375) (lf 882809990501924926) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838921751) (lf 1026930672914726919) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559963) (lf 1035930175722405946) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066955) (lf 7453223270889304653832) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 7674755344256643710998) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 1144050653854679160) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150566955237920948296) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 891794099475628044) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391821) (lf 7010510435711887654948) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 909820590197129258) (lf 13221568645)) (node (lf 3288637449) (lf 900814488574951468) (lf 3288637449) (lf 3288637449)) (node (lf 14698537163) (lf 882782501033508876) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 972862191840198682) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 136348502523958) (lf 8781650087062056714310) (lf 1695903)) (node (lf 16040452267) (lf 126450682921014) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 7453115184498247565320) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 972888580119265354) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 126452897726540) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 900825484362317888) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 7305703361494888349704) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 7453232287984164061210) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627843104918) (lf 7379535384781250838556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125357748953282) (lf 136347495612492) (lf 125357748953282) (lf 125357748953282)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779)) (node (lf 3424599) (lf 792723701350400036) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 1116978477548142603) (lf 8191264192615101841456) (lf 1122313)) (node (lf 12550791339) (lf 1008900880974135340) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1103472078994309146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 101166076821540) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 1026922976333217803) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1117015860944044086) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 972858892500008968) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 828752501456273430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539944263818) (lf 136347495612427) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1116998268757917760) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 7305793433487435923464) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 7969732118148251156512) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079196) (lf 8486403079600620503068) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927851487757353094) (lf 1026940568519524438) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 134155788124324) (lf 7305676342096147333132) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490145) (lf 8191327236412815376420) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155211) (lf 981879286095626284) (lf 936857586492899398) (lf 1155211)) (node (lf 97318390292645) (lf 9371981911925203976236) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 855775196920397862) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 792727002838073386) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1026926274868150283) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 900822185156345914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644833497) (lf 7453178234893030866952) (lf 16644833497) (lf 16644833497)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638229) (lf 1026943869671735392) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691323553) (lf 109956934762568) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 8191291192222633558024) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 7453340377673756033056) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 8486484144393913319452) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 9150593986731289870426) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870067985174806694) (lf 7674701295563557027852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424627) (lf 999900283486847014) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p33556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7400a80688df71bec04749bd93560d144de519f824e004c8cf4073807e01ca934c07b2391499e38e878ca4cb058c0ed5263873210ea930c0eb24bd1e5e4098796a4bf020c15980c2a4bb0b64061525b870e076a92cc05b056a030a92bc403091d49560d0807901e20bdc8e4470f8e1e0292880c58322011c1638280a4a48b491405247fd90321ff43365253823e2c8a928c39d0781493e0238108a49b0b5c1c6524b86260d22924c041013146b605e80b72359491e2c18494a48b1c2c3bac7f30ee946ee13282dc8ddb003405291bb0dd9490e3ea8742a48303d4920412b80b204aa920c059037604a291fc37d06191e264018788a47b07d414b523b81ea47a23cac7790f2948e63bb87d50e4148de9009235a31e47d237dc6fb014948ce0fa8212a4631c1c0525101814a12548808704a45f0ae4327424d86260932916c533095a1544286522b8aa23042901c05b240548a60da82b706c9489e1648374a44b0d0c1b75223904e1da640c8768a4431fcc3a0521f89a2168a90ec057243700ec8cf513380ae00ec899521985ae084a90bc7ad0ef21c0a1efc05d08f20e741ef52158e861f54380521381ba0a3416e521180fe03741468096a41f20243bf4229856a08a2906c6ab24171b1c4038819102d473e05580b7239d482602c920781ea04aa902c4ab09de14d48cc5203856a46b23eec7dd0b11480634586aaa3ff209c3e3c8190f8d47f634886ab05fa08ec1b751fb8c5a1942404c80b10111c3638680a4a3f312742d451f78f821f8441547b190321ec28c2c2e305dd1d9e1b791850ecd1b6634a85550db147d617182eca3e706d41b451f18c02439a8f7c2e5068e0c5a8d8c0db2361208e4128823232547b623e80c2a3d7039432b51e980b206e409351e786fa03840ed51e5849e478e05291bb0e7947860f685ed044d477e4018732a3bb06e4096c0590259472602880a5239204928edc8250ecd476617690e9a31e1aaa04dc07f01351bf640986fc8fcf19b436390e90ff51be637c86d88e6f19b439b87e6812f010c04b51d790261cf28eac1d70721474e0cb8165014a023437dc70510221bea384c7090149474605283d70e121e3e401878e87b70e6426383daa39f00ec03451cd810a11dc06151cb90061c428e4c71110061c228e3c043042546c603f817d2361471616091c380b608a28e0c7f30e3d46fe03f80988e3b204c38e51bd890215ea3c5c8110f1546ee40987068f371c7c3f9879a82bf02040af51b981560b728dbc0d900d11cd607a81268e271c4c3f987348e6f20943fd46f18de21cda8dac03900d1087639b80a50de21c3210ac215002a08728d9c4232355058604080fd02c146c60208096a35f016c16091ad83e608a28d5c05700dd46a602e839d07c5469e00b91a58056084a8d1c03f21e9468636b86f990461be440ac8150d8d467e0708068a1bb02040b043638d1643721b0c363017a0d823b2c63d0dcd1bde37b8764a2e745cc3b3519d83fa07fc341519b844a3bba8ccc4b70deb1edc35686f51019465e29f81c70b1146560a0816ca3271a2c8bb515fa2be1d9a8c8c2ef231f201c3aac8190ea9463640386aca31745bc2c346f390121bcc3bf836ea3130b1c1b751878d320f3426551858df21dea8c1c1f50086085a8c0c6970db145fe0e58370a2fb1dec3afc8250ebd45ee2c391798f6220643ed51778d761b623abc75706e21bcc3bf5175904645ce4128752a2e30bbc88ec6c7223a1d5a8b7c48b0c9d45b608f82fea2d7089417e47ff8ffe19b28b4c7290f67202c3d951678d3e1b9a38cc6f50e3145963e687e10edd458e3d787c5904a1f128b0c7c522bf2094402515d81ce0b72359c6850d653c6e08f8f1aa2b71bcc3b182fea2b31ebc3ddc8250f75455e394915590161d5a8a9c38d22a30b6c16980c2a29f1a7426f914d823e13328a5c33b0d9d452615e8262a28f1aa48a2c5870fbb202440587dc8bb31a1c2ec51438d2e0d1417e514189aa44fe25484b4a27b004c01483c0a27707dc0fa832ea27307d41428262a26f0d54195513580ae44ce0718068a2630ce41998a2aa1ff0e9487f512fa25e35f41fa8d6ca25f448c6c083f91ad544b60848027043144ae19a832ea25302ac0578572a24f0ce43675125815e02fc0ee512388160fcc6b8512180ba0f7a035c05701c201aa3c8c7910fe61c4a88fc6c70fd64476405881aa23707dc0fc8682a233017423f83dea22f1a7c2b8511580ba1acc35083e6a227193c32b82b9222312240614e2b9d9638ac2618eb8a21f06c42b9510d835a0772885c0e12213015c03441e581c2015c211806a83bf079405581de8d7313e435c51078d0a1ae2882c05701c601b2881c48f0f16440640887a6a1ff021423f8442a1fb167436750fb8b1e1b3a87cc1b103ba164436750f3810a0e7c879457588f20174209839d07c115c62ba80bf0ae143de02b847908360f8287ac05701ca108403550f388ee110a878c6c706de205c40c877ca1df0cf436750ed8a1643ae36387c521d3209440a50e78d56174c872c8070fd320643f450e384ee4386363874b0ff2207286fc5330a19437635586d721b7201486cc8251045435e34784e30d59435633e86790bf617d41618228a1a7184c27886aea1a31a4435650cf8cbe0bb2866c6bf05ca0d0418a423183f60aec11850cb8a661af42a884ad0a15) (ReplayFast.packedGroup 6 0x204c2d846c790421b1a40dc81f0d8d205e40b86c69003207436347fb90361b1a336c8010cd91f963fd866c8b631f942d84fdb8626068415483488453016c1144fcf8d7a48b236cc6bb0db13b8e0d791e69007020c8a44751810644e2221c0850885027e03f809e8bb71a1c2ed422d80b608b2115c05b045508be02d822e84c7020c13143e180ba0f82038c05700e1027603f809c8253016409445df8d0e177a2eec6870bb901b602b806c8d6b1a1435a46b78d0a1ada0aec08102b9056e040815a87c701741f143e580ba0f923a5c6a10d651d0e1d291188e7b00f488241e5807e0792118c05b046101a616291ec801b003403492091d451cd611c8cfe8e6706b438fc0590e6901a6006806924123a221e9c5bf0059062e3ac81278ff21d2a034c069001a049c02c92070472336a093c059240e39da052c339052501be0d6812c80d3003402c806900de0294744406f81ea3a22034c00d00de01a4093418983161b340c4412780b23a0407a80a5a39e049a034c3d3014a01a4388c23b1eb101a615181ed0e22016411981270156473c034803d1ccd1c4607780f504a21c1e72881651b410f9e03d831304a61d0c3ea870104a2000404543d380b206b48cf42cb84d2099c6e9425180f606841899239028501be1518fe51e7e01ec0d0831300de3da406980a51bb209a40b282510e861f54380872107a5029601c8059236d01be02c81ad024e03d473b400d801a0b2c80290491ea240d47858053054201e40cf81ed07ce3dfc069927d1bfa09a40b2824f0e7a1d0c40987d50e0e1c04052808b005e00d4849805700de43d420b909b08ce425a1f3c23324f63f3a165c2cb1e8e3fac8168efb00f2068418980f100a60ab40f682f704a6025c39f873d0e86200c40987d50e221dcc390812524960d3c0a1836b038a15640b18f7120be03840d881da85970a8c93e871f00a60b2c7a18ef51bc2032c1198fb1007a49ec7b78131207a0b3603c805700d201bc0728423083a40ec81b903908a200d423391d285970a8c03d81ed05963b446da81a10626032c13482530e861f543808721059a3b5c0b283d3811600040a142cda4f608cc77142cb83da01ec15182cb07a6371479a80cb04d20db4127873d10261d4416643d385ee06940f6807b05460c4c129873d10261dcc925836b06da0c147bc42cb859608cc885803d1e6d0b2e07082f7034a07b403d80530546015c18980f104a6025c39f873d0e86200c40987d50e221ccc38387730e420494113924b069e050c11985e106d60b2c2ac816300d2076c0528017007a02fc0d883d307ce3f6a38fc2a300ae3f9479f8eed1bb201ec0d0831301e209a412887430faa1c840a181651ed2486c73b400d801a4aa204cc07f01b60262249c7a70925079e2cf81de812f01e4953400d801a49247f58fe51a5e3cfc776807b0626068407881e70292050c04b812f1ed11bbe3688570812f058c03d82a301b6025c377924520391bbe39e88130ee61c1c377409780f601fc129825103d6099404b8fa283cf0c4c03d82a30e3e1fcc3a0825304a2079c0f58265238e3e8a922c1331432406a2adc557239204942ad87150eee0d3a2abc5590aae49141a75249801a4a5c924528180820422924d29b055a01e40d09249062607b4129873d10261dcc925929506d60c12924c07f1dea34e40978f6f01b63a040be9248943306c42ca81dc801b4aa450c800d252e3fac7f28d2f1e7e3bb46ec82a300f60c4c06781a1006209a4128873d0e86204c3ea87070ea21dcc380808b02c605947b486ef203a4a041b581df0b2a04cc80d528185460b32377c0cf009e0a8c05292810ab640641a5836b0266077c2cf901a801b4a749548a1900f206840068feb1fca34bc7768dd905460c4c02780cf01e200c413482510e7e1cf43a1880310261f5438887730e020494925834f011604bc099855906d6058c7b4901b203a0f3e2ca81de801b068403c8053055a4aac6a0902d1df637ac18981ed01e2031c01882530e7e1cf440188130dde1ccc383800d044e02941c983cf0bc2118c82a92ad80ba0f9a955c2ad00a6068403c8507255a0c4c0f682530e7a204c383877324960d3c11c82cb06da1b4467980a51a1a4aac2318d77036215ea956c2391a714aae156855b0ab24952954d005209208e46ab4a1994324a7679f929b99fe08e47a34a19a53a01e40d0929b034201e41568a19205a3bec18981ed01e24a9e0a49239a442094a50cc2ad14320dac11c9238a54b1654951c1b10af14a668928578a473068403c8d3919e60c4c92580f12472052250cd299047234e465f831304d22a0c50c92a1866a0cb294cc2ad034201e411c82c91a7233cc18980f125314a7e31b86eaa53b4a7479f82f71da14a7603c81a1252e4a6e7f58fe51dda3764151831301e209a494cc14904a24886910871ea52f0bdc77d823919e51dde3ea8776a52b410c11c8d4ea52719e437452919ff20bdc781479d8ef21e72947c029078d4a3604081b724e14a2e10590e6a51306b4061528780560f1a942c0ab015e15ea8dac0e3236947461fa91d0a3c7478c129528380ae00f4036528181ae11a4052470b8e16029293fc039221549f601c8057236d49ee01e910aa4f30e1c1825277807a44d293ac039226949ce0758479018549c6075926f88f6030a935c0e324d549b62638bb6a4d7)) (q (ReplayFast.packedGroup 6 0x495e1d483a70d0549567fc92790019492e0d7922d83c6076c2a5817f0d9d478e2349110a25b00348998e76a22301ec154831323c543060c291bea15b19343104385870a1b3a7acc47907c13cde93d8f37046e3d62706c1af2459372e6e580c901aa38326e5cdcb019a3e2a83ec191067a0b7282ed21d1a9d40fe11e903ea0b7062c13b505588d21c12828c0590372030a821c027021140f61c086ce9e4b08f47925039835a496a81ad17d06dd40c6020809a9eb7191c3724f5588ea11a47ad864d1ea93eee7dd92309f633ec416e502d8b6a1762744c37f056e49ec74450058c6e18827f5c197033e3b5a7ddc2dd23ae3ec6132824e9e930e1c7a44fa385720b727b8c05925113d1e0d081971efd3cfe06084a49df70dac1c38fdb0e664a4277ac1bd06bd3b8e02091be9ba703740218dd282870c4c0d081429d133b8c07682dc86a70d4c0614deb856e06f49384dd3851a026a065c1bd019535e61ca83d49a8318e406140ed867a0a62006c0ed001a410a39ac04b078101a60dc805900d10036076800d20611c462a086c6859b121495640cb858a4442045c48507c900be2da8622801b03b47a48dd303da0a840068269049e490c065807b00a603b4045819702ca3cfc3868031005e00d46a7907523464214233907d082e46aa006c0ed1e9203b46f9808b01da003493e8d4f025e3a5491d8f0281db00346bc80ed1fd640b481c8f71059a40d46a042cd9bd63fac1538f471ee2059406480331f7601e4029803d1d1248ec77d91092356039482d813120ba108c20e905120aa00d42288467200900ce1368032818f05fc0c086ce806300c4063912c81db35e40068dd30e6a1c4407682cd025e3bd27b7c2e306290b3615081ed059a00c479f42cd9b4248ec0978db481db034c150805301da378469c82cd1deb3bd491d8e80859b04c4740903d00760b322adc451011903b6076823b1d8648ec79240ed9f4600bc0f6819700f2034c0e082a100a604c47b78cbf19b635d41348035049e35848eb9231021e008401483c1083e03b42ad8d729edf04c40178f6f006a08ec8d590c1084642b27d1c2a103da3cfc7b7c23b1c1d3cfe069816504d244b239acdd3054235e40068f3f1e86371479a826901961cd493d8ee31e6e058c0194f3f9ba6022c7d88f6e9ba73cfc7d18fe49af3003493e8d791a82374c81a8f70a49311e4890524785da1d543be836ea06b04bc744923b1df5374e81a8e889af349f40068d791a723a0491d8ef5206a04bc7b74d79a4fa35e46e95245a3b620526bcc239047635e291cc39d2241467e01583c2a0331a143674dd39f463cfa6bdc4c70249156e231846908ce11ac6bb8d691af606f402e901881173e8c006823b0ab63e4411d8239046607b4045921d1af10b2e1ce92ac81173a5414f82cb049e490c380808b0196383a045ccdb221649ec771802f0116374a165c269059649ec65f455b8472467c2ad927f252948b60be81da8ab708e41be80db035e49f42ad81daa4370c3c1af408b82c6022a90ac5e12559481e02191bea3df3e2c23584691f261b8c7c74c5998b21b3a8f3c19f026648c475f84690b2a3b028f0c7e50ea5474e01e9108a38f179c8dbc39507ad467e93e8d0ca30311e49565149807246fa891c49d0cad407e37182c506cd406e88f85d4a0330b140614fa3801a448c7b48fa3203d403e021900b81be46fa7d1c0d3032e0a7c93e8dd904d205940198fa3007a46ac88480e5203239dc91d8eed00a204c480d8423083a402c807803508a2119c37d513981be026a0f5c39d078900ce01981eb225b022c90a824ea247448c80fcd2f048a407a891d21d1ced44661d183a10d0544560d18704a20b060c0c286ce8133010c04c50399d12487481c50f58076442286fc81b212f1f7c2c35093808e043a830c0f5239e04a27d8c23304723ec493d8d38a0bf03a4252504988b21e9440d503b8ff645548fa50399a8208f4830503787d2140a81ac04102fa026280ec0f5021d1dce12991d70ee5156e0be8cda835306a42ad45578352155a1f3c2a907cd1bee03b86fa8df31aec37c50058192474a128c2a904a1093603d824c904b034492b482188d2491a40fc07d24c520761569254903301548f043db88de0f6a1b1c6bb06c5205e34291149027011c896481180ba49ca405c6bf23dd1ffe02382128ff31aec8c047f7881a448a3fac04702251ae634286b88a271af4289450f8d7a143a285c6bd0a15050e03c8142811f01dc047424f80f6093a0a2c0790289052603c814887af01541eb408b80ee022a21bc07d086d0f5602a83d487b301541ec414780f2051a113c053044d04960288124886b01f421a443980fa10e2046c0770119094e03d8252887701f421d46d58d761b5218ac6bf0629144635e85108a1b1af428647f38d7a437a18dc6bf06350c6635f8318862f1afc18b46d78d761b5a36dc6bb0db51fae40587fe8f7f202c3df476390161d8a3f0c80b0fd51e7e40c88168f0b20643cf474790321d1a393c8190e4d1c1640887048f071e143c147718f0a1dc23aec7850eb91d3e3c2874e8e5f1e14397471b8f0a1c6a3efc7e10fbd1f363f087cc8f831f843e047b78fc21eda3d2c7e10f491cb63f0872c8f471fe43d147ed8ff21fb23f2c8250fc91de63bc87f68faf1de43eb47ad8ef21eb23eac7d50fe91f4e3f987d28b63) (ReplayFast.packedGroup 6 0x21c0184185800200340c281c101aa372c93a8d72830b000400680f3034206140008d2f001a417405080c522660e1c6798d7301e2033465f817d1c1a286404b41a18002003407980330001025e15381ed1aae35dc18982f704a6025c39f874123961dd40928559069d06160008d2f001a0614079905d0142031415381ed22660e1c6168cf31ae635d407880cd197e46c40be8e0d051e09946ab824f21f20bdc39f8d77239613040924185806603ce68692751b9500ce75e80cd0063336c93f8da0800300cc01880011e6a04bc71e92091da1000601880331a5e0684000923b0352155a000c00d1a5e00cc01880f3000206840c29209037d061638f8f4703da014c3b99111030a04bc399418586260a9c0f6805300f63b5c9398f8e81e700c47a3800d1a5e00cc00081a1030a06ec3b980f3025e06ec79241b98b820f4a0c2c71f08f63d1c15381ed0ee60c4c129874123821dd40798135025e3c842c981850da20d2c0e28147032b141c2b941858b26060e23d857881e707b4153831304a61d043ba8ed701e204cc17b80971f1a0d3c28385930ddd000615381ed00a601ec00082b701e602ac0ca81b9037a060c0978f031a3e06120c1c2b700f6060c7bc81858e1a0dec6a740f38342061438f82a700a601ec7f58557025e3c7c68f80f31e4506160d0924100020adc15381ed00a601ec7f581850e1a490c3ea8253061e09bc0978f0306f60d9436886e30c623c9a137c1ed054e01ec029870d2486094c18787d5056e3de41bd83650da21b8c3188f92830b0adc0c2812f1e0620441bd86e306cd06162318feb056e3b5c8f780f11ef20dec1b2857b061e0612000c1a124120002079c5830e0a1e9c0328494800306840008f4703da014c1638773037e44442a780f3035304bc79240f383da0a9c18982530e821dd439f91cb1f163b5c23380f102660bdc04b81251fb60d3c34a84ad09960dd43c187c280031c7c7a382a703da014c03d8773062644440008d1f01e204bc17b809703523e3a000c1ed054e1dcc189825324861c043a091c11e8e014c88884630a9e1c1c62c812f038a3c7c62d881104a2051c23382b9000203cc2838f170af61b7464e80dd1b6a0f9c046826f08a643b264ec05d018600943b292ac98b307b4153831304a61d043ba84631dae03c417b8097069e141c368857a8ee73dfc0978f0a8e0f0a9c0f680530626444412984630e8247043ba8fdb06960bdc3688ed70af6141c0a4814701de058c0b2810b008236d22abc23d1f21068611e8ec2830b141c04b41839f1611a47c740319a5e00340188e3d1e92060c07380bd035e06b40d88f511da23d5c7aa82a703da014c03d81a51f75060e63280e7245900c600680e7006634bc0c181a1030a00c40d781e30b3e039c0d781db02fe060491d8c59026632cc3674031801a34bc0198183030a068407382a703da155c05e8195035a06c43838f0b026642742cf81df02c605f46fe91bb00611c1e0f6805322221c1c399cf2308ea1934793470783da0a9c189805300f603c417b8097035232722abc0e703da076c0f18163030205fc2cf85570e6631622abc0f102661c1a0c2c2a703da0dfc0c241a1801a34bc0198183034206bc1bf82b701ce076c0c1817d02c60a9c0f68e0e83431dcc07382a703da014c03d81a1017a06540d681b10aae426c92a909e9a9f490c7d84557854e07b4029807b06264444129873f2396347c07882f7024a025c2ab8c9d847a430a0d0c0e703b6058c0be818102fe327407382a703da014c0d0911104a203c46a782b91c1f08f416e82650062383a6a7c73310233c7c2358f268ee70a9c0f68185870e1dcc83441839d2a060c0738387030a06bc0f1859f025a389c0998ebe830b0e1c07381ed00a606146a781db03c620442ce807f20f9353e0ca81ad03620a9c0f6805300f63a8c71392891d8120460c280e703c620442cb8ea31d823acc0d084712221061607380bd0572078c2cb81848e0f094484e41859d463b1476081a108ea44420c1ce9501ce0e1c0c182b7035e076c0f1854b20fa0e1c0c182b70309060e15381ed00a6060c751838701ce0c4c12991d70e0e389c0d6903903c6058c2a5912d03220a2c91782dc8e0f01ec3838ebd02c6479c0ef4183870e07b40298183030b484c0c24d1f9e3e11a47914185846a399a0c1c0e7017a0ae40ed81850306347c64ecc9d0d9d347e0d091111d7a11ac762470781e2094475140339a5e003477d87071a1a336c6a78cff0066355c1bd830480670a9c0198f69203a33ca019c041008e32fc0198d1e9ed307b4153831304a61d043ba80f105ee09440e28fda8e0f003469791330e0d00ce0b280328e0f38f4153927700ae46d4383912c9df734bc15381ed001a039c7b49263243a33fc6168efb245a0a9c0f6805300f606540d781ad0362355c6798d7725130c4c939c0f105ee06a404b526399b649dc153926302c649fc89652639d2a496e073838703be478e24e80709ed300340738d2f054e07b40298f69243a33fc6168d7323c648b477dc37f1aae1dce18987731df53da60068d2f1d2a0a9c7b48cdaa4ab11a47dd51e3832a06bc0d88d5723c635da7b4d27724fe3da40b1912d9cce00cc6d04f6981ce01c493f9277070e076c0ef80bd03620b7414c86cd0b423bb627c830c9a5f44b469792551ed204bc73b92091dd9))) (q (q (ReplayFast.packedGroup 6 0x1c043b486871d8615146974ec39e4a201c76187c71c1a260c3808f478d0e1b3a761c76904f2267435d8c2d1d861e7a706cf471c1a25027a4c07900ee05c27a3cf25100e14ec27387b1096a19ac3aa85b50bb63cde10282ec9e6b448c24e80e70b4206c488943a18cfa176c2ec804b07420f02793c54112813c9686b895a9e473b4478fc76b22aa461278bc66b05dd3c2e12e912a9e07135c8cc4d2f90ba3b446974efb8b6a187276bc6750d9d3b4603c807b14313b160eb838a9d8718ac4454ec1867e0caa759c54902a614a2751c62d0c9d143e2a9850e9d2b01e403e855709561f24744c7b3096d383e335831a9c1b0ebc1db902d131d343634586ac98b7202425b865d0d591dd62dc85b70059117629f877484f311744c1827912e2151c2b28c5b0f9e1dc403c807b1c1a4a7c31b8529067e1b9418c867711c60c9c30f4c2d80f201ec19a8c2c84f318dc13c89408e670b4492e427988ba260c399856b18b61af441880750a6e343413c866f0cee1b3c875862b1116187c12b82810c62194a13cc6e7067e11744c185690ad6316c3e587cf0ee2049c418807500f201dc03d831911c60d6c31880c30ca60b6416382789a1b11744c1895b0ad215ac62d87cb024e1f24404883100ea01dc03d858f0ca60b1c68686e7056e030c16c8279911618ac13c4d0d8d3e22ec4cb84d721a11cce62d87c91a1a14c44a084ab0c6e1b9433b869f12b6265c26b87329a1b18dc62d87cf0ee21cbc3e4880908ba260c03c80770dca1bac337869f067e1b3c45d89971a1a217429c816f21a2070490f4d4f866a1b3a62dc45d1306353c62d8e0d8cf2383a62dc45d1306353c380883100ea01e403e8c5b10ba155c4b885291c1a053474086ea8aaf14d42ab4e0d867e316c42e845d1306353c380883100ea01e403d852902a605344718e810dca19bc70683189d03190c32080c3039e128c2d24c5b88ba260c03e80770a86316c245849d124e25041d8845b0f421ecc8a0895a9c7b190c0614c5b88ba260c3808d4f0a8601e403b85a50b4207042688e3d02de316c39486e910121a7c45d90d1132d38f622e89831a9e19bc707c6370dc9316e19f845d13061c046a7854318b625c4294807900ee01ec367816f063e1c9447191db063107569078370839f07540e780c2920b0cec19b8d0d120a0d044714e0d88ba260c38087690efa0cfc36f86cf0ca20cec163836f1209353e03c807d0a9e15944b8895b095a144a67fc76f10ba1cb40b84c5b80f201f42ab470180f201f429885471c19117622e86c518b61c043b787cd19fe217403b872d00f2071c0b74cff80f201f42a48e0c8e03353c4c7845d0e0201e403d89410c56222c2da86370dce187c19f825d19fd38362ab89709a9f319c22e4c5b88ba353c70688e318b6217422e86c500f201ec3438e0f1116449c48282e30eea0c6c708d1db0e49383e3c8845c9c1b1c04706898f0d0e1b3c2da86370c3e0c743734e0d88ba18a44458637066a097436786710c3d35d612e861e98b7117462d8d4f931e319e313894098b7117434386cf067a204644587918c56250222ec8110afa01e422e8d4f12e2316c4828d7511c61e443678685132e139c706877510ba054c27f8c669c1b1ca439788091c0f1b1c32c86ac8f2301dc03d8791066a1cac44581271b97081c13d4db58b6a176a6bac6bf00f201ec6ba4d778d7e35d640a82e323b60c6a6abd20b0d51353e35e807900fa34e687585569a5f1b3c19b88e29a3f09741944d0d80f201ec19b8cff8632238a22ec07900fa01dc67f885d0a9225c44a085570c6e1f2c3d1916f08b933fe62d89050eea1cac3d1807d00ee250422e848b19e718dc3274c5b8e02316c4718cb386aa316264ec2d70ca5316e35f870100f201ec9228319067e316631b86e6985b238c50cc2e30635204629e89408f87482c35646e18dc20caa3bac07900ee1dca380c95b0d3e265c26e88bb0cde01e403e807700f61c0448290d1100e1c9c3b487c7219a432c47189710f221b3c29885490ee91e4619b87910a7e21723c8c07900ee0cdc3bac85d0ee707240b7470192b61a7c4cb84dd0d1219bc38047419f9e1bbc3e447019176256c38088e306661b3c29884a923311cfe3d884b68e671ecc25a83af076e17644c7470180f201ec172870106351c1e0e0838a8e031dac377c8090d5918c623d84a30185155e255851088a70af419391f287cf004c10943d3873a1054890434f808a46fa1a5c04704310d2637e878c851f014426383db0f220492137c6870431094e2dd861c84a30a8c1b6870d0eee0d220d4c54b032506160c29057080e413a0c2c3f107f6414a0bece110bda381a079c1b301fa056a047c5e30c5d00c6066803508a2023a006c15b02be04142934001801a00040188fe4812f0104087406385161b3a018c031207e34e2019c045013500c68998e8080030004031800d215a00c4000800d1b9603cc93a80d51ae500c6019803120b900ce74a803180020314697800d070e025c0188033035a40e489981e302fa05fc6168cbf019a43f46b940979e6e33fa019c00d070e00040628031035a078c01991e319b500c60c280010142031469781ed001a0e1c018921d185a33cc92580f103da355c04b825103624992018c0311c4d06862128070806303c401881a104a23a8c7448cda8343058c92d8cda8063) (ReplayFast.packedGroup 6 0x1fc00880830046086414c4e339c6642b418991e6a52f174c94ac7ed0eb14a4619c807f01060b5c14b528985c20bba62dc33b00fe020462d48d9a1a2137446c527f810a020c314802f11c1220e35f88b7110622ca93ac7d50e19497672081651b213da67b486c6a3cf02048f390ac9bd309b41338de8a3771d548fa4e4b9ba209a47db4137826e0c22722c085010215942954e33810638cc72581651c89392e03f80831b29316e2a581d7031d220e29d84e710361fec3db8c5a8e3302140418629237504de8f780b30046470c725833b241e075c92e833b241e0df40eb8387241e070403f80210022020c0118081021e06442988549052e084c09b887f040e386472c82f71cc104de170813711ba49d41774137814e004488491850eb649d438c87b7110612ac1038137096e04cc70c52758eb61edc932c4e924c712ac25b525d80fe00840088081113222cc17182ef0eb61edc087819109d214ec2a484b7095622b270ec2e51c39392e725889910720b8c177875b0f6e150c92a88a89c97392c925c5430a82212270ec69d023e387417f4e4b8042004408480b30046470c053910923de020c040924b107a0b9417787530eb61d7c3db925d1c96498c662811f109d498e172812f026a387417f865d096d392e7218cc91c2e0bdc11c8e4b06f6391a92ec2e505de1d6c38c80210022042405391090162020c04081c106fa077409b8065108a13e49319264a497008400881090166008c8e180a7221247bc92582e105de1d6c38c87b724ba49d40e0838706fa04dc03288cf09f2498c70d82391c3d498e931813305ee39e209bc13719aa0bdc666527580fe0204939811f11b1497646e870111b1492e0108011021202cc01191c323de492c92e52739c2a362c0b28e16a4cb3874711526399aa04cc753525d85ca020c04082ef0ea6497470e811f05ee253c0a08e309c3b38741898e14a4bb0b943af91db062e05044a7925b8d3a45b2925c0210022042405980a7221247bc05880850102492c295852d0a9e129c92d856506d20b94922896505de0d1c3ad8e2319aa1edc09984b6a4b70b9492d82ef0eb61edc27484b6a4b749144aa524b85ca008400881090162029c2a381dd24960bbc3ad87b712aa495625484d9096d492e17280b30046470c177875b0e3213a40e3813d1c8608f472b52458a861a7408f84d9099a456425b522d896e487e17792138eba1ee2907c07f00420044040810f031147ce00880230425479e8f382f71c2947be05880210251479e0408e30a3c709bc14c4e338106020471951d792f60d1c45651cb8022008c10c51c185fe444435551bb805e24f28dac6bf0f3d46c60428083200942b603f80811c7338e48568e4aa2b7456c4145199a2220bfa896c0811c6d444637b880e916f02140418629116d43e61719170a1d7154c28648b7805e22da3f5c7eb10513a2674487faa1cb3c9425a50c38c6e194a856c1651b35427e15a906884e71d543cf827305e5080610082030d05427686584dd0aa21f1c3ed8588a0fb01ec14f870ca0d307cc115505da2720cf48df50578bda0f62829c245200135fe2c085851afd413e020904e9bfb11142288dfca09f0374141809aa07f039c81cc1af018540760738feb8362030a7f2ce9708063a427ddc2b304fe3ec60fa82629047208c4024f93a1ca1aaa7c8ce95018602041974f8f889211146ce4f8da41643427c5cda50266362a7bfd1ff0a19189622186249eaf0c1435b430381d2036c6d142fb85f6197c1814f498a1210d279ac2b705b93c9e3ef881a9d2b020c15e80c29b97040c86e4c678efa0dc24cec04b0059265e23985e307ad263e06080af045600540364983836603f40944971836a0c9c15e835e92b70c9c401494181ba026a482d1550efd22ee15b83689117222c1c84707867e1c1a445cdeb0b5121762d685d28e0312a426984b6863712a418d445b8b121f7c415431b89a61b6425b87b31051044e07b815a821b044c009810c84f3116c4c187010e5e1f8c18d885d04f226744ad88318aaa134c8cb47019e4e0c6c7a4885c88b73c9c18d885d00f201dc22d8f690f9d116e445845b106201d43808f3523f1222e793831b10ba01e403b84d112b612a40b89169096d0c6e44589830a96319c4cb831b12e21a1413c899d00f201f44ad84ad0ab21b3c45d851322ca2412445c88b063625c413c899d00f201f4299850f0f921ecc2558941131e319c4cb86b312b619dc26985d9075e12d24a0c31b12e214cc03e807904f2267428787cb0f4601dc4a088e38c4e3b0a445c31b12e213443c8c5351d290c6e18d85491ead0c6e03c807700f60cf419b888b11c60b8c18d876d024e1e446e54f79857e1d427b4c72f02e13d5e6339019132d3d5617886690ba933fe34290ee87931aec40043bf877e005c1e44c2d873e0f02493c6b30cee176a408c2e10eba0bb222dc92708b6319c4cb86851e4e1b3c7aa881100f201dc616833d19fd3d564938f2712b612a426a84b704f2267435d8f258f6e206a697c1c10b45116e298845b13061c042a387c9128225c43d983b10f4312ac25d445b8a6201f403b84e5128212341d8845b0f421ecc25e4c6798ce201c7924c679a5e263c6338279133a1aec793879e9ea31ec43f485d10cce12d2761c3b708bd34be69789409c1b0d0c18c4d2f9e4a201c3e38e0d1306)) (q (ReplayFast.packedGroup 6 0x341e682823b1a0d3d8e11e82451ec5387e7d283051ef24acc70f81c125620d54199838c9c3f006c007810f00b2015c4a888af023e387c66282451c594ac695892b90fb61d548fa853b112a40c446a52b18036003c087820500b6015c9588235046e338a95cc53b0b0d4ace182801b001e043c34f8685017602dc054927f06fa0e0c0ee86e9251e15ca442c20704162212958ce7d1cb20904738528f8a921b3a93fc05b00ae395c721823d199149d67468cd1047a39c2916d21323094566266915909693e967d2865723df003c00e921906093e9602d805723de48b4690cfa5047a3482916c05b00ae08dc1218d30a3df016c02b8d81204608d47ee51e3847208d47da51d780ba016c31e85fca36708d46c0518180ba016c8a7c5b30bf544b605d80a9094940c6254870122b2453a7bcc64d22ce1a7c1bd86b49eeb14742214f558d96478a7a6d109002a470a794c33506553c9e2a481929b5f0e541f683d4807300e46d74f21807e46ca789c48707c13c067ba82391ed93bde05f80af03c539162dd85f49c670e7c2214e278a42437270ed19d2385385628481489bf3067c07881249b8301440d3870c9b730eb43414db7854e089a6d9c049078d36be06c806c82eb49d4317411382ea044a616c1cf1179268e7328e6b098638624c6c4e3023e36e479484491e4121b6044886c92ff1a7c359497b86661b3a4bac63d0d461b924a2c68d0d5123b62169181086123a601d91aa91bb0ed446c84b90cce19ac2ea929505dd23663da87b90fda1d747aa48d38cd20bc2467c65d0cbe48b245ec54b0b4922b60d78e94863714ec18d48a9a0620632451c5b5005e3de430e48998b6617623d2c7a50fdd220e2ed85d9009630b243fc5330aa6142a43dc3bb077a00b2436c17322d212ea434c013251d215e3148209059209f2429c34506e1213e022809e908b08948004835a522000235bc7fb22aa0bb2000c0010d6e23a444c886d24fe20d446e88d90a76201c3cf883d8d7646c4476483580021adc47488990166008c8e1813710da47bc058807f18b620f446980891b5e37dc6eb86090c260bdc47288cf1bde12741b4863d0c9d1ade09b87c087971ebc3dd84cc800304dc8f7885310ae316c1e5800110f6220c41a808500fe00840088081021612a408f92451c2a389c939854f0a12166c295887e800304dc62d91ef0002213c04280250022020c017871910b61adc27c8845078a047c1da8f00800304dc62d8001028221a2441c7190d6d21a60108011021644b2000c1371106316c04280830102000438c86b709f20214041802f23de01fc0128011078a21a42a38599129e24d408f88bc90d347bc03f80210022042c434894f126a022408f8d8a90d347bc05980b1010a0204722852b06d2165471948618a8649521e5c85718b6214c1e5813711222184042807f010602044a28089005e228c43489749147264c4a280b3016201fc01280110a8e39141e3836913460edc1a38df890d305046e04865867e1d96351876490af04dc1e58857010a020c017894511220094008802313260f1c10b83b704123f0a42bc86510ae21a419d86bf10f6255495784e90a7601fc04088a3107212ac0e0894f0a92063a451c53b1d1121a6432884f10ae219409b8869016a02c4040894f0ae622a242bc13710ae04dc43286b50d3e253c4aa855312c9219609b88651146153c46188b71159230e04280810a9214aa45ec8bd1b6e11146d948bd8892113478948a3826e214c45188b78d3e1ad2451c13723de02d405980b106d215e445148b38d421ad2451c08301023d348378313023e3bda432c853026e02d405980b1010221a42b988a30d3e0da44568f4d20de0d1c8eb814110c922b6456896b0aaa25ea456c5510ab22632454c1411e99228e09b86b4910702cc01191c290d304dc42bc6b5016a02c404280810cf21a7c2bc852e90a70f2c09b87c1118520e679385888f831ad438cc085010619dc31143cb8d7e0214040886911064ae438c88b7107222cc2a18853115a151c722852b0a5a22a4464854f094e19e433e868f09ae387440a879f0f82436440384cb0daa1aa41e585e30c5a17d445e48538a8622dc35f81410d8e1cbc451808902e1212610682f08e3321a444181372572214c424854305ca1a4435f808500fe020c04086210c4618b433e85ab0a5a1c6431580891b8218dc40a814123ae25ec86c86d69093212495886bf0a821b1c3ae8085010600bc959485390d2220c95c88570a8e14c417286910d7e214c09b808500fe00440418023005e188c2d582170e3202241038dce90a7021404192b110a612ac31185ab0fcd1c6638c87e7095624d242bc13710ae24e4044808500fe00940088083005e25fc1e383b71be14ae662d88b305ca1a4435f84ef257214c42a4893912d612ac0428083005e188c4bf85ab076e19b633692bb8f6e12d295cc33b256f01fc01080110102043c0c852b58a821f0a441c88310d14ace42d820d23e94ac604280830c5200bc42d4883910614ec27386bf21a2201c957879e910715f444152af8c561c62955c62d0dad4aa631a86509c3b1afc406881b21a222da434d1ef1c3a21a271bce491c6e05946cc52a78a8e391270ec2e5004200440418081021e0bbc3a9875f1c3a21ea8f3c0850106479a94ec2ef25371d7440786aca3cf189c0178888a15b) (q (ReplayFast.packedGroup 6 0x44bc96783f31b01328665090a7082242a2650c407081242ea614c3e900ba1b3c6b98c2925aa32bc2038ca0a5ab0fc41fe83fb21654b4e17c8d7e9a23016402b8d111afa33dc2c184c712a135fe2a7805d00b2015c6858d6d1afe33c42608950a59f017402b912f1b094b260978f2ea58f006c007833d02114afe17992bda52a175a931cd73194d40461fd83fd07ee43123ffc28b0ffd3f5e12590cc9d9f208c900417f8036003c0bf81089a7734ec13488769d73017402b8c2b9ae20fb46b34c2980ba015c6178c2b07da30a26b9c01f001e1a1c1e244938e0a124a660cd73089a3302670c53524c507c685e81f093034a6c8c245fd87d2007c00783c08a07017402d901325a64042279cfd9081a3f5a17cc2f9081a103c85d42f9a16a104485b41f180ba015c0f88cd905f23ad426dc40f1d750be60f884db00ae017466c8eb9017602dc75d84111d6e164c02689850c0e17f44c041f187d202ec05481f107ee0ff41fd8ecd1d923b3c2c984a483e3015c67083e903e20134279850319bd07c602b8059198a4af4664813119be164c17c8cdc83df07c40f787e4a57b16542cb92b999be0fcc66e44db8afa136a7d2c3ef1ac53b9e2d985da9db74afc69b44db87d202ec0548edb094a3e9402680571dce136c6be51598f2e1cc276dcfa507d202ec054805d257245642088edb094a42d28acc3e9009a136c8ac52b987f60ff47d283e9009a02ec0548505094a43128f7c75505e517f67c485788bf317f433b85f8a3af0fc483b51818516084a85cc01f001e3d1c1e14fa5a172103c2068fa507d24566026805d0a0642ea7c1c12f1f05431e34586d4a173013485c84db89e2136c4ae50b980ba3e9402b8ee71ad940de1be81e29f4b013402b83f507ee0fcc81b8d849f131a8c8eb4f798686464a78ec8071de71d541764ef1841647d2663ccc9197205946634ee787d23b6e02685029cf701846a64d6f8eae4612689c11f1173089477542f980ba015c67183f519b1013645c82f9025e02dc02680a903c639ea66ac7b10fb6256629d858891730be402d80590036003c0878e2d047a386a17cc05900ae006c00782f9021e331217cc8b9016e013405481e3217213446b7848b00ba016c02b8cd5023e244c47b89511f4a10ac6898d151a0a342c1d78ef10bce0bdc17c89592592342266ac0b7009a02a40f18cd51cf7006c007810f24fd335602692b8917302dc02680a903c635bc66a88b91f4a39ec08f92b89cf7017402c805719f60fd46784cd580ba016420783f7127f3c740978f889173017402b8d1507ea342a417c33725791bb619c82d707210f4602e83d107ee100c75543d180ba015c66c83eb19ad088602c8057219101861fb840320e5013685c8d6f0916017402d805900ae006c007893f08560ebc73d86b1021e018411083d1048a013477943d180b6016470d805b025e49fc1c38e708443016c02b801b001e043c666411986764a3a030d0b9127e017402b8d6f091610ac1d78e7b0d62018408c823b046e006c007810f00ba015c00e822119a23364665837b0bce086466a918105ee22e2111c549224d088600d800f021e016402b8cc48233016402b804d19f5018600d800f021e016411e8e2d009b006c007810f00ba01840268eba80c3016c73e404d8036003c0878057003a01348c0821919c608d4737404d88ce006c007810f00ae0134965811f023a046441788b9044608841e88ce301a201843764e7ba172134435a86890d423bc49638e7b12b2179c8484959917226044ac853b0952047c8ac493fa17235bc4908edb1dce0fdc02b83f507d6359c358801f001e24fc8c083c4927f015c77383f500b60fdc69b92cf091a24fc11283cd11493b9e02e805b00ae01946968d71046e08ec68e91ef1a7d3b6e6b780570d6a3bc496383f707ea3622490c89f00b2015c7bc805b12423bac7798ce9048a090c77491ef1db5248602c8057001e007411289250d424604490821904163b9c11e8ce6a17335bc245805d00b2015c96a90b9085e1acc44f8ef11226047c79650b9a5aa35bc863805d00ae360c1fb90b8a48f0b8492352d789863b6a96acd6f0916017402b842f09e53e867d0823f1fd14b4e02e805b00ae0fcc2068d2ca5a308cc11a8d42a59b4a5417652c9a03e17f27afcee51a4604bc7af50c79de21aca70fceef025e3daa6b7cd6f1de2387c359491d80b6016470d805b00ae04cc66644f3923a25442798912923b137c270891c9de302ec05b92c89adf387c02d92cd19f235bc812823d218d35be02d80591ade3bc470f92cd0e96137c967c8af044a26026b7d2cd1c3e04cc67cc05d00b2015c6c18cf9098635ba689c0b70152015c0e581e31a254b3670f92cd00b2016c02b90251a6a04cc77852cd8d661a84965c959044a2292964c69f0af143266698e49025e388285fc2270e26049285ec01b001e043a7bec12f1ef940ae05b80a903c60cec0ee4e1f9c3e02dc05d85790036003c087805720563382818c53b206140ae73d801b001e043c11e8ece9cf7016c00d800f021e39ea80ad0bd205240542f1902aa17b432485e85e5217d43262f385ed21914b1e02e9080a58b0d143fc92c386de4b063c1882ca57f08cc6a352bd8a92054c0c652b9915e4ace0e5889aa5631d541774fa592a2072c47b4f79823e244a68cc23b1a31387e45b84d11c3d) (ReplayFast.packedGroup 6 0x3c729b8d1690e014dbe8f786aca6db071c4e6536b89ea13dc5d15369817e0d9a9b3c55517bd465e3ed91968ddf1a2c377536586724062494c17f125123be0bf88ee9ec71a3c7b15363836a0d929b0c029002e043a9afc2e105e14d762698bf0a6b70c3463a53598cd60bb29abc697068a1b5a9aac0e9031d4d4e3e6882b0da94d468b98f6ea1f31afc87c534f868648048af8f6ea2cb45942ab534d8f6e1fba9a5c6a30bfd4d261d69347873e17629a2c20303ea176a8f0c2e123c24a229a1d1750dad4d061d785d8a67f139c3e1533d8d5a4cee40393398eaa1ec493253378cd612da99ad213096d4cce10283af0bb94cc678e86aea65f1d5c94452ff8d764bfa996c8070d5d4cae2d99324a65307240b953279e4a12ea992c6a10be94c8e8aa82f2a6431d4c17651efa3de201a3fbc4ab10fd0be617c87f6a63b12ac98e8556a63f4bd425d531da2c612d298dc5531d9d4c660e49289120a0dd2945c60f25154c5e00b8218a62b19bc36753138906194a781c4a91e054c4616a829aa61f02f40f1530d943245cc8fa482390461ab2985c34316654c261da91409e071a3c78153078f721d74944519185c2464486853058356030a981c7fb2603455494452ff8f3e201c90052fd900e1aa297dce971c92160c74d52f982fe210297bc4bd25eb484c17952f389ca134c59f52f18d3e1ba2977c4e509ce134c5ca41e18356078296ad2230dad499678b84b6a48b1aec34587c2a417482c3574f6389ba1f0a436c54310d93c0607080709c973d8c7804de99bd2392a422c60910890a3e0d3828e811f11cc04744cf8d1e133a7a6c2b51e990a461fe829099434b546504e158a6a49920d1c1a31c29415e23990568ab703342ad503f856e40fa410c4a92489143e299850e849b0aa4126481f81aa208240cc46d103d0aae155881887b701541ed41fd83fa08b27d2c4651f493e0e0db8f82998706dc66152ed868a1fe280fc1bd203d1c0629d8700a0bb037c82e50c181b6430289bc333226d389e0db8e26a3cf18ac8f3483d8d7e20f2975c5330a7a24ca974c5290d020cba973d15705dd4b9635d86bd12f14b8e33d8328a5c3083413d52df83ae22f296ec1f323854b6e30282090c52217296cc2b5045d4b4e013801304314b3e0f9822c8b1707042c552b9870e3c42931c0df013936de0f68db6899f135c25484cea25f1a643478695183d404607580e70b4d0be617c912e8fef0be46c087f71b090be680882f8a32b0edc5eb4e27820a389a8a4c0d9229144b60fa8216a17314e48ca4fa5872e111421a4fa186d20d9c199832e9f0b041429290dc87a33e8411c83d0806f00dc20085cd07713e0e24085230aed3c56103820b134d3c4607381db03c60b7475cc54b21dd3ac612e82929d570ad41154daf9d06334c93b8e5e8df70ffc22880cd08ce13646d7878f0f5613a4247411d872a119c228803500621bec37f811d0f1e0f52743c071235602bc6bfc017224135ce31385d09a8f139c26b89508fcf0b843f34d3b8a6a12ac25a4cf18daa436c35641958b260652140c28105b9330e291815c8b3316643674caf842617720f8c63306f607c24abc599207921de6b98403081242da3ffc0a9001e026a2fec54b0d9d0f4611a8fb883e31b441b3417f87d202ec054817f094a17f4657805d00ae0f440f88d5e87a30a446b383eb1b0107c66b584011ae105fe657805d00ae05fc85e8cd882ff05fc2fe8caf03e2006c00785990a96042c1e8429187ea3e920f8c5fd195e1ffc0f882910d9d0f4602b83d119b91ffe02b801b001e043c611429180b2015c3ff829119f51ffe02b83ef217a335a148c4c70172015c00e88770522338c6618e870ffe4b1c19b8d4704c634ea148c00f003a0a441094877898e015c6718d270bbe4b1c43b820d12ad32be6788409195e35fa743c01b001e04226bfc05d217a3aea678ccaf0bfa01746788d73a14a103c8544cf187d244b402e85fd195e05fc02c8f110b3e3e0a657c3fd07ee0fc42fe817f07d202ec054805921623c54252859f025e3e1226dceb509b633622bfc33702b9140e3ae82f289e7334c74983f71d2d05fe0bf83e9003e006c00784f30a960f042bf81110a0530a634786ac8aff006c007811100ba015c2bf8cd9080e3aaa2bfc3fb07da335a279cd7309e5140e02e805719be3adc1f88eb089e705fc0f8805d0a0613cc2bf8caf25a515fe05b80a903020772279c01b001e152c085417f83e205fc2798caf00ba015c2a780591ad635b4678857f098216844a844f3a022017417c417f80b230a427983fd07f63cbc1f481f1185235cc27983f107fa0fec931854f1d9a05fc87e812f1f3113ce614805d00b613cc8098411202d13ce0f884f3185235cc2a783e900ba35fc743818502fe42e26bfc239185330a46b9c3e9225930a602b8c2900b634cc2798d4304763612614c1f10a9e30a40bf83e92172017402b8eb91a230fe42028d5e82ff05fc2d14c2980ba015c68844f380ba015c2798c291a23336466f8d0f87f2338a614c4f318520ff41fd8ecc9853017475b84111d75140e02e850318523adc2068eb498530fec1fb8ec68a07017402b92b919b113ce0f8854f00ae00746148d730b421ffc0bf84f31afe344425f83f312a2160468744f3a0220174281823509e535ce2a783e9017602a40bf85a3094932be02e80572022))))) (q (q (q (ReplayFast.packedGroup 6 0x539627684d91729538e26c8b5ea8f312ac29a9478a6f710bc9bd9108a1cf083487354e182a614b2a6fc69317e9537605680ab06cd536e1068a7c839f16842d48569039d536624d84a31f21535e24e842ea9ab14d42a08ab8a9a7153c45e54d1856e0d9aa67c755277153361a2836ea97b0edca5e54cb860a1ad2a22c011021e5112a64c4f923f151e6a3c8814a98f1a5476086d48e9f1d3c13e54c58d424ef23dfc4ad0f7d3dfe34a8559095a3dfc36a54c3904e1b5aa60c5350a822f1aa5fc33706ba052c19554bd876a2e22a5bc3b7296d52ee1ad86430dcd52e62b486eaa96f0ed45c054b58a963a0437252cda59a174a8fbc535095615642864ec1a3ee1332286c807100a1f1c86c8ec10a19208e34588228ddf1b6437788288e8313743a054b38db22fc2a58c541179909de1638276a95f1d1c3be50eb8a76154c87591ff0ff14fee2a993fb0f5d52b62a08bcaa65b139c29d865f0f3e4fac2e6932ca957083432f54a98c7a25d43288deb0c9d529e4039442a94b092c13b47bf8d3a1efaa51d21309751efe08f87be8fa70edc3e947bf8f7e14323e9c3b517051ef617787bd09991c2e38587d30abd528618288b6a93f08349fb445b88b645da3f9c65d0fe5527627493378ff645c43d99336a93714ec9da5499a5da525e8ba935e8fe30834a18827a8e9f1d3c3f85495a2c63852a49c0e1032552468bf948f920a0bbaa46c7550e2d1efe3df84cca91712042b954898c06217204bc18d012e063aa43c2c31c395216170921ea90717640258212879712a41e5548189da13645c750db8d5a436c36b47418d1e1d02a3fc0bf09490406080812aa8fb1a8c373547b8efa489a2c3c7db104e161aa3cc7c50a1920e60e58838a8ef13f48835475a2f634ea2c3c6950aaa161aa39c54f067e4bc20c8c0450321487e90f8e14a8e321ec2ec546f809646968d283c0a8db02bc2bc546b8f3e209c36a546987624502a33c6410932193aa32c4ef2679518e2a786e8a8c3072c1ba545f896a1e8c3da545d8a9e50f2a2dc4eb07621bd469d5145a28a1ab2a2cc01500560f0232fce070eba197c17650eb895643aaa2bc2e10d220bf2a29c2c906dd0066040801928954f36a238328a5df4bbc9e69452a8ab15548185453974e13545f554518d16500aa27c48109064f0aa26c4810af1512e195832d0106511aa24c08101060cb2a23c2e705d200b2a22c08100fe0642a21c6ad28831a443478a9aa70f4e1ca1e543f86aa0e2a703c80f1c0d197e332865f0f8550f61aa86e8a8770cdc7a3543983a60e32961d2c30dad50de10382eca86b17ec2fb8487224150ce10291d8a8634c8c3a4542f840e4d7a9f5c6bd27d550b63cf877d06e9506ea0d817299ab134c66a542b867e43c2a14c5b30bb9509e0e388388f7b1d543de47bf8f7e1f22a12c6590cca4a72873d2011de7439c40386691de54b3632f92cca847189c40d5421901e4342a0fc1c702d9507610582f2a8371ca439791550d8e19941775419a52a2172a08c6292821505e256850aa6cf154c9b354158a7a14cc5e25413868a1b623b9c1c50ee550461068810a81f0374329540d8ab2154c5f5540ba8162ffc29c8a08a81714cc29f8a00a813019409e54079ff608e46a8487f8cd621faa02c68b0d1e2f92a01c68d0d1e2fdaa00c40b080a0fe485253ff8cfe0ca2973c2e125ce05c29fec7430bf14fee86c87f8a7f3304429e8bd4a32707244294ec1a32604fc76053f7a2aa4d7a379c6f30d554fd61a29246a63b0b2492352bb8a6a4c723f7d2bb0fdd4fce25584a917c54c761db931ca7e314d42a08bc4a2df1f543c945ffa38617fa2c3c6d522de161a867c75d219d4fbe3f0877ea7db14d42a08bc8a7d712ac87253e9876e3d429f3c55917cd4f9629a85410a762f0a9f1ca29023e299a9f0c4e715b54eb62a193aca7bf19bc33885f4a7bb05741b3832c9e9b038c7a653dba43e12f29ecc5550da94f5e2a08800a527055c1ae92930a5147c610685ad0d1a47c29eac2e10d361f929e9c33f23114f4694a82f2a45f48bc32b53cfa60e1c0299ac4a9266a4a229e6c4d709d62e3a9e5c33720314f261068f1d9e3a43429e3c6bb0d8d4f1690f9254a7871a7c37247a588be1e942ea53c1841a287a9dfc69f277b13e435953858d1a4e129ddc48b0c5a194a9dcc20d26bd4ede25484b69b730eac6dc53b58a061b1a9d9c2051dcd4ec61999018a75f135c2738be6a75b4e8460853ab841a0bca1d6c02b002e0eb29d4c08908bd4e9e24e864ea74b0cdc0a985290ce61b3a9d1c08904f5204640886c6995f19cc29443ad875a0e7c65753a189ce4cf24f2c5410a76150c4f24f3785c23cda9cfc62d273b0b1c328539b8fde1fc43ae87b727274e4c1785399858e0a4a99ec8cf26794e5e1498297272b010c8df80df0cad4cbe2698bbe8ee70d1499743738e5e1e0c0e4833522560ca409f833f0ee60dcc04382c7052d4e4e33584baa2df18b48b753918f6e12f29c7c33f0dd54e36467936ea62711dc989538b896205642945389841621729c3c67b226d4e1630086aaa7071d6c3ae87b70d8e198c25d4f179e2e12ea66ac55519aa1c02792cf2509794d769ae8c0ea7030edc89f537f876e189c872537d86461a0a9bdc427007e10ba971d2e30dd14de625584a917bd4dde26b89f0a6eb1a2c3498c18a6e7447c2e94f1d85c2) (ReplayFast.packedGroup 6 0x22fc4ae89852b6b016400d800f021e13fc08f8e28a337209c3d89254844322bc05b80a90036003c026869f23361ac44bb810f044240ae81581dd2a33152480c4977915e25dc2aa85531295466e34f88c50d42016c00d800f23364b2c08784e91cf1466e02d80590aaa56d4a8c919b133556d602e805b0aaa131c260899b044a404aad9c99f0aaa2572462c8a50aaa2312ad8d11f1ae556be2a184bcab5b1afc17187e492a3386c02c80572b5a38b2457c951115e047c02d805900ae006c007810f1c5a386cad6c23d198956ae172834105f956a631b95a785ae1942ad2c8072b471ec489f4d1f866a347aa80c5b300ba016ca8055a19aea09749ff49859a8e134c4c2559f837a407c4bd8368ab3b17cca8f509d8a664272a70c54929c13ac619a8eb0a8071524a01411d80a20472128c19b04a10b3e16a82cf0185566e29b87faaaff151cabf5599a45a4952acbc049227a042aacac69f0dca0b149785593a27a541aac8c0712a69192e351864b0dcd563e2519580ab1b52a43b254698a8251a28c6c68f2319562e07491ecab1342e48ab91849c7b0764ac041d583aa1aaa320c6411c79561e32080c28c87190c37555858ad23d6aac1c2b9203956061ac8357018555fe2b285a4a87f0ccca1f548fa91e5482abec5530ff14c460499310aa5732846b2952b1b0955d61a0836eaa7319e433d810680330cdc05880b306ce0062a96c5350a822d329f5c53527d544be345912eaa2717c4341550f8676075c0d454fd837a0d92a7cc53b0a822e0a987c53d1ec516e62dc820f0bb50a36ab0833d0d0e0a34367443d815a4c3a146d52d2ac20a34abe85490a9653f42da94f92a7255d4a89843d1f7600a4a878652a9fb177c89e950729fa38ccaba54fd817e3bdca7e557d84465582abdc1af031155e67f982351a9155de016814f289554e62a494f92aea3eeca9c5575aa263bea9a1c343268647d2ab9c63b0c3d34be2a78d2f06e155c626b84eb167d40ce7e48df704da40caaa0d541287555be1719562aadb0cdc2fe51bb840e46eaab5c26706dd55a635f903aaacf18d430f5565840a47d2a9dc24b1edd52c60408083065d40be29d94b090e701944394fb38a7615045e74ded810a54ea6f1c1bd065537566ea902f1bda09b47de4dd59baa099c1388de29bab37541348fb2aac70d0c18b55618b6a220ca8e555f807a46aaaaec0a701660b72a01c1512805556e2bc852aaa8f0304aa3555985660ae430f55578b6a3b9c31a95559f76187aaa9c2b304c551be44c946f1dcd554601f91aaa8ff02aca3f551d8b6a5472aa7d0411bde09c47e0551d8bb654f4a8e554d817a46e2aa5cdb52a6754ccaa4d2330b6a54f2aa3c0af05b954b6343833b0bfa54b22adc0350ab554b619d86872a5a1b3aaa1d5471b69520e33f81f7290554b6aa181d32a5a5502aa3c5b511063e02aa2c1b521b90f9e01383e6aa8754bcaa0c5b50a9236d4a99953fa46654f602585d8aa770e7c0165539a626110aa9bc4e709d62c12a9ace5519be04bc71455338b6a187c3118639075a110aa98c2d7053554be18486ecaa5b0b5c7f7516b85c645aaa94c33b1e8d537e1d58442a59316d4a7c47578eae0bb20bdc17b0d9d44be89794de8b6f0b04115428d851a16dca948043042616e42ec4f999f324b246c2552186860dc28ddd1bb28a53e062da8efb0c4607d4a904f0d9ab63e040978f0c851b1a1c19e85fd012616dc14685deaa570fbc6b655298b6e177aa93c14d0a5146ee8dd877caa4b18d477d428d851a3fba8ccc68b23323432a91c3431509545e315827ca3c7081c9864d3d9a7a346c8f18f9c9283081c8fa45b7808a16dc4a085b72a2e195aa90c6230c76098aa8ec5b50c4648cc2ed5517808a44e269ed5171a7953e6a7c861e894b11ec25245b78b6e0a34049833d0d0e17f47f7d51d0cad35166a28fef048a34d26a2c23b047a3512a8fc2c304555476252847d0ca1436e34590da99e31a2c67852238cba12d22dbc0450b6d0c661a1917724460c62a8bc23f046634aa2dbc5db0b6e0f02a89c63529f2096c12b82230b6a544c2ec85db1f76545c32b951b883e2626182910692ef26244bb855112c154662698960aa2f545ca8c85d8a9c713bca71551984560c34a8c92b4aa2f08ac2ec95172a33468c32b5517861a54566aa904704724002a89c687067a17f431c94f9044616d46da8fbb050e176432b913d2a1f129405580e921ba424c0c4550daa1a543a96ac34325aa0c62a88c343068a2a22a87cbb509ca305aa86c4eb09ce2ea2a85c343062934f67f391e31a7954261759118aa0f012408755058ec620a2a81c54b203103e607c80fb0d05540635085faa56b4ad47f3823d1a7953fe2a08d76a9fb43740c45351a3ea0d0c9a854fb85c60b8454654f9867a16d43438623090617641cf928f0885525ea4b9356a9ef08948a15175a2ea1b52a7ac2e309ce4cc2a79c225182553c6049818ea80712c429453478d564804a0152e98682491a95ac23b048a34aa875c4d72569088e19e85b504ba187c11190eb02a61524974901f065943ae2da825d0c3e188c241934708850d4e1a290ea84471a1c111825d0b6a188c30f8483010a110c00f825d067a53b41a8832d029618ec061435186a20d4aa77c54b224d53b619e809305aa0a5aa75cbe509c22e82a74c4ed09b22e5aa73c485085d)) (q (ReplayFast.packedGroup 6 0x3916351863d1c8958ae307820b23de4802b14c02b00520baa141c33505060adc19781b50185589e36295838c1e560ab12c5b5005209741748d75005e44ac24181590885588e0418085005d588612e83351d620a64b0fc0dd237d212e1a1884b2a415876162861eac3703849415619890e3dc2b0bc6271de5585634890e926bd584e105820714e54a1e9438218abf318a4afc478b83ae168a39bc7370ba11e1e3c58786ac23104c65655738ce255cab07c69103a907ae01f81eaac1b3fc4327560b8942195ab04c5bb0c3d581e1059236ac0b18dcafbc64f2bee19429c3d26f25b219420d5c1b103564e1ab01c5bb0c8a187a9ccc341219a0dbc1259398ac03024c14d55ff8a8645c2afec3410d7e43c2afdc355071157e61068ef29ea33d4497e425984b244aa8cfc015233d560e1058ef29fe31224ac14fbf868e1a44304916b222248027d5c4890902094a6f1c1b71bc53b6e35186450bed349e7d58edb1a4d3eae7d58239046a3efa7d5cfab047e3fc29e6c02b0046007400a83372799439e345862921cd57de9e18deb22cd431e2a990c6a28f1a3c2a891469d8312a434a86d90aaa134c76055f58a8e152c0ae55f38d9a0a5aaf8c34705ca0c52661c25d065a0ca433f81031986188aab3c5bb2acd44e60209138abdf18d412955ed8d961b240c655eba0ce179c7f955e9889a09a41de504788f20f923b3d0cd06821d9a7dacfb51f92411c11990009f6b3ed412082371fcd3ed67da823b1f391fce2a990d90f8a1fcc36a55e7ab021ba2af2c3b31ae5578e9608852abc3150c3cf4e3b9c76367aaefce311b25395600b806c9c7f369471f81651ca938ee72781651c7538c671881651c853bf610582071449350e6a18135025e3bf26a1cd4319d52616aef81351309350e0988d42abbf348c0988ce6abbb16d4aac92709d930cec0c742018402098a75dcec907ee3aeaaedc4811c6557661cc8509087533160988cc4abaf141c0ae55d58402200a1bcc3790d9d574e2da95bb8c9a187a716c12f1c590f7e20983deab6f29340448b8aab6b06ec09655b380f601e46df5509805600a4a8441a181ca0682a37c03d0bb20862503c33d2a05273e50381cb139d07ee0fd82bb2385518e96e803d015a4422a2ec22f017a04b29dec03b021d4c4e23f83a525594b361218ccca2df45bc31752b38a8e1594294526f858608ba779cef30cb64b32779cef30d55295e2a1933c94570b0c83443bd94562964304860f0c26295c52a8a3f0b66226477383bd246649ba898c465092128ae5278a1d2262294c9598a5b0d3e532c672903128ba28aa959d13128aa294a898d2b309f24ef44bf913114b54ace51f860b0c22295ca378a54a2631a7425486770d42295c302822514aa17642ed83af040a0b8417887530eb61d7c3db914305fa12ec51b83470a6244c480c46ef89ba1bba937d56714ad1fae3f59176a49b120422147d18abe051438e87d0a2b72cac1a38adaa11b16ec2fb5037a62618e430e502b8882149a7cbc5390f3d3d9e19c924c9e5b012c6f64f0789ae56946864ed997162a9ca4c8b3c9d9746741164e2ba55a00ac1164d7b81ca015c0de926e9a8f03842d44cf988da0e641ea420384c6080c30e40fd81fa330a4aec1a71af522962da861e912b18dc328484bab7e1df22f5c6370c3d08862f588af112a08844ae84f5217a13fc74c45eb8612088644a85eb044222bc026854f0dd242f445b8cf924fe153c37481cb038e23dc4258377114a5214a8c894a930b04bc77248958bd626144bf889499f302dc0549036912b22bc44a84df2b69261644a85eb09fe047c110804d0a9e1ba419f88af0d3a0b8417f89850ec125de9098700917f0cfca314895912a153c02688af2b7622fa44ac5eb044222bc4bb943d19ca22524bbc8af256625da672c53b2b3125de4bb80a9016e078c02e801b001e3394263810f1c9d33964bb80a9016e078c67c805900ae339411e8ed899f3017402d80591da6131c7b34c43821e54d24bbc5eb044222bc05b80a900b2137c4bb908d19f23cb40978f9703c60df43744977809a13fa46ac5bb1ae917ae46a85eb0d4e13fa2f5d0bd0bd6257411086b50bd625740268977016e02a4182902b115e49fc0e3884b13371524462c33b203117ae85e8221115e017402d8059118a1a74170811f1a8e01342aa84a90e02310c7128e1b0f5e1f942d585eb0bf6266a6a3c8c5023e02ec05b8579115e0164ad983091e0d231645f88af118a01324cfc69522b61b624b0c13f062d235685e80bb016e15e4457805d00b225844cf8e2b12c2351c68688070f621a2c45790bd017602dc2bc80a900b2015c76589770a7654d40ee8981096e058c25388d49a8f351c715c961217a02ec05b8579044238ac359895c9c5722bc02e8059133f155471549618442258445784df0d6656dc4cf55d18d020caa846c05d00b23c1c84684c32101573e96095208dc319ec33c81531d660cdc37055cd915e2424026869f121a155447b55cb86820c5a46ac84b1d662352ae4c67b0cf214a4366832aab8f054cae2c33706553df67838f7d1aa5570e219861cab8305fc48955bf8ed20c5a110c8af044213d434486ad100e1ec438088a505c256fa18bc2e3062d56fe27a929cab7b189c7b155bb89ba56deadb8c28ab73189c97f55b7900e26163d88700899712a426542218442) (q (ReplayFast.packedGroup 6 0x2ad441089e2898b1a1443986cf0a62195c917864f0c6a0a44359822f0d1219ec0a3808b0c7218b4163854f009a407c28b85472a0615ec0db8de30f3e13145d98ab5161a278c5d0834102823cf47a9479f96922cfc57789c9168205047bf45178d0a21cc36782910d661a2433b867b028e193c31c862d0cae0b1c2a7804d222e15e428a8de30c461e7c7dd8db50a2d21ce470864f0c7248bc32b82910d661c6480e91070d1219dc33d8679028e18b4163854f009a1a1436683810b52567c88b8579036e14b430c888306621e7c28bc5170efa209c36a8ab5169255d4586479f8d761afc58645178f6253e43cf8517098a2ebc1e28b8a898b1b5426288731059145e9798516898b2a149628aee8523051c32786350c5a153c2688291205a21dc35d82490daa209c4728b91126a131249cc62716fd24d62a08b7e91cb153c36a88270f6212a4a63811f24aa15045534877a05a193c31a804d17662e5c5d784a90416181417987590eb61fb43db885d0d8a12da3cfcb83078a2e8a39cc627147d145e59f8b3d27022d0a262cb7f078b189c3cf42918c9e0f141d781470c6a18b42a784fd0a2e134402682910989132619d810c898b2e845d98b97095634ec34c87af0f76133408f8ab48523134412486d5104e1ec469d8b8d095212e2124c6930d2e2ac20a3c6570522248432786350116051c0268935037a1ce412483fd07ea356432b922f10ee0a444728d310bce0bdc56584c9098a0ebc268862d0a9e2bac36a88270f6212e249ad22f0c9e18e414883c511c2030c02689348e731ce432786350116051c49c83fd07ea33d249cc7390c9e18d40458147127e0fdc67d47398c9e0a441e28639245e238402681bb126a030a124c8e10c9e195c31a808b028e0a441e2893f07ee09246ae893d0195092632786350116051c49f83f70522195c917824905ee239469b42498cae193c31a808b028e238431c922f05220f1480e893f07ee34540cc80d51866119c16388e51a6e092468081b70e6624e40248ce284930ab402a8079103a1c241e684c50992477c11381e903de1ce4124493f91c2193c31c922f0cae0a441e2901d1b023e5449f9113037604bc795493f8cae0a4449ec2d9127924d694285170af10a4632786350116051c4988291126a42c41f88d80926b0fdc1f58d6690ef0be4071806d007e21dc1fc83ef07ea42ba43bc87721620fb4862487787d60fcc8594147828e238432786390cae24c46b88877078a24d4399893d9272012c6da83be92730efc8d28db4878b00440129623078924d60a389311ae206ec0d8893e92631e6c32b41478cae1e6c0a3492181c601ca480c40121691e6e0718070828f23843278639245e195c000901d009a1a1417c89011ad6342c2008d5f028e1e6c2b8857b1a9a40f4aa68a07021a33623cdc4fd0a2f193c31c865711c2159c39985172a3a0efa28bc61502cb220c1df41478b1a241c6b484650ae2141c2a48517077e33f46da802f032e012c9088fbb078232f4187839302ca10ec3cd8146920323843278639245e195c000901d009a1a1443b840f1f0e2404367858d124215dc0dd812f1e3124862a4913d077e36d4025810b1d69241e28a95da920321dc1df8db50096516432b91811b69239684f8db5233e08aa470c17f1241232626c9534809b25fc8d886372c0a4f0c327854f0b260132446c4130bb121ce3c1922490b71a3c875483d8112506a3e0c4a909ae12da1e1d0d122be4332000c001078601fc04096390312492a1e1d4650f81000605880a70786078caf483c310b6000441e8873127214cc49a48738a6e14f44b5485b8162029c1e181e32522232241ec0b1014e0f0c0f1929100460044109885b107a1f0443982070c1e40ec4704873907a3b9c439488985c6487a439c7c10c12081c81d88e490b71f04307860911123b9c44643c3800207043e080b1014e020cb1183c303b6216c16391cb01da23244398337107a24c448086012ace241a498c375285a1dfc404893090e70f0c05880a703b6152c95b40ed80fe020c076485bac461f0489186130f82183c49143c390b6004401081d70212588c9489123002200941e180a700da008c10d8083199e21cc103963504d2396a42dc0110042075c08492912c461f0403f83870c1e216c49e888901123662498c9490a6e435c4984949a1ae253a464d2af23ce0ef2461c627264d000605880a71186076c94888c30162029c0ed8081010a07742a3852d0d0252c400048c38f82230c2a794450b2e165495388c91d4625224b2d5e325d925262778cf0919302c40108129010a01fc4648949131a2592a22c5490162008405381e306765112b1cc0210022043aaadc0b501620214040955a84db08f41228e7084d309b41348e5ca9630ccca58548f8cf619fc2fa4f4f86720ccc0004f3d9e9e179c79e4cd785c6523a3e0c7c119ad497692e8e2e8b33166432b47c18f820c1441a95e9816202cc04180812c5a0d547d0867f2c653e6e11e824504863e6a66dc1c92859335e041962313261814ab38998999f021403f8083199e336c6688cb92bd2335ab1bc0b3016200041af563580fe020c6ca8d9104ce365a68cc5790a8e14b268bcd191a2d58ce04280830c45474602a80cd23a158c63c783d6ac5f20d4b16c0830102499a950c08301024a82933c33306590f6e1ed92670345) (ReplayFast.packedGroup 6 0xe5c68b50fb833a43ea939c1a9018632e40739272a7470d9c36886329bf30abc26385ed1bf14e066cf93810bc636a29c0cd9f072a119c1f4881f87ae1e3c3d5881e9ebb36746cf839508ce015404283e901a23c6c24093811b563d746c793a300ae038c0d4925924be0adc6c98d951b3617b40cd963105514e8e245842a9ebb122c78d915f01ce10a42ca8f5d03c54e06240848b1e360ae40d4842aa6b703442458da11ab21194247508d890e3c6c15c908d03514c2e16280571e36038c1bd908d2b0e0d9a8f6c2b923d94bce0728070a56b3c6c14e82a50352365a93dc6f11b6d49863cd8d96a42f485c65c40d181a203549305217847a36a26bcc3eb1af1471e1f484231b52471c6ce4f1ba42e364c93d8cb91b523c6c6d49217255f08ec6c9527b9b52485c11e8d92a4eb18646d05273825e363a067c0d3019e49866c7915f1971492e24e85a6a42f02ac05e91c3002a07cc8848cb91b22090c6d451e7893249628d2d1091971461e2f98cd8a30312046d3517581ce3dc221bc465072e10da8afd07d1b5249ec6c882411e9a365a898c2c32c3142fe20d8e5521ed41f66c98da9011e3c6e78d8d96857717840048da30576365415a8d97058636ac028829d20fa1f5431980c1017a1b443698da70af2165c2c981759b1e04c46d240098576365403d82b51b2e0b0c6d58051053a035c2358174800b069402882f700061c248e491df0012089a001c003000a42fa88cc29d056a0adc6c98d9b03da0bdc6fcc2270e2637e2889c12f197144061bd901ea1f711a488050eb826a369268cc1bd0dc6186468c857aa1af03940718656a11b00046d441a980ae038c06140fd81fa148c0d4833702c10aa603d82a90e11265e233846508d211ac6cf8da11b4e36ac04293131fe2265c6cb505d85420a9c6cb92611b2940ee23e86e30b2615e24ced11913393ede1f58d9d007e0fa48d54fad8bce36a27cecd911f3709046cb4f9581c6365c1208da89f0f4484057806c9af711c46bd8da69eff06bc7884f5d870e36627a9cda10c32365279ec0d709293cae1fb83f307d632e46d281e51b3935ee23684671b42368c0428d7a932f17cc3c9cd93011f08ec6d44007854a035c233805507ea091411d82411972364c6c8927b235e363c6cd819b0f26265c003870f0ef2023a3c9c2a50f261f540474f1f9b523c6e11b92771b213c6678f83169db3514c48294369d7b3af46b283f7215d3af61f583f11af93ad6314862714b52cb62748b2c9d5f139c5b54ea3a6162dd2728cae716ee0d0459a4e4d9c9a2a841a38af89c9b0d141a18a8e9c9743445734af7953e0d1c57b4e17826604d470b4935866a24d271dc5492a4d35a67c78eae9ab3356475e844d1b45356622884451b4134066808fad05463eba680c29f05523eda65ec6350c9d2c8e65e82d716464ef467d4b239a020b5c5914d3788ce16141f984949a53005c1f04d019a021a1416b830d04863262693c4451a0e345e3d48797086d343e02583c69a1701240884d07888a44c2680ccbd05ae1a149ad909319f533f63a1861c997b1a1416b830d197931b60978c6c997b32f434392d318ea009c16891c3046a31f267dc685061a312a65ec01305b20b5c65e4cf58d0e1a1426984d70416303a66cc4872559333e26b8b90997b44245914c33a42e12425b0c3bf19592c8e342830d184d299e3cd8c30931b1a844b5c6352119252649f8fc9200208d46aa493f927e08f411b8d1a927f3e741218d2a927b4b640fd9566926b44ac0da83288523167482f4281a56a54520a3c04d0d0a051c14090fb052123867258d071a2921cea4182148f3f1c643a8cf5d047a340a38cc243046e341236ac343068a2a3228bc5772ab6030a140c14705021acc0268593052109b693a826d19c608e473e426d84da08ec66642899a4e1b547cd8d168503051c23d88e1009a19ec33b86a10e320a44262808b0946165c2c98631037606f40db85670502188c19895db088600a400b905d021e062403685171c7638fc03694e90f3e32846874281828e01341488593220e19dc26284a305120e041404517926a54d2144c1470cee1314026829105121a84118871911c218c40db81bd0376164c2cb84a30116194430c88730312145c1028db50ea2564449ac4d909da275a3a8ce3f1c7638e41df92732bbe04c426182f71ca2363c726844d156d145e38c814711c201341488677098a18c40db88730b2e0a240c486510c5a092c2c9856703761a8404586890d9a153c34288e50ea20a144bd851691cb39ac72081311c310a2682e8289002a098c19b926291930d14a91487796462b3c1a08b6090e7051c02682910b26441c26483048dab349c1208243046e34a228bc5171db20bcc3ac8753024e436436a89e3149a56dc43b45178a2e0bcc3ac8753024e1eec8ba8ad910e62baa28bc2f30eb21d4c09390d90f761b544648517079a21cca758f1a8a2f285453f851717b121ce43988c9978227e428b8a6690ef18ac13d4873895a13848c345178c564e8a262d5590c761942148c47b28fe15e20a3c8e10c9e18e4917865705221acc38c901d0cf6441c0a3854f009a21cc262915105ae0dec16d81bb036e378c0388877222e5464086809d0a2e1e7c4ed84e92a6921dea81810d013a145c3cf88c913ad1e7e71f8e390f3e0d1c26c8aa88f3f13645804517972e)))) (q (q (ReplayFast.packedGroup 6 0x365c0048d9f032a36ac2f681a3053a362c0d384c7014603bc1478003239107c60478d970012367c0ca8dab0bda068c2a78f1b1b320dec1b393c30615068e0048d9f053a362c07782b3056e36546cd82f70e2625720cac08f1b2e0a746c581a70012367c26381431b1a028c0778f1b057243ac0a491c9032a0bdc6c78d9b06fe039c1af814f03b506560478d97057243ac14e8d8b034e00246cf84c7014603bc8e4812f1b320bdc65c930b1b3505d66d291c72355052603d807d1ea5050e0a181951b560a746c5801b00423c6c15c90eb24e606546d5829d1b16067c03c80091b3e014405184630906122423e870f1b42369c6d187950291050e0ca8dab053a362c0cf80790012367c02880a31b2e033c126870f0f2a050c241848908fa36846d38da302930e64263872307a9050e6cb80cf053a362c0cf80a300f20144126870f0fae05d46c981431b320bdc6cd8149032a36ac09f80290026006c0108f1b0556369c0d181f10012367c14e8d8b098e067c01486d10ac2141c28484431b41068e0048d9f053a362c78d813f032a36ac6cb8149028605d46c982f71b3636641558da7098e033c0cf80a300f20144126870f0fae48c438e80ef03461b442b0850924e9068e78d83690c320c3c0d142ab8042006c01480130dc6407c1b48377288e10e4197424d853a362c0ba8d9302860bdc6cd8d97029206546d5813f0012367c01480130036008478d847108da369c6d086e30c3207c61b494471f41050e6cb81490012367c14e8d8b0036008478d81431b36093423184671af607c4061424d9b2e050c6cd80cf032a36ac14e8d8b033e01e40048d9f014603bc78d91c9098e130c6d38da52076195a0a1c149019e06546d581751b260a746c5819f00f200246cf80510146006c0108f1b049a48c4386881d02861e5c3bb84c7098636546d38da52836030c30c8da1073210ec28392850ae61b442ca834d06da363a126c0091b3e0a746c5801b00423c6c20c41f186063e3a0a4c0cf032a36ac0ba8d93053a362c0cf80091b3e03bc78d80c1058a0afc6cd8d9505ee0c4c1268143029211c42838da70c9215ea0cac1751b26106c0f880c10012367c0ba8d930bda0a746c5819f01de3c6c15982b71b2a366c0f6911906260bdc6fc84c305560f3c6d38da50e62034438e8da3032a05220f8c0091b3e05d46c985ed053a362c077801b00423c6c0f880c501a2033c14780c31b46365c17b847b08ee366c6cc8da71b420dec90d83da83e305d46c981f10837023c6cb41f1853a362c0ba8d93079e366417b8d9b0012367c239819f014601e4028870d0faa17b478d81f0879f00246cf8473053a362c0cf80a300f2014438787950e1a1bc40ba8d930bda089c047800b03d2365c1eb8d9107d2019439e8cb8851f00246cf829d1b1603bc00d80211e36031406880c31b4611ec23b8da7051e36820bac17504a3009c11641438012367c14e8d8b00f2067c07780a32392130c6d284c71b4e0144386877724621c740a183131fb6058c128836b079e363a20cc46308ce41740614175853a002409f817505861e720bad539291e17d433e8106801305d46c98009242d0f7611c8d9682eb002465c8027045236a41228d96801305d42f08419053a362c013915f1b1e06641ee8d9b05ee364c4cb91c3083600246d143dd932e05d400d80211e360f7486b8da901860adc16092af1b2d265e01480131f0d1c8605791208c670a746c5801b00423c6c3194175805205d495646339bd603ac6cd925905ee364a0bac29d0052009c060822b1b260f8c6c58175242d106614e8d8b00a2028c07780290832118c242847f08f2369c6d08da3034e01f4068870f23921eb42608da50c660f8c1f484151a0e3672319c419090a369c14e8d8b08c6069c23c8da301a203bc051847f1b4201f48e480510e1e1eb438687d5090e36ac05780130bc20f740368cb91b52103c24a85550c6510660149121053a362c014801b255a05d465c8f8b025e10646c78da31b52265c390823d1b2617cc32a4175a2be10740ba4721853a362c02880a3005250b415a82b70566364c6cd8d95034a01ec90a870901a2368c890841908361c82389c7131b6d50b614e8d8b0036008478d9272a4870ad43ce5215a3be48546db47219f1632e2126c7210eee490c0f682f7049a0b247ed51a584724692a0dc463090e12242418d9f1b4e57646d0535b9b2600846d491139e3608ec11e8d97035232e2875c01b00423c6c06280d1018611f46d1429d9e3604b2051c29d004e470c051505d9b460c0c0728f8fa226363a3cec0272385068e0d18da08e470fdc7db8cb88bdf17bca8940a39b260a9c6ca82ad1b36506c193935b055e36ac78d80a31b4e10e63718d19096215ea051cd93054e36541578dab0c3236841568d9b28360c9c6c6830f0542365c78d8021053a4d6c0d48cb9003640fc6c7905d1b46028c077850903461c8c3ce843b08720e647c78d9f07a643aaa0dcd930542365c78d8021053a4d6c1568d9b0036030c1538d95004e200c16a835ea6b7364c1508d97055a366c14e8f1b26b6506c1b2837b1b31506e1578dab090636842438d9f073212246d382a71b2a0ab46cd80a301de0c3c1938d8d0a12068c391879d08754d6e15786471b5541761578dab1e3611f482e4d178dca19dc30e439788d6122c6d08d5926b6) (ReplayFast.packedGroup 6 0x11d43e8880a844f1aec12641e1832a08743d886bb044e07845ee824d8a6a0f145dc41e18f62089c0ca867b09ae12a468681e114d228bc2ac8535066e14320f0c4d70f6207a40ca867b067a078458942278d4619ec33c822703d2294c19e81751625089e52f8b1b067a05d210ed4cf034907c61a2945283d3135c0cc41e191aa09743168329067e436a0d2cac7032a19dc26b8d0d100e1ec455d84a909ae150425a83af076e176456d41a3813606220ccc4a9076e150425a41958d461a245f684e3032a1ab44038755033105d6759817529c106663518ae11e6e3b9a0cac6a317da138c8c686a317da12a427187b118220654b1384b4832b30441db8bce82eb378ca264151a34649dc32b4149837a15e20a1c25d0c45049635e947881fb0b1481c40ef821a4322068d14b05b9028e19d838c811f14249364009836a55ea003c0d520a900160f9899c800736a40028003048a32e2002cd971b52000c65c823d0486364c9018d9080073c6c02b8da90002000c6d580050146001c6cb82b90c7e030a003c0a3000636ac6d4800100ae3c6c0048da308fa001a004c0a3000a17840478d9f000636ac6d4800100ae3c6c23383f50f260b0c0618483001236843d583992c61028e6d480ad01c6365c0518d9304824b746c840a39b5202bc0568001222500166d480010146364c00280ad015e444a002c08f1b3e36a40518d930bce000c6d5800122be363c02b8f1b0f26365c00282b90142368c0618da108ce0fd42448399103e369a067c03f2211028e0018dab0586547c83480151b223e54884408fa1ae000c6d5908d1b2e121c6d4800100ae3c6c003c0c305864aba001cda90002015c00180070bc217942f18d931b3e023c6d180d108d6033c6c8803d03e641a401680ad07260e741d280a31b3a36841f48d26819f3e546d480070bc2178c6cf808f1b4617946c9800122be363c78d80a307d2105c20e8d9d1b4a16141cb847f24b23e6a051c06d131e34a2047c0e5217d001e83e80071b524b649678f9c800f028c6cf84731b52001c6d191a31b3a0fbc1ca83d70f1e0154316915f1b1e000c78d85f9011e04a46c5920303f646bc0cc8d971b2a366c06782a8811f18b405185f91b52001c6d1808f01ca000478d91e71f39023e00392f31b45001e0518d9f1b52001c6cb879b011e36940518d9f1b52001c6cb83f501a2457c6c784231b3a002c9c0878f1b4e1eac7ae80fc811f03bc13c80a31b3e36a41fa80d108e60154000915f1b1e34dc3d587ad0f1e0f5c1ec8399097e130c6d08da71b16023c24092b50e1d03be0518d9f1b52001c6cb80e307ea0344239862d0002457c6c78f1b0bf2496407781251b3a108c6d28d370f561e3c1eb83d9073212fc8c08da0824b028c6cf862d0bf203bc6d480011e36001c6cb80e324b20fd4068915f1b1e002c9c0878f1b4e1eac24080fd9a0e3682077cda9000e4982051c62d014611e432740a39b52000402b80030146365c11d82411b26364401e81f3005a0e741d4946e814736a40008f1b01c6496478f8d928143120c15c81a8811f363c78d819d032e369c6c6848101fa148c2b9400b88ce0fac8db4009a2be363c23384891b4e3edc2c18f3c800b03ac8f64003805200246cf81431b1a000c231847108da369c0d18da08007002c6d5824d1b26000c6d3801b004200146c7915f1fe20f7465c4005800a002c6d581490006369c0ca824d1b2600246cf829d1b1601440518013033204bc3848cb902621e3c0ba400b853a362c009808f1b2e002c6c7812f226a32e2005c0050006369c00d81431b1a023c6cb928d1b46002c1268d93014600246cf85ed1e5645bc82b408f849a1e4a002c00b049a364c0048d9f053a362c05180a1011e36ac2f6800503d2366a050c0c1001609346c980031b4e00246cf829d1b1603bc05080d1019e368c6cb863305720acc0928dab1b2a1c542f6927a811f002c1268d93053a362c05180ef058a0afc6cd8d95034a0bdc934400b849a364c0018da70012367c14e8d8b1e36130c6d2800b01a2033c0ca8da31b2e03042c9863305720acc2b98dab1b2a17b46db915903e1002e0048d9f053a362c2618da5049a364c0018da70286363400d8021001606640d28d8f1b36457c2ca8cb9011e08e46cb901d06fe3bda047c595015a0304952910f06ae05440f0400b849a364c0058d9b011e07a615b841a811f023c0a482511b55023e14e8d8b049a364c6cc800b1b3600246cf80031b4e01440518f1b0e1e1de47d6808f1b2e44041bd93a31b55002e14e8d8b049a364c0018da705ee08740058dab091209349ad400b843a09346c980031b4e050c6c680091b3e0a746c580510146006c2f682510e121e3c8ef808f044e365c00581e9251a0f5c6c88da307ee49dc65c42518012367c1268d930bda18b40018da70286363400d80211e3601ec03e82791b2a3684240852301864a1430d934a843b08746cb80ad049a364c00991a4843b09346c980091b3e0a746c5805101460ae41598dab1b2a17b403d821d1b6d09363ce8251056a365c067829d1b160b046cd81a5057507c60a18d8d0012367c2838523103236820d1c5230885065600d80211e36031406880c308f6368a001c0270006364c8e28d9b0006364c9218d97019e0a746c581a7004e08b415d91c280070a746c5800305ee07c46cd4003811e)) (q (ReplayFast.packedGroup 6 0x16248bf479d81a61e722c4c8bf0b113b1624184429d7b0b141b24e7b9cf6176274cc24b2c113a2631387509d03092cab34e7b8eea08442ef49d38b7251c24dec05d085e23ba4ddc9bd135b26ec4e98347135939469168ce093770d0c1a089ba9c8f395c66482451c8d335e0e28cd69c9b2f3c69a89ec9bf34c043944de3846208ac16188a49b6f484c1784dab8392335a6d4d3ad1421369e7268e509b4b27745d68d351745368e1a386d89b431a443458ace92ab189c4aa494f81d2253a6cfc69527b1330e19a8cc29b3b0ceca1c4d9b8c1e581a6ccc33b262135866b087649b2f150c0b84d958472414a21bc445086d35e62338d789b270a1c8c140a1810a02826c8c5bb1db5029616b80a4804b1b448974019804a00620d9c0772b6505860d98160869f037c1a7411d87d604726c7c54b1d01363619b95769b171af499647a58c4e1e926c3c543271935ee2a18f689ad718a497047f18c521fc26b0cf892951006600880189abf0ce4a984d4189de539269bc56f252534d62a193a09a6315249d24d29971a2e842aa8b989a4f0ccca254d25842a08640fa95f287f7036c1a742a98a460aa20d2c1a51d7a0fec1f983ed1ac506960d28d25080e0ffc6b54d25a14a10346af41a5834a429a690ce7b20fd0b06160822e8ba316b430084d70ba1341e29e83b709ce3d422b0c81b27d61f342b0850a99731d8c17e4bb98aaa2592290c6810cf250f429091368bf31a6c8b543df87be17e2534c2db2c151f763ee8c28945f0b5c3789530933b1a84995914f1dce265e16192dc8ba3174489f42cb88620b2c217498f83624a624b2c1c912c9258696d93ef244d162e64e8f670916162a4acc1cb09d225624aec2e524b5222e2a5833b111609424aac54127d11e2e2a5878a929f11f407e494b8c0616b4313911f2bc917469a685d09047150c78146478a823c1a0d2c1a5216907be19c81ee8adb030c2b686471a2d207e40e80c30ade579a40ec56d1eb509f6044854521c209f240cc64504a50bae19b951881ff03fc175480b89fe127428047e9ac1a195a3e8c4e929011e7603d91e48f2b0f9c9274793ac52495a23cc11f08f11e369e8885c8eef3d94775812f1a55111e2568447089e142c8b1913e8e7745f417e42478e76091a3a8c20b07891d3e19995fa8e7b1afc17287fc8923119c24843c590021b1c3f6875d07891cc6314820d079d1c8e2d5865b2556187a38ed2351a191c6629d949c8e2b1374614471389a60662386c3430db11c268a880a28de3085491e82188c9306e4311463f8c021a348ec46339ac611246b045f5a4ae44822f8c451089a426a2f2c0db0139178e2a192f68b63488c35645af8b6a1656a9f85da8b0b0d041a38b488aff11dc2214561888a112c86f455d88de3d220c6c18f00820632267c041201511e609c948d251111c6a888a9a88db18ac3138a6a88c72f1c3158a6e8873120c719441b82a620bc8278ec88833159c71d43dd89ce355a1edc74f0ba50f662b881bd0ec90f563ba85dc8533097419a8298879f1fa43aa83c591a6174a1d4c3a9078a1d441e785831a410f3e7d4823d1a490f1638c8243046e34d42c18d3087530ea47b08fe10b063f721d4c3a9078a08d47b6858320510f1668a85831b110ea68d99022873718d446a439785ae195a1c9c63b1a810db61db8d72869b5014347868d12962f844a7958c8607150c74442f58afe0ca215dc029002e0422155c4ef05550ad604284811fd50aae26c84e917d50aa60db948a853b3a64710813319a50a3ea8f861e84a30cec76241ef85ae0e220f0cd831b0e1b4c6ad41a59d7a100c6b6419586760ccc0ad400580b600120c5c27503160bb2090c62d1149045e0ca81a502421a2426b84a91a1a20143dd914d032a048426b8d0d100a1eec40384a90cf219ec0d2811703c21a8c0ba82510d761a84344854f0aba500c71d8129051e0a742f882a905ee0bd40f784cf0ffa0a341cd85e107d20f5c2d8878c855313fc08f8eee853b06542a7828f0da606940f094030cf238ec094812109ae1a8427f811f1e610a3e0f085490cf214a409f8195024219ec08b86a302ea094433b828f162615049a08f06851f135c68695bf100d09462a48b2b22b64ebc6868823100e153c3b489610a5107860908117032a19ec1288bfb275e1564686882322b60cdc0f042518242069433b85db040a138c78e42278c56087688e942e82eb0cdc0ba41e1a3ee2fea090c12116b2045c5f381951b6a08140f08a5f04464b2458d824b26a1078610281a5032a04845ac8345263904860908b1b0676045c5f38955034a22bc350867b03c2087419f832b0652260c0a781fb044e0936130887b2059089e5c792ef09f6184c81382f71e5d07860908b1b022e07845f3421d82422c6c08b8be7034a065434486d7104e1d54a17822314bd078633c867b0d460cec0ba862d1df62294091c1fb21fe17e2090c11717ce06940ca86a10d120b941a381210ec2201c41382fd0d5a1b5c10f92ef0c5a17e444c84130c9d048608b8be70eaa4ecc8fa41178d12045c403860f0d55046e17f84c10ff1045e0d281950d76058c3448769043a07841728347022e135c2548d0d2332208c86d87fd100a048c09085590b5e1d7c17e82af2be2202c12792210289045e0ca81e10ed2089c0d28195068e0b940b184ef2332208c86d811b022e) (q (ReplayFast.packedGroup 6 0x6620afc43f0ad902de35e863702be2e6405b8b410d86196436088950c9e0134163848b173e2e3426e8e07228a1e0c2a7938f06dd057e31b815f0cee19ec02e817f017a03041ad825f0c4a00a417a417f801e05fc35e891b04421bac2b580c3018a057c35183e500ba19dc6ba8a43173a2aac337857d016e2d0448c89172ada17ac318902913b208c480e80dd044a32246418c6918fe30e4642847303860ac404484928443003c0bf86bd00ba246c1ae80c30946193a0bfc05d02be19dc6ba80b7015e0b7481b415f80ba52ecac2800f0d7a02dc5a0891b00ba199432c863718b2563419f835d173a2aac061822520520bf41639034824316fc92640bb81263faa05bc05d06aa316400780b7017615a42b5805d06aa58b4199867b1f52097c06181d922a502ee05b805d017619ec33b86dd226e0426154861c817732cc02e40b98496048205bc05d06aa4a7a054d43d0cf20d54375833325c6151c30c8526811f135c580405d8d7e1b0c33293c51601016e35e90ec80b30c9c0af401f86fe3dfa00ec4c71af1006e3198cba801f007c047801b001e1acc350810f003a4b2c42040578676540a00ec01f003a016c02b801b001e136408780b90511007e0bf808f00b6016400d800f1136570444f810f023e254200ec221003a003c04782192a0205fc084805b00ae42f400f8925113602e4136401f811e42f4084805d00b6007c44d8eb71cf2179c766401f801e00740478213140e02a405b91bf217a000c05d801f0a8e110c0bf8109040a016c44f92f912220b841128787089a39da2c6d21326bd0426110808f0036003c00e82130432281c084808f2a02247426c92ca817302e402c8057053a0e1ca9a4381840a1c7210bc33b23a9042e2a79096811f023c494808f09de05fc05c8501122630a440387b122024be408581d70441042e02c80570036003c62140b7801e00744798212811f088405c849d072e003c00e808f042636d2047c01b07021274484858d0a96151c3ff80b72bea003c00f83c7003a085c00d810b0176110c02e8059110a38647328e631cd2399c71780031cda11440474381893a02e402e805b00ae007c007801d0426448c4a4842b07023d1c1e348f381720ce4007801d04de1b3a457ce7119a208d472e47bd823e0b843de484180b6247473c479f89b244fa323c5470d9d076e11a8ee88173007400781db00b6015c05480b905ba084c14441db83b608820f1c79f1ec2345411a8f6c83b7191c0ed8b230bfa076c59181e3017202dc788801b001e042c93f464783c602e40ed80b716463c44963927e83c702e40ed80b716463c4447b8647038a072c45781e30d9a0cf497c94c90619078e32381cb115e07140ed8b2311ee17f497c8eed11e5076e0bf864700b6015c007801d0512078c13791230cae076c47081c51d7221020edc0b70152076c19e90fc83c7191c05b80a900b6015c45781e3039623828acc5070885453e17093c49f130d04ab590cc9a0f0cf41494bd18d7a566a4dec6c70cc21752486c6271a0d242602e8057085d240e31385ad2b6123de007801b021e016c5e88e7291e7017402b94d691df140483c489b89f20882323c89b120624247c4890d11de003c00e8219113223cc47b83af0c8d24264de805b00ae252244dc9bd00b6226c42288ef91de24244de86b92b9a1ad24ded14f137a22ba8a7c57d0441453611f8d32937b0c34477849d00ae13e44de512f83a653c20c8c261065d012602481909daf3b5c785511fa23e30643088bb0a23f182c3028baca23319fc33d86810bf6521ca4742018c3a188c15f8200a22b4e0c17786650cd64c9a889c62d292d444636292f6a21f19dc2ee51018a861f02875c34122d6444445f50e185c61d548fa87fd040a16ac2ed4a5f89ce135c52f49f193f627c42ac8a0aa1bf020498250d78d92168285fcc050aa6303a85dc6e506d11c861ce84170e4124061f78900a16b42cc85d83eb21891e1e6db95ae8773114401a83eb072a002c3c383b886930d240054dc580ee01f46e250a58d06426e28f848129bd423619a83289b431a3c6d0507d8d06417625884af0059415e01e82190b6651ba235c46b0929415607d924ea0a716a40d885a0a09f493c68585dca077050c2418d74a073010c10c50298946194a811c35f0dd5402e35d86bf16751f7627a87dc854f189c6bb424f83da0a9c1274ff18b82096c30f4f6b82663daa7f5c3351fbb097414b4fdb8a864ed217ac2f50661041e25881069af335e41a4c34900612f465e88e9d00be08ec11b8dae9f8701e488a4bd199a608f474e49bb970e0ed45e849ad937626b44e34fb7a7ce30427d6c5530aa22e5a7d4c3551f3b0ccc1944f9b8c0a183c5094f959f8608dc7fa48118d7620427c7cb850a8a27727c5c5430a8227aa134c26900053e1e33e861c9e4f3c9c0c44f698312064c2a495449e4f3c9c0b04f5da7060bba6efc07b00ee377a73dce7b0b7221ea7a9c25d11490f6e31482c904120f6a2fbc67b0cfe17da7a8cf5117a618ac53c4f518c52189c52c4f4984163bc430294189e5f0cf479789ea9e633eac2b94f2f867a0cd44e289f70a825662795c0af017e076a78fc6030b5a579278dc2050ead3c1e349855322ed1cee39d83709def13447284eef8c6e4f0a76dd28922e6572a586c8c9161922fe34686090d5516263ed877d0396) (ReplayFast.packedGroup 6 0x560429182db03a657b48978ec92272194a085c33b0a9218cc36740b7816e042c4208da50fa64bbc22787650c4e2e245c18d3513a91d9602e87fb21ca1ecc32e87c30ec9057e00780c1015e02fc0af47398c521ce2389cb87174a1c4c5c94849954e2ab43898aa8908b18dc94f86e50cf219dc29489710bd5210617a831c8fff2eb47818b908fa7150c2a089d48c67003c95385650ce619bc20c94b482170c742a483bf016e0bd4a7c92ef09f6042c2278ca70d9e0cf4319862900ba3c92319c05d149628fc52295bd1481113e97794f900ba11cc1db87d316fe0b8c2378f62821718dc5d68b8516862e8c5c886330c56291c19e86cf185219bc653880d0dca113c08542f58c6e15940cc82f5253e19e42f5897125651e960e28d6e8f33150c29d89da801b003429547878aca14042d0436d80ba1fec6ab87e10cb61a441b68aa68ecb2e245d38713172902de05b8b0715fe017431383b70a8225fc26890e509522c0205bc31d160e2c2c57f87650a820edc3138b0b0aca25d405b4765960a54dc30787378a820edc486865b0cba1fbc6b946dd92aa4bf2361c20b0b5a0b849ea93208bff1d8492d450b886657ba237c5cf0b964cc2181c4ef0605112e0e2958886430af4101837f2ba90c76026831c8243401409085ea863b0c745c08aff087601745c48b8509562e1c553868d0b5a0b94190431d88de112c18e86a30c7a17fa1eec5bb2bde3eac87f850b08850c761ee8627063a2e7ca5b8b9d0a8217445c6431d87ba189c02e83b709560c745d88ab30b5a0b9434d911f0e6d0c7631b860f09560edc29b862700ba1b0c55882e50d221cdc48685ab174a18742198b9303d2135c3da87af25761e8c3e2814108b2505c18e89de8d870edc313805d0b5a1a342e8873705ca2aa21eecb9b0c6e0f7435185ff8b7625d4af78765249a43fc1ab850b805617fa1eecbad1756182431b8bad155e1a44285853700ba1b0c5d183dd0c56291c64e848b228e2e42361cbab155e18dc2858bad270e22543278225108a321c4ab9026889701742258b9b173e189c2a087fb0f6607a45c6444b88960edc31b86270a6e0174327848b0cb210cc8244659801e18dc32788952362345c30e8deb0cee3162225c46f16862eb4285844b08762eaa225c5370c661824225450b999e2eb2225c637095614dc4a288070ed21ec43e38d3b0896142c2a786e50cee17ac7eb8aae8c67225416395fd155d11be5838b0b16060edc313808f27d510ee72290ff10310dfe33c94df21363d6a190c7e5100a4e1218ec48b0a9e4b7a05bcb090ba22c0202ec31d074202dc35d86bd17420c842a489e317160c742da805d06fe147401795250286097c1938a4d0c4a022461e8db520d22ad44c18c3505ee30e21bfc31d0b6a220c05b86bb0d7a2e84190854913c61b345c5831d0b6a01740178efb028614bc31c8a4d0112189468c832b05d2413c0014321863a0e8418e85b506fe220c02e831d0d0e00bc19086ce86ff1aec05b831d0b6a1af45d088830a590c7e19a8ed6863b02dc35d8baf0d7a2e8402e86c30d822e2c1df83b7063a10ec18f867d0d022e5c1bf85252bde188c5d983210ba240645da437f816e017436186650d821aec794837e887702dc35d8b8b076e1af45d0805d0d9a15244f1846f0a3a10ec249c25d27fe050a237c0b70d761b3402e86c30cca1b04196825d06ff29349c18848863f02dc35d8b8b076e308402e831f06fe278c661843b949a022461f809f0082313a1bfc05d0d7602dc35e8ba1066e054c175956d1dae2ed4a868ab52792293218fc6bb016e017461086bd17423acc29389e308661aec05b805d0d8619846a78a4d011208343d2431d816e1aec5d78b8b077e1af45d0805d063e1a045cb846f1e16293418e86cd0a8e15241978ba913c6092c38980890f6a049c6b5431d80ba1aec35e80b7174211bc33e8b8b076e30841bf851f0c460c74367437f8d0202dc35d8b8b076e30841bf843b13c511be33e8525064e188a21dccab0d7602dc35e8ba1172e1a045c5805d0d86198c360852b1e1610cc3a18a4d1946022425f945f08bd0dfe35d80b700ba1af45d086c30d82054c175956d1e162ed4a8694ab14990c7e05b86bb0d7a2e841bf831f0a8e051c249431f816e1aec31989e3175e2e2c1db86bd17420174361866108760cd418f8a4d0a5a022410684330f4910ee1df80b70d762ebc5c583b718421b3a1bfc633077e02dc35d8baf17160edc61086bd174201741bf86cd0a8e10ec220851d092611bc00a86590cfe186c19746599842017432c95670d424df232cc6bb016e2ad45d985b7044a3202237c00f016e1aec4f18b8b125a0174a238f0b149a027c0448c3e8877003c65586bb016e1af45d0892d00ba57bc2978ca502b20c9c23786490c42005c7898ca3073210ec3cc878f19f2131c8f48c5686ff1aec05b86bd17420dfc02e4633877e02dc35d8baf17160edc61086bd17420174175956d176a5434a124625813e213c02185de816f013405b456d866e4a3a05bc0b70b6a18dc4418efa816f02dc249d2ef09f60efc654942508e752f45d6437f8a520c7c36742b1801e4174815802c816f02dc15882f58a8e159433e86770a4e18540cc42b1816e01742a385650c6e1bac2f58199063a4c52110c5b50bd506e600781b88387191446a41998aca1b920bfc36d269a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6a733c30904a1391606f82969c7b04340014e2f8ea61d7c8a143df87be193a0afd18502be1d6a49ac335126a0a4c14b86751d72481a703c2071e39381634882e109de4a726fbcf2b0b4d37d619e8f46859f0b3c0ec8339071937ce0218047032537c62a5914a9bdb255c293437786ee1b3a6f5c49d197936de1c285a49b4b159c2d24d8f8c122e1a66ec3fd07ea3372147c231051d1dd63ba85d89adf35bc9bd4d8d890e4dea6bcc0ad237d35ce27384d716b135be66c864e9aaf07144e74d378c563c92693c1b51d79346690382969a2f0cfc1bd91fb21b5340e33f8d029a2b557caa885de9a07520c2ed4ccf8dda00044a2d5a7072e25140f749e98a8227a2660c3930c9d32fe1639122997718246014cb38c122dca655c47d0c9a1284007838c9953004c04d4c858c1e3212652c6390c7932267db8bfa990b182460d414d839a0cec2a4814d1151278e307861313c5080e1018620915322a47644c838cfa149a640c0ab28d928be19c8a2e98ff18d4ad34c698e66195a62bc4990942030a627d5a3104d310e3078a7a987f1ffc3274c3d9e0a04bc6a84c39852640e414b449b8936030a61acb232a9930b634585330aa64512614c54128c913d62a1946489c7138c27a8bec984326045954bad837a030a13ec62b04f92e8e2a1853513f924168fa8905244914362ac84ad09ae14d42868c289743158c21f8526973b1aec8d04b99895236dc25b4b8f8aaa13746784b8d8dde27ca5c1c3352b412e06170943296831d7ca2b4b3d8a6a12aca51918495ff023c521cbad1486023c5598aff161b15045c44aff80ba4c0a577cd290aa615645c7408f811e2bbc3488980811f2bbc583808f0c4e2bfa047c08f0d2201743e1854115fd2606277898095df2abc5778627154d2bbe554805d10b62a9a4cfc11f133d2a5e74c8f6e919307ec9fe488b83ae028a3c5c1d718b6222c3c5458591922a5c464858515dd2326586834111922ad2084c63718b24a7c33d867702120caa582c565253d290e3138b8887b325d41ec8f3093b7276c52349e38c122eaa190c33f1edd048662c86e5064204824edc62b170911e60e384df08f100768418df72122422c784801d20f527660a582ce93ab2614681444d889a275422484451be1275683a84511be5006e00d8cc1088a114465f444d9bea421422690768f7b3be476f823f19d91d3eb1b89168e27437476441ab9a863dca0b6c69d0f7902de05b816d06aa06ac0e7c69f18b106ae05b816d039e06ac184943e839f02dc0b68713039e0d54b1683090e9e50fc892863c8e2702dc0b6830906aa58b43a7943f05b60b4c0e886412972030a0e7c355039e316432c929f0cf60aa489b41cf86aa58b419981d7071a0b4c280878b039e15ac38940a98aca02a20e7c54b039d027606e809c93a73a245bf49c98c0a4e220b6c04d02d9003e00790de92e3003c83e4957801e41724aac00f1cf525460078d26929f003c4e94945801e253a445c00f1115207e007881e8fd3003c3f44649801e1922126c00f04990f5600783d4856b003c15a492d801e30b2384c00f0e110e4e00783929253003c8e64925801e3cb207ec00f01f90a0e00782828eeb003c3ba4517801e145a48ec00f2bed246600795dc859f003c1674917801e5602489c00f1c792446007958a8c83003c320490d801e3632484c00f1bd90d46007835091ef003ca6c48f3801e511a478c00f289521ee007887a915b003c45648d5801e497a461c00f2039227e0078e949137003c7c84885801e40fa399c00f0e6521260078d8e8c63003c31840cb801e032a3ffc00f1bd51d96007928c8e27003c938463d801e4542061c00f018500b6007802c8c67003c86a43dd8c6e097438943038c6e35d412e867f0cee401489582a90dc905b60b692ef29f20c0c1ee8b7f0c4e0edc3b243dda9f24bbc05b805d09520f745c48b831ec630a439c8807100a18dc0e187b11aea2e1c42485ab27a90f76a7c92ef00ba4dfa181c16d29f21ffa0b6c303016e05b42a183dd0c6617445bf46338c660edc2a1869f00ba3d5c2688f2486070f7405b816d06061f4c4eb85d18416213a1eec0b702da0c0c4ee8b910a864f141708aae8607152c9e5416d816e05b45a18b47060627242a18b3d0c660edc59f85d1168a1a8c31e8975297606641ee430391e22d1c181952d167a18cc1db8b3f0ba235845a2471382421b92319c7390c6e0bd412e8d75024219dc37245b18c521c4a0b6c16d016e152c19b92b7060618cc44285b1173e12ac02e8b8908e6230a2d8c63328c90c0e007854b0aca1b8469b94b482db22140b68627171227544118b7e82db1f4c02e881b0ff61cb43db8809060611cc4f081c5097605b425384ab027e4acc5cf43038fa6017427785b10f860edc32e830313a922165d687c128c9213e97a9254908307141ba47c18a822e123c3c1b91ae91c4e1068fda839f003c0e746338a6a15045c040b7809a02da1b6c4d321c90c761718ed9148d057e3db87c0816f18cc3e980b7077e0c7431b91b102be1e1c97784fb108256a439c871306da2e242398a4b13c202247024713a4c6503c04e436d80ba0db43fd86010f663584389484180ba2eb45c28ba3172256a4523862b261d1e1e00791b10aca151c94f958f0f0d18ce18e80b7089f003c19d85490c6e46c4367866f0ce2207462c86e50c3a) (ReplayFast.packedGroup 6 0x589c759441b8d4e151c18489e30676316c0eb814d04a2085c15b88bb083620bc0a993611f42063447949e38d4e36d41848ee3093a278c6529153821a3a728a8d6291b71453600b88eca2970204042852a813b02749318656a29304342358e9c9a77321469d8d0c994b12740008657194a4e9a69dc8070f62183c3048d3b1805451e9f086ab100e1d54a1784e714e5401635584e7100e584c7d3875526be4f824d3c6270c5629cc69a89a69bdb0cf48024909921237b28a2c62d2b85450e2da86230872229286fd0df0bbd32a625495ac86ff0dfc30e471399521c4a454c1d70a960cec4544ec99cde3a3411f8ce28e27075c2a58ec90e2544e621f861ca25f2a64543934f158544ae2a49528a24b0c247e4511f919e4cec3545119a2920a22880c33f1ecd43f6a519288a1db038c14d50eb86660d5408450e5a85e463c45f4ba983a22ea286fd621008a0a6286ac54508bd43161039614a17b15149d450b78c4e18a450e50b5944a18ac55e50b38a8e14a2858d5791f8133c62778d0919e2156482e8a60a15f252489a8fb49dc714046a08ee2824718d4ab381232bdd42a60499354a14f49f493b8296a14b11f423d86ea9faf0f4469682331a7d192ea57827487bb09747eb83dc86af0d5c3255097a65e2f32847c69105ca4702593c225164d41f61258433005d41ee05682d1057a346283bd1dd025a06b47b34903876e240a77ac67f0cf63bd412b85eaa0eb41d4566869915d141d634d869d17e94176314862b1775413e6078a0f03922dd224fd21d093e44220ffc22d03f607fc2f550499412134c4fb503f86b2056a81cc225023e386a771c46b211d25d61db8bcc8c8b1914b04897528fa095c77148198d4616ec4ba90a5103140d68b48860a057283c29f8c0ea0434fcc25d410782aa041a7f6d4e7059538b6509854517ad093e33b8679049e3fb2239ce2d08e5404e7518c1c9deb18dc77a8c58828b196409081451faf19dc2f54ee38ad60d7a2dfc61f0c4216fc22144cf9fae2c42020d62100820a62214cee3099e02bc2144ef59dea1b92806c12f1c31396e1348e5a929715144a54ed58726187a75aceb51da93fb69b194fd0a51093e16282bd0c3d065e26b84e71635051631b88950c9e554c015857e824318dc09040f1832e03c40a29221049d2bde31386c690ef21dc36a8af69f4f189c3148a529dab2f543158a7a9d773aec6714c0b8d761af46054d0988da2f12677cd09026a04c46774d099a1204cc76a44198832030a7b4c32906ce0ca40da832e9dff0304115440d881a338a738ce2d0c0e39c224fc49f0b513ab67568347068a2bc2756ca8706862a6265cc9570a512dc60a98549095e11042964b2f81824da243bcb2f16e20d04570447188e221da51ac6970dae32e4414447188e20d1ca888af293b71aeca3549019202500451a90b107e642a2480c90121691ce639c89da9203240485783f5214d28d61ff83ed216d271e4e38b19011228d2716c3b1076a2f4a4d6ce37135915ee2bd85a68b9b04c477f43b98b9a0ee270fcbc1156e0d145a54429a55a10a26c0c6bd0d7e2ca26bed22b180d2cd635f8b349ac70ec45e54d118112545a663cfed198d32867af82351c3d10367168e5685f30be4928840b881a35f420884050816358a615d52b194234446154d699ab235a47564d67999608cc666440d9afa103420383ff1b0110366b3840d216136167b4838c9afb3e9c6be8401080636126becd7d08124312464c6352bde2324ab34feda4ba08d4aef43f187e21bb21c7c1dd071d3ef67fe81331dd53eb6809900d07d640827d3d0b3215e103c6b24d29845247141c64d239a524b4469182391f7934a67f6914d1f4d2ea60ec8640928b39e411c8e8a87e34a444a24185830a08e480683f12025077605680bd03b92bbe5778d291f5a2ea2615cca1185534865f88c050ab23072030cd2100c2475c6a8502780ca04ea80ec5430a6a2802030c06107d6352a802c5491e8d3f5e587855116252a362a08abc8e6f2a345478737150d03b607687332c02030a7dbc20527313eae2a08a529f53148c0db91bc9f231d547c6c20b26bd3dfe038803911d2524a7b9c22d002a46aa7b0c2052c2936961da84b8834704b44c19209015606b40d14b6b9ec207149b68b6a93c7151c6d2474f86aa1d3a39bc4e70e6d11ae4f1911e81af035c2354f6d8d1a43aa02cc1b500b1124e19a8492975f02dc5d74dc580f2371208dc69502353d8e03b91d08fd71aec3f543738a7e0dca223c537088d106e2a4841a850701fc141411d819a0472126c0830499001e0ce80069233588c48c4f61939a072c5024f5d89ce4dda7adc3b128d234ec5ef489b868a41c21adc35d06b6226a764c1d70a96543c07b8ec8829b02ac0a643a780560e9c3194f57825a47740d6838a9e07139c78149e98a8627a2798c53926053cb61708e768fff1ffc3724c89a6ce3222789c6910d1a2b8a784d1f526be2a3a781c4d7158d3be633a91189d2b1a3474a4eed8a7652b2659c60f19653b7e2738c1496ab2d541a08b189daf14ec2a08aba9d7b0c241c44eb7815a02ac05781d306d21c224f6c5430a8227b2759c5430a82279a6d2c1d11b493a6617083b71eb93a56347869115952e965d2853d170d3a2610285da9cf718ac7c64d199a320a4a73bc54327b539c61d889ba9cdb036c14b4b9b8a6e)) (q (ReplayFast.packedGroup 6 0x282450b8ec113ed19162a98644995f39b468c4ca58aa645ec67044d589aa2ec264ecbb117ea51a45eb4c83840e0d6263bcc571981147e28f857298b73ec476a4c4f875e40b2621c6bb0d7a301a616d15702e50f1631483c498430834a4d4c158e0245e44184a15982a072450a4661876a1982134c00304d209c473f4bcb982614f45eb47ef89da12f2331c4d50cc519b66278d9e8cc712a434c866c8cc33c9433086630fde17525c0c3b717b52cd629d8faa9377170c1db89ba878b1aec10683c4893703ac24d42538c5a094a55fc25b0561276633a85fc85631524a0182b08b97172c00082170b862afc0a295a7170218b41c981cd1ece0cfc27790db13b123de47b8fea915b00ac98b48a9a9da0d42389c8a90e2643722e5c5c30b961cc6ad48a868b97170c10b833b157e42b416b86a7029a1cc419f8b3517023fbc456862d0c720d8c1a885ca915b4b4c19d90ad05ae32747f88499043230e41a88095008e22b46c24b819d6e0974a764b35a5a60cec85682d70a96075c75c8df30ce619c41378a2f206e00ac7f8825b012618ec324841908852afe2e18a87842a05324d8d60303f63642494c629041a438a40cc25d1ed107be18481ee842f170c10b46458aaa27ba10bc60f042e114e3488b810081085e10b8819157634d44d842178c1e206410b8041040a585402082051de642dc2298abf2ace19141cd824b225d114e0208205150d085e02086a7166a559caf78635042a364c19c82d7042e327412b8a2f205224a400b81d10afe3d9c2a386470ace114c6574b359032010410296150082081455f8a87a3de4e1240cc60f103129c631b93a690330104102961680830104538437f8cfa0dfa31fd0d90ebe046a2b1c6bb16690576758815d1646191a0aec15d2c4219fc00b8c2c85070edc25d415d853258847858d1f1d620a0c00981b502ba57d481d8563087e320a2e7cd1f27a63ac20afc2f30b9e3c5a020c4dd0c1e2f2c2eb814d0d4e0c1c307820b2b0631d40af863f0082397a31fcef5150e2064171863f157d2f2e26e860f2c56175c5614645838619125d4c24b2a152e862a286271d312e663f683c896232f2c3158a7293db004406142cf814e0b3a49ac0ab126920be06a90fa8ecb119c7b146a986d6355a1acc5431731007e15b801e8563452c158428381ba0a0a0a6c14d028b196444a863705ae0b4c16d864f12520d64373929f0cf619bc3b2856f226e05122ebc20b2c2909de12e8cc325c5085e94895a7175254ba0afc6a9105e42da0a6cdb5029a057c4ec82170d4e333c16b873109de345a10bc14d05ae02946af81fb223106e631a846a82bf175c0a6827702be085c0dc85cb9f66172c26e8b19134f082cab445cb8c4e2f3c58c820b29e9085e0af85d704ee1374726415f829a1a9c0af82d7042d057e2eb89a704ee057c4f68b190416461494a85ca93db082c1db92be82bf27b43138b1902be2f0213bc5d71b6a09dc5ea41b99d620a646cc807f012a23dc1a8903b0cfe06e40a78f0a8833316c2a58ba108312b9e9f8920c930347ec1b145d7829a2b9c2eb8c21134e0b5c900880521b21a9c4c08c4327ca56e4273885d1b362c42621c119055613fc1848c969303053457385d71842269c3458c4327ca56e44c08b12988705346af8ae70bae49f416b86a70556310a610c14d1abe49f44d38ae70bae0b5c900880521b236d435384ef18422174621868b13022c92621c11909fe30bc647823f18ed30863458c20985b050c81d844295cf58ac538cdb51d6651924eccc7f1909269e0a682d71d6123de12e849324ce2e0c24189d8842f0c2410b485da18e4eec61647c3864623da3c5c2d72245175e0eb86a72a5d172e42e85d717b20ed46f58b8a89bb189cac143bdac4e519213bc54109de447a128c20705e505366da82510b96053475a860f18862b9c103942f0eb218d4ab38127049609dc328414d829a183c1de84dd09de34345389245100e14f43aa878a89bb18ac82e8abd1796137470343bd9bd623220a6c68b0d7623241de8635024637ac328814d13ca269c52f87c294e3584c78e8ada8b971a9c2e5820b2249172e2e58db513c72b9c8628a7a905f1a4487445cb9b6a172c873882e91773a0413d482fa402201c3aa878b0c564bfca178a8c8b97480440387550b963814512478ba85e2af22e5c6a92b050f3e5128fbf146109466da8251190a13bc68688070eaa183c3048a77285e2b8a128c25128a236d42e590051f26451c105885d1dbe48041e788068e630cec75e45cb9b6a09442e586a70e6220bc45d94510f16482c35e86612516301a45dc11906123262417cdb504a21e2c39892fe829b1524aad814c8f17589c77647318d8a51920a6c2db029a046431e83930ce244e22e5c9e50e6232142778d0d248a201c3aa85ca8e632794a288731200a3e4c8a392ff27123b7a398c9e5223d172e4d385cb0d533e3485b45cb94ae279a20dc3b51ac50946a288db50d4e106c18485cb03ae152c128821725b21aa42358ca5093a06f42d246a984a2085c19f878b09a236d43548807105e1cc42a7849d25bd1cc63d88ecf19c2301c3988a70905f1e6c4a445cb8d4e36d41849149083620bc24e89e3190a329432b864f0c5a22ec2688d3b248a172c67848bb83a202fc82985a70d9a06f445d49e38d4e0c248a948bbac5e0e2c0e8863c905f) (q (ReplayFast.packedGroup 6 0x1aeca4d41f785c20bc49c8875a83632adc3368aba81eb06c49a4848311061a1c94780f901fe176402588f11ba6019c04281f7129e1ccc13181ad01ea0c144d68e8e84c7077c0df41f783621a1c94782b90bb20b748ae954d01c60f9c0948d0b03770c1486441b181aa193a07fd09b0a2a36d406a8067010a1a1c32787e91e8e185414585d90c32559c07f81bb0362046481e88730d061a948838f2101dd06c628a8db501aa48bc7a3828b237203fa080c8f3066103fe24080f900ce15e207cc0d50c9e185403384830bb238cc32b85db197a220c98986870c8e49dc21784f90516012c91780f92136084c34386a5223503e634386470516151c2d28db722b90356042902d073e035407c902d1b6a012c2da810111e603fa080c68702021a0a07fc1f701fd03e60c1902d083e0354359842101f105567dd865081f336d407c8309053903e62da868701f2424a06ac183094216d481684211b6a11dc71980d5010a19e40d88155004e07d44528ed50c9a38ec685826c82ab108402584771c66021449282b102aa572413182710c9a5552138c0f504d9098e3fa953882ab05542628c568363480c0f992a91bc5060e81685b502c9047635890c881f703ec08e8d71047634b208ec2450472405a07dd0591a7e08f47f440d5810a16d406a80670306131431840d588ee40b471985231b6a081448383af0b6a426c0338687017a06c40dd856728fe108420f80d50ca218d430c8f4720d203ec359867b0662098c08e833b19de11c4269887684c7047419d8d5b032721dc29d92f6823b043466240fb8d4a446c49280f9198903568168db5009616d4343864d0d9e187c064c285268a084a033d29f0c6e1204816864f0ca238cc2b78918807f3d9c19c8cae806f0b0c1178ef90bdd00c601b8031061100de93e8def0192019c74781a120d649f46f78f2120ca1144474803b07d21074884907120ce02b4233839509221eac3c7878907ae00dc2f095eb20d23f02018c03f0062019e03390611d1d00c601f80fb01ca41ac93e80d501c6553c6f78fc11e42419401884510dfe1e2408e88e9083a41c48338395006d047601f8e8e81f700fc884803b1d1d035601f927d24ee00f4a31955f22120fa407288b70d72320483590411bde3fcc837807701a9019e2e6906c807f00fc03380fb1e421d2a07dc74b2abe518c350841d0bf616f482b40d580a60a844174067807e019c07d8e6101aa531403891ab015a00548e1819281ab0c1406a80fb1cc2019c790803f285204747a68192823b0704051838d0672340207dc0d5007e1a8447490f5083a02b407d85bb0bf503ee35086851c3a03ec9de40d58e9600fa033c03f0bc249f47018fd300ce41341388c8901aa426420e8e8681ab49f470181a11e4242841a4909480cf44cc754403f80ce068449880671e4200fc0e0841d01aa177c93b811c81ab035410a82632266038c88480151cc23aa4755819284c7019c0cac1a10cad035601f927d03820cf406a9277007a34940c740d5807e019c0d08f2102c649f40ca8fd11f9a37447e580d50ab6114438187ad0921065601f927d03820c1414a80a322663aa40c9c2371ce9063e0c9818f01ee4ef2033c03f24fa07040339133023b028c18240678382339c4c18188807f00fc0e0811d034213e403880ab2356004c09480af11d20c141678066823b00fc0e0897f1aba0f44673803b21ea473c24f80af01ca151c2bd403f939e37f418289cf1bd20f5400a822d007a00fc0e0927d03423aa4730811d06720e343cd841d1cea3a940018e9f1d42179c1dc411d939e0c146f483d5007a398401f85df1a01019e01e803f002e005493e80ad015602bc0718067071a0f8419981951a2a098c71c8f1502390f560e0927d2212029c05580e302520e346738339032a3c8471c83d50eea08521eac3d51e2a39826f4c1c124fa009c0099109235602b407180e5071a0ce4199821304c637f479083d1083a177c08e8d019e2a071cb09411d9fa23ebc7e68dd11dc23f2c6808de9023937f61e88ce6939f43d489991ea8d53273c35481c716d9356e82590070472356a6aec071235623a405580130252339e71181311d4d322685181350262357475490611e1d17c62f88dfd1bfd2c466738c8917e523de24c8cc0908b552410a47ff9f4e2c422bfc40b1eb230aa10dc6372362196444a8cf301d611dc10d857f0bd619dc3ff8c588aff0acc46a856f108a4a7c2a4835d1f62010210dc65919e611dc44a80eb0c6e15fc2df802b002e0eb415988d504c6086c1ae8041066e042213bc33506aa23dc13b4d7d9e1619fc0a14ba98cd22ea43914d1d905a1c32412c53b2336367a232c5bb0c3e09fc10a400b88a2440c005444588ca1114412449187d61242192c3251b9534665ea8abd068a2d42673cc891af90f46095812d002602ac88441db83b60f4467382331fae130c6744ce79a3a130c67343d187a208fc11c92d6998b54d470b8cc5199133ae7ef9063046640920edcd1909863b740ed8cea99df33bc7864df783f60a226dcd1290949364e04583e5208e37da6c8c0b7175e0edc5c5429583f64b6414a4d639b72110a6abd27d21da01c26a3c07101ca351a297d47f02b6060c2974d3b815a3cfa68ccfd71f71345e6b48aa7170e40e45bf4cf187ca0f8c0578e54999f3a5c74883eb1d2509f6164827c9987) (ReplayFast.packedGroup 6 0x189c2a089a6807f0cfc125803e897714fc94481c718590fee1fd82f089230a7c417442f885e2ba45fa8a1325121d6c3db8860885f12445fa8c1915d20b842178a7d27721d4c3af925b067e399a24fc5410eb21d6c3f687b70baa199c141449188aa10ba243c62b0ff511563438df0885f29f45eb862b15d210bc60c868708aa50ba23dc5530fee45144ed4455a2aa2f4408c8c08885f29f45eb862b17962ba4a6d919527720fee3ac875d0fda26f21ebc2e317ea4f1416ec54117ad0ae6716959917e9076e88888dc835b1a6c3498aec801f0b740ed85a70b42152c0d680410132003c2a383d707f6043415c43fb8906185422185d911590f5e0d686a7001e350216ec1db0b4e16842a581ad0082026400786a70a8e565c21c8d410573000c7638ecd1d7e112431a8d8e83b7169c2d0800f0a9606b4020961b03b6012c17c41db801e169c2d0854b035a0104b0d840a835b06b40ed8205001e16842a3853105ba170c23983d705722f1a1ebc00f05ba170c23981db040a1684298862711b20a0c333939b0ba90b760ed8205001e16842a3853105ba168400783fb03b608142a585310b4e07041eb8b8913c20434179875b0e5a05cc04384511ab23a5c91f800487af16842a3800f07f610bc0ed83d70f7213b4670442f978e0ec45cf43fb83b616842a3853107ae1ee481043d7840a140a16ec473180a0ae6255931e83b7003c2d085470a9614c436685a7038236d40d6847303b6283c5e98c05095612ec43687b914f21cbc85c815d1665076e0078db5035a11cc1df85a10a9604341058e62835b169c32b9279220d007e0ed8d22801f448c0d685a10a96003c213801f021a0b1c80882d70862017c8848015002e567440b830d1b5e3a7411b8e72835b169c007801f22460ae4218901105ba07444f69108803f121c213400f801e02bc6c6400fa24616842d3854b07f60434007804121ae0ae4808937b073a105c40b801f1e22030c46a92b90f1600048198890803f07440d6830d0539003e2d085470d9a169c86b912320220f5c025843924ee10bc1ce8d0f0572121c007801f11e20f6e7dd802e87af448c93b843087ab11ec5d6426984d2396a1dcc01520850e7e2838570870b1c240e9c1d301850d261058331840e29e2167ce111b2d0b2e0de889e858703fc63342918446437a138c69705fa54143fc424985c20d14a4841f9839633520ddd17f25821b620d8c5b30d4250d496e80c10586448499541938a7613a499c858882bf573c38640ff8f621d54af0854302bd010e55480ff0086245408ec637123903fe5ca80ff167e23245c986091ec2053204ec3470bf1010e08e8a41040e010c4648b9315524e1c1128a4113ae2dfc04e808900061e546e6411d823a2aa20b3c2051b6904765cb811d172a03fc59f88c91726182416b8fbf2c2a2c041028eb0823b03fc59f88c9172e09245c98aa92b4e0e5c170822508fa4a243a993650ebe0a4488082fc808703fc59f804317221a1c4648b9306764a3c554811d072e4e1c1128eb91b721f4427e8aef204904760218b9101fe2cfc089c68706764a3caa540ff81fe2e5c31b80ff172e23245c98915123a2e540898b011eda2aa2089c0431722245448e8b9511922e4c7a98a4121ca2aa207fc043172203fc58081130c5a3d4c2d788a48227044ca4b8aa8822708140218db5172103fe4648249068603fc36b810181aa20b207fc043172218b42da88a504963a249a840438416010c58088c9172616b48fa87590fda181449c85d28087010c5ca89392b05010e4648b930c0a1a140218b3f00ba03fc5208d4f0a62274a07fc8c9172618142d6805d0c5225841ed875102ce14c49e589d68087010c2e58b9480870ccc2e180b7172e23245c98915203214c40218a4125b618a45cc40438666097416b80a51fd630e496988ad008607e489d864920763dd207cc5bb2bde1d0c99240f38c1e57e206ac75d230903465da8b4706862c2a031c33504ba4f72002c08501aa4d240028443015e02fc660400581aa195c07c8067000a3e0c28e80d100c6480c31a95572ace4ff49c5824c80c703446e98205000a147429280f900ce0354343909f00c60e5c08c897b207a21cc3ca864f13ca03cc31686150bb21a0c1d786a5220e13440d889e5059e000a031c0d1000a147429280f900ce3e0c9a480d5010a1a1c031940302a638ec07a88732a8e16d4aac95430d0645740d486cf022604a4352811d059503d6108820f0059018e06880050a3a1a1c03180d1000a03d4aa683e702b503d606880050a3a03e40338f83010a4e2c0ab924f087e16d4aac81a922ba04a40dd40d181aa176c30a864e800b16d42ed85b50bb24d2407c80d500ce021434380f500961b3432780ff090618642948101110612c465e9313245e0a2c3668205075e001406881a90c7a10bc268819281a3374c055954d01a240f41c290551c6e4bec4db89c3068e282a0dfcf5d209100163408679000a374c917833101565534068903d070a415435a81bf1c7204546618f5d04e2108c8364331835218f4a65830704e335247f9823d20e103d607a888314d21a1c06a9349197a4a3c07c89e50bb20ebc1384197832e2cb2167c9c70d7e0b3c69b8a2914fe4f8c45c42cf97822f646898ac284e308146b7826389a24bda0d8c00303ee06c474b845504c626dc0448a2284c7)))) (q (q (ReplayFast.packedGroup 6 0x3f9c07180e70acd03162838e3280b301dc02a85791ff611a41f980c5054a035c3d387051f86069c1eb404f800e3fdc7ff804f1ff2036469585791ff63ffc06d80591fe9036e22287a90f2e10da02ccff900fa036c7b280dd1fce01542bc8ffb07e601642488fe280b3011406e80d91a7a0a1ca8e912c809f15e47fd846907e60314027849480a3031424a404f81b6036402a85791ff611a406287a707a6037402c40079ffe001c0278ff900a234ac071805980b23f9a028c04f1ff201647f380e700a239ca02cc2a5053e15ec801405180be02ac02c404f8af23fec23480ab009e1ea43cb86fd00a23f9c07380e309a9016638f877680a315e47fd82a3053e3fcc7f180511bae01647fa8d950e4234aa02ccfa50ab6141c284816300b23cea028c0d901b61ddc91d8e72809f0fcc2bc8ffb018a123c2248dd701ba3cf47f340078af23fec7ff8469000e375c06c80dd01b63f9c0288d2b009e15e47fd8469018a1e9c1e9cfc307fe1dda028c3f30af23cf47fd40078af23fec7ff846907e603140578077000e3bac02881a70e0a1c3c3d387d7091e11442248ff51ff243fc283855f09820f4c7fe4007815e02b405380071eca03848ba8d2b1b2a3f9a1ffc9831e75001e03b85791ff63ffc23483ff000e013c1e88d2a87ff0fcc2bc8ffb018a02bc3d3848f08a211247fa8ff907a61d0c7fe8417026a34aa1f9c5791ff602bc1f485891ffa0ffc1f98ff524723fda2c4c5791ff602bc2c4900108020f4c7fa45898af23fec7fb83f5200115ee30c8fe28af30394074856781561352291c777248239ca26ac7770e3e39ca1ebcf3b13063baa078c0f1040e3b5c07883d70a460b249f289e50d8a50bc97492470eb2135419f8127066e054ca52832c8a4b4fd49cf949687af0f5c29889e50676406481740f181e22cd429889e519fe40bc1ebc9e50a62172ca948eec81e34f94283852307ae40bc59a852513ca058c2988ed70d221aac40388050ed21d7c18f84d50682423c86695cb2b5603c4b07431f82a60c7a292d02f0a46279476b860f1dda36d4111820509aa4d7c97483410ea608ec5a045238a7615045a744d58a761504589442f867a0a6c1498095157d0f5e59a89e50a6233fa16ec6a10a010ae67378ce3046a39f20f7d1850ea61f148ed855720fa286205dc4ab23c1021e16e80bb18260ae4509854305ba07bc5bc83d7166e2ba494493190eb60b1c3968feb010e4ca216eca7d0572284c0f78b790592210453e820703de2de416482b914261df43a38d1117ad0ae621782dd183e1aec0f78b790a4629f415c824b108a36d460c82c912510ae62918a7d05ba307c15c8c1309aa30242a9842f0d76159c60c8629041a149440a86c70c5a1f143ae862105da10cc43f4567a28640b2292c6bb0c52083436390cf13b5148e16e8c1f0572304c26a8c090aa60f5c59b81ef16f2088c60c820b29322ba226ac3d7166e15240a984d5063e29f226acbd7085e0b7460f86bb0c561b1c3ae84d5183236d428ac20505e5135621782dd183e1aec5eb862b093f08349da442f85722f2a16ec3d7166e0b7460c8223064716bc11042dd87ae2cdc57482dd0ada2f5c60483dd0c4e2f44a4f8a7c85bb0ae460981ef16f219bc0c941098cfe042419185ea85730ae460482dd0a960f5c59b833703de02ec7a38a7d1ea2306410693b50d760bd460f42b985ba1af45eb82b91832189c36387fb0eba1f8405d94db05da19a48ca85d48573152c1eb943b166d032e163824b1a0d02ee0f78b790176032c60f834515d1032e31b82b881770ae431b81ef09aa407c60f80bb093e07bc26a82c50c5a2de40658c19085e0b1c291442f866a1a1c32381ef2c4a097449a8062819702ec509862d085e1344065800e885f1aec2a188cf01fe530a05dc49f066a135416289990a962764ab68df51646306428a8c1f01761494065c49d0b1210ba05dc0bb019514964cc86391259145637194bf1091127e59b85150a963ae46fa8c19164646143a991db1ede092c683820517ae4654313849e8a2b284c2a1857889ab159c5d885151426135459b8525021a3132292c3350a86191c6048bd709560ec429244d58a8646143ad87b717ea13549db45678a2a284c2a18567183207bc5bc9123058e2c8c2bd864718121af487885898c4e2f5a2b3c5151426150c2b3857b866a15e65fa9599166d159e28a8a130a8626644aa801322460b64343849d0c8e30242558bd7000a46fc2f88525a1fa2ba2291c0252585145619e854b1e8e14545d88eb9193e0efc7388c9a8a2b448c5918eb885730ae43284461849608149a842b985722cdc0f78b79058e2c8c2308c1f068648943be87690a2a302475c8a13028255ba28ac1ef16f2191c3d28f2e88c32c8c16882b9166e07bc5bc89991d72284c23087330ad62ba437586e5036a19e48598c0902823b6a230c0bf0ad2408a15cc33503de2de423082c716461b3c3238bd70a62302415c86bd28562e0a230c3350ca6122c24e8bb117ae15041d882b9193a1ed43dc87a30eba1184043829b040a4d7c574442f8d762f5c2a087fb0f66327215cc6271ea630620f7c2b9166e07bc2178999062f0b5c19c83972b4e11f41a880df1fb907be0f7842e84ab095414b42b98a2a0ae201fc2d7143200fc18b4515885e1454343833915d217f46f68c13290a302228acc1917ae) (ReplayFast.packedGroup 6 0x1d7446945f1a2aa042a25ac4a9189e12d22cdc5ad1f1a082c30292968307166c0c145efa1e255a436382c7040a1dc4a9d82928acb03242b245e38c4e14f43a840ed840a03b205dc6bd01750846b11821087e70cf41f94295a59e0a52141c5410505174eb198ed48b9b18ac85e408d81d202322dec5350f4116ce74a9074864b06d419245af8d7e43822d2c05f194116761f48e708b2f0cec6c242f987d20be22c8d14b121103b619e80ec8b13150c87e458389de425a028c4ef26b900d601a80508af71a5425483430e1a1be43f588270b8a568a20ad3fb1c290c763cd8d9d00e10c5e1a18ba88543476c033425182ce4fd20cfcab5013a067c12889af01922ab4553853d154e0174179875d0d8e18ac8168a1b075e088c6f68a85167a2aaa128c0c9155a0bcc3ad87df0b21067e68a80c9040a081c7738a1b270e25242b28304813b1f0404e805d0e721fec8aa809d04a2291a04ec19f16860274583892304d70b5c19a825d04d60b9c61c426b862e347a0f6c25d0cea55cc20a419f813a2c1c5578baf068a0b841cd8bab29ee1d8c0cf877f2311067e12e83351d6230e410291131fe102765578baf068e02745a1819f0ea647d410281ed0ec21da47b7824b014a160a0f6c19f0ea647d4102809d16862ebc1a3869705c60bf410f8207148e0b5c6af80390511067e5d783470ebe2574021409d975e0d1c34b831d05c6247c02e809d0dae4bb423a80d50d8e4a243a987550ebe476c3be82ff05fa4334ab192252a42067c0f682a104d61e7204ecbaf013a0c3c413882d0eaa1da43c18f09219a48941028f890af502765d789dd013a335c5a1409d8b1247d43a9875f013916464188042813b2ebc557809d11922eaa2c4c583175e2abc1a38205014a092c7b793010ed5160e1038a468af7092c163857a863b0c3c18e8afe8af7341c523431d975e15ec5a18343063a3e3c19e8b852a322e6a2bdc30f15fe14c434286cf06763e3a2bcc769152d15a60aa8db480d301a42dc85b5205a36d4102856703a247d43a991db0ad2196431188772a7515a66da82050b7240b42b381d123ea1d4c8ed800500ce0d822b3c5b5028658944924369a9e62b7a034d5a7072e11f41f882d725220ce42b2960b12aa40b420f80691ece18ec1c98cab1ee20734184810d2a721aca034c56505ae582c9488955205a0e5c20f83af2b4e11f41f88339067e0c5c162891700d20744a7d8369036a0c246da86b3040a54e48fa810d0ea62cf4a8c875f15a2496c5ee4565ab4e0e5c23e92911a7651fc82f8f670c6e0c5c1b444b1a59e08c405244a386fa0b046828d330262333491d8ce888330e6c2284415866a20621cec30707fd0c862da8f81075a110c06080af017e316a033c63704423bec125832100cd095619a82d104a90846108829083a32c6c0e8819904162caa17ac3b30c4e184410592bd1f190b5631a898d127a19420d8c74b1132267420a839d03623b9a0e8cb1b02ce0666078884e8217059c9af40d987ea393a054d2f50971003617a92a70aca003405481d11226076432180c2815355fc251800d01b21d3c582400d81b215940548547018202bc05f810b2afe11dc852847d08320032085c0bf0aca02a42a381d7087e003206cc5650152151c2b3810b0962149c21f85470aca02a42b3810b0962149c95383390d9e19bc37480d90332207c489861905aa3914abf44b18cf212c481f86e88acf151c9598673224d157e0e3883c8abb082c602455b8c821e1a291c54126124d3478f40f98c6a03e226ac3050d7113062a09255097a0ec402144a589da2e7a24ac2e10cc512461d885e288d315a42b5863c801f003c32740c98b6a123c06444398a8a121a0c1c59d0b22003c32940c98306195c25185b50bb236d42629123255203242a590692506565c13640c98b6a36d434386cf087203243114439830616d42ec912302c9060e2da96230d0e11a40c193a70bb212740028639087222142a385a506f2407a0c1c18308d1123ea9e8db483df05040f744699b6a16d4311827f2a39119eab28db482ab05544524451aaae4aa2224c20b040e29ea222c34918e910de3658675065d10d65be8c170392285a1adc1530a92353c37086751646207469895c706b6407c8548652871f0cec1c743cb8796495220cd0bb0e2619e420c44178072063a108c5b50286083c1089625088200b21ffc225000d0fce04a829687af557c6ab43d38d42532a1ccc41f20590c7e002951c8547315c634429f8a920c7a0d6cf6b1a09002e233800a834f152c02040dbab4a1c5206cc56503320b1437440d789d22f9a063c68d035902362cb84a480a3119c22883eb00a101666e98c3880ab0b847179288800f001c7b28e7318fa031c0864051819a30cc046404f8e2e04f2003c007009e34ac87a8e72809f017c0e08e7324121dda003c04f1a56001c7de8e7301561c7a003c007009f038c2bc8656800f001c2bc80a7015e02b40278f651186430c952404f8382148a003c0070af23fec7ff858300a9001e7ff80071fee013c6eb805100ab3d940738fe701c23654695405180ee01542bc8ffb07e620bc02c85791ff611a41f980d71a56038c7f382a3053e3fcc7f180510f561ea43c787970c323fe41cc844919f2157421a84c71e76141c775832702c101461f9857900a23fea06bc05f0382159a02cd00300b2)) (q (ReplayFast.packedGroup 6 0xe5c04e8215041609a47ea8605137509a63e880f1013a082c7728fd5023e0f146c841d99dfa584c26f83a282a336ec2618e08819f054488340bd93e2155432040ad8e96198a04cc057021a02648ee8983025604b403783d10b46009c00980bd01561b348e191bf071a032483b9219198e3c5436b40998e96033c00480991d0e1d0c1f2866723520f8c82380af002e46fc08680ad1a2d069608680ad0305026608680cf001202644f4818309c202b4aaf879b0c62268a0c1d14f156102b603284e119bd026688380cf01324bcc0868cc5070e02b4967826c815b441c08680cf01324bcc056800905760a544d180c9057d02b688392f3021a403c06f91bf002a08b415d4099a20e0434056927d198a0e1c04c86490bc902b608680cf015a516411691072aa20542056d107021a033c00481d9015a351c2d481a505760e1c3e981fb03050766883810d0012557c9678cc5070e13642d240ad8a62441c08680cf001202b40d282bb03f64b640c1c29504d2453c50d40ad8a8e1b3408680cf00123c0403891ab0f360f5c2d380ad002a005c1c69285045e49341aa8803207209a46b48a1c819f25fc0ec81830a8e5314374858f250a033c8848017059a109a374c49d001d16861a8832a8307441c0ec85a1070e060a2d0c1d9249653142c78fec83b307648fc4497846e4b32214cccd046e332a0ecc0c90852076424e937a8853441c1c394c50cc610a400b88ad22160a22214d4c508524ab424b85a08cc708bc0608e2a857f3bf4331811f057e12fc71246639e2a208477e45a380de56d42d146319d1608fc1198cdf1ee639e22d2c94519bd13a60fd92d9052510a624288168773043493e921d031d0e8e08f85a519ed068e09590770026068a1becf5f063b43d415fc2151c5239ac08f8efc835b1af4798410787621fba004c74b0011011633182148013041c02282150cc6441c0048107008a204c969812b259e0546662838704d901160838045063a00240a882bf035a27d45658bbd17de4a242a2820b0eb61cb46af8a6914c643d4044898502e506b608381ad156e2b24313834f841618143c641ad857e273c112910700120afc1dc822d008a041c0a8834f085206b21a7c985069e34cc0988ce8869f017c11f834f1a460e1c2d2434f826604d476983871dd10afe8838009008a041c0a882bf06fa0d3c1c18387074627cc5dd800301120a6c530434f93ea2b2c5de8bef0416000c70c8e6101120bdc53182951cb10afe0048045020e054415f8bef0416239215fc009008a041c0a888e50afe082c14a8ac9044a390c73c81311c3505468ee8983241204ac03795b507a2009c009802925e208b44a88cc7138226cc4fa89f313f2089410583471f3d041e35986770bb6041c8d392cf063a1acc33b800914d235bc2ec8151091e48ccae982a3821a09b2083c31d0d6619ec004810d008a0ce47a382d70cae41dc94880c912aa569c14b84990a9a0afc08382a2808b0024022822d09d208ba022c009008a48449ca42bb998a0e1c318404580120aec1a780452c3e195a15dd10724fa0c7400482bb08530e1c14442bb857623b4014812b19890aee15d84288db3082c1038a548daf332c73581351c811926318822d045e0a54274c0151af110560018215082a39ac7348e630df6399220acf151dfa089471841fd846207f41608f9c863b010c18e955119e24bcc480431d80860194004810d09da337a004c31d067e00243a58bbd15960b8419d86b30d3e2fdc1fd8bef019240645f48549082a2f8218ec74b00122b2c170833b177a0c7435986770d3e29a45fb854107f62fbc06490190bb22fa42a483bb09d22f846b7848b19490fee2a0820b0c4e0edc1fd431d80121d2c021831d00ca010c5de84ed0762337cac98d648aff082c32442f987ce424a09bd449026d00ce4568d0f11d900262f0833b05f21acc46285490a964e1c88b8a6900660b5c06b8009030e09b2004c2d7220e17849c3833b01ae0a24ad390772522152caf981f50726073405188e100124d841a58cd900d203ec2bf85e7094609146a1457f9f32160409a8d8881af49f48e9829a8067178417c86b30d3e29a4462854b0a92445c9c38677006617848e9910921ea176c00b8d6f21ee15fc80a864d19d6035c302820b1fc115fe58883a38c0a082c737403385f217842bf82db074600cc8a6809a87471784462857f220e0dec1c386b3270e152c33b867b06760e8c2ed81e30dae260cae286d88daf261436b820b01ad1b669048f268aff4e1c14483a38226085217cc57f074615fc00b91ab0bc2010c82382f88747010c00b91ab18560efc1d18565234e176a2bfc57f220e178402183e3118a152c3e8833b0f36554401c83d7063a01c447491ab2abe03941be82c1002a3eb40c4822512b6375450f457f8bc2010c36c89270e6a15fa36cc5e100860f8c1df8c2a8daf16944ea8d33044a3bf235cd10706fa0dec69192d3212647a466246738c5a187a1c7c389058208bc96c838e8cdb4b4c84943c5878a286a333c3e307ca00ac77f438985824b641c44663a4fa00f451744b18e960b5c6af84b124fa348a0c2d2cf07c60b5c0c28cf71b06131c6b64649840e2982321d18503a119062a88a028c6322bc6b3823f0472396230acd451e6506b60d68ed28bf70b84a4c8345258a08cc13841db876a076a2fcc6c72036) (q (ReplayFast.packedGroup 6 0x1f428787cf0ee209a476888ca84d3154c4ac425980f201f403d88fd12d207448b28e0c843301e403d91db043223ec4bc8e0d11b508668ed87c500f201f403d850f0a22383c475421380f222d41a9896c82b3281c0ac418b9bb6384c2f68e08801f13e48fc849d0fd2003a0b5cf1f04f10566a8183371e4621ac064807700f61fc479188de81bf037c0ac805701be05640b5800909f213440c583390432084a0c5c07900ee20cc0c5887884331a14323807900ee1e44260885104321ee2109c07900ee211c497818ba06a365a0b5c00909a205ac03b807b0fe2062c3dc875d2512015c41b418b8012134427c84c1108e115449d416b8a8605ac39491550f6649920b5c07900ee365a0acc159111e037c03b807b02d60ccc4738ed10eda049c6b5821282d70564447818b02d6217c06f807900fa01dc3238258831701dc03d86871322062c3a68d6a82b305ac06f807700f60ce40c5876f1da2239c12e82690c8e10dc61d815925023122134c85f00f201f403b825992e6155c3e782198e5e365a0c5c16b10be01e403b872d1b2d05ae0c580df29de19c40b5807505ae40dc10c8f2311cd086612e88a8842703244c842099ad6527c3a4418b911e037c22a899102d6152c19d820900f201ec367821518e24c3462f832711cd05ae06f81d71ece05ac47380df11160b1c0eb833b00ea01e403e807700f6223c103827503161d1433582df0f8a0cac7ce95c702960acc4b9849b29a6144a0b5ced10ed645540b58941111d05ae06f81d71ecd037e0b580df0432084a117c4fd0011086603e8079292a155a109c94d0a7649543dc875d03ab4a24455416b81be261c4b4816b0676084c29c885482d725a480c8953095a0024268807900fa14c428887cf0ee23b440e8816b11621a7ca1e854f0f7d05ae4c588b112a614c400484d100f215643df40df83aa037c34280f10232084c0b58863109a515441b416b80f201dc0e3816b0e521ecc38084bb114d084e03c807711624b9c42a41e98a7e14f442340df83d2217c10980dd82a6152419d807500f201f403b807b12f634c433a8c6118ca30dc24085a10c32037406f86528427084c4c8807d00ee239c768876d0f46250c07888e2842707a4895885e83d307544d086bb00f201dc0f48d7b111e18ac4a141e983aa268435d81d980f201dc6cb8d7b0e4a476c76888e71286189c108899083ab01e403b81d503b207a44738ed10ede1cb42278d9710bd07a619983550a42257c0f4885f02a65384370832d0c321b9a0f4c07900ee4dc46cb41e19da20b8c3b59155286d0766342811903b220dc0f0883b251245cc76841e18d3e50f42a790311099076629f807900ee05c439487b322aa0024268926483ab01e403b89871336215445889370a8a4b9a0d2c54919fd052647d890f001a23f206dc5cb034a35cc07881d928820524a21880703c2036c0ea8a3681b71f1c10b85cb03aa2a6425480db03d22bc439e85c90b8a55a20f4c29f03562d320f0c1d9034a172c0ea8b4e83571d040d590ca83b3172c0d29441042e052451c8b591696189c29e81d916ae0a7c57986bf267d076635e81a50b962d645a5853d0c4e510499f41a58c1e06920eac68f03d2135c37a41a589ba06942eb84ef0d5e201c3d880f10b862adc39b913f236a0b8c23741a5834a13bc35788070eaa05241818f8d1439069627786af101e1e0c40290d9100e1ec40788217029207640d2829f03aa2f3c5618bc117920b8489f846f1b15075607884ef0d5e201c40787830292201486c81d9034a4bfc10b829f067a1abc4078783100e0754998961505be2adc2868ab883ab1aec6d085cb040a171c75885cf058e0b7c37987fd0952387a0d2c217067a36843b487550b96078475683631d9e07541b7862d0a9e07041638ff1034a366c26741e195862c647db935e83b3296c5298a1d2826293a0d5c13f086635f20d2c33d0a9210bc6f982b0830b23cc1974149829203c4314818509c652aa0c2c6bb01e218a4a088f03248905262e58265043501be0378384825b518c00340fb93d62d4c0e48bcc819f0864056c02b0b82096c04f40a3805a23cc12c409f8c3e3b1431140998d8e45c43ae82e305e6081c519406f839a028a022cc4b0d9d007e18480098e96007c004879b25e6195a004c01f00de29a400484d924fa01146af83d1063901be00f89271a2a29a48e9401f803e1acc4938677091e176403794590aca084a037d1070012026400f897f124e1acc33b85d9077629a46b7806f011a4e1c06784c9021a0be47a3818105ae3d9c7cc81ab04760914251406f80de0236095907707cd01be24c85d90aea123c9c3806f011a0b5c91995ba811b03ec25f84c30c2a05247b3831e80df0e1c95180fb097e130c30a401f803e21a40959507011a00ac037408d803e21a4a83812b078e0054037c22d019d007e04c800900de027c05687d11a7651fc117812d003e4b4c10a91cb21260b5c66286b9128a02344888d5b22ce078467b8d33030a0bdc55a401fa20e002404c806f013e02b48238d3b045e1f44258801f070e0b6c0ec837c825b441c9b088ad057502b603786b30cee00cc476842d074a02b4144864d0c39027e095812d005223b4a3f406f813203c4004843104d2260c904812b00de068c83b8027002600a40d2809f045a0f8c20a42698862026400487d10816) (ReplayFast.packedGroup 6 0x3e40ac416f801a22c40b580df113a117439487b30e02229a0b5c0df005220fc0078863001a21540ac869f0325003e06f8029001e20fc03c807702d6003c06f88f5005220fc35d807900ee084447f86271af5003e00786bb02b201e403d816f0a7e1174392872f21b2476c706817915ee05ec0be88de82f7003c0b7821102f505f635d86851a9e0e6c13c869302fa19fc6ba862d0d8e4d5c31388b482fb09740be41798d0a234412e8d4f073609e434981790cfe05f67858d1f0a3a0cfc955862082f335d43169357114105be0bc8029108e084442c8627001e07a403e8077076e117c3c2816f109905e6014800f107605e442687711a3905ee03c807b08ba1c9439791db0fc6383441888d6801f0564342802901be01e403b800f107e23f42a38d4f02d7232c1678ed0801f1aec0ac8029001e0cd410880f9126e25f431388550a8a01f403b82bb100103e62a39018801f1aec0ac802902d620ec0e8854700ea032400788df119a03e4468894b04f105ae03c807b068638343b587e102b200a403a87a510aa03242a3800f10b203e4421816b108d05e601480df00f201ec41d8e0d107d05be269858682b3037c485802910be01e40b7898708ba1c943e2817902b225ca0bcc02910be037c485816f130e11740bc899112861c948ed8ed111ce1cac3d181270052217c03e807700f608442da888f0c5609ec99985cc82f300a442f80df121605bc4c3845d12861cac3d1807d00ee189c1db90d482df05bc4b9800d13421aec06489910052217c03c80771af60764314888e82df037c485802910be01e403b853902f21f3c3978151838a05ba014c07900fa00a40be87450f8a05442ab897282a300a40a8800d134205f435d812702f603244a18f5127ad05f6014817b111e054406f890b00ee032442b899082f705ec14f8029128605ec03e807712e605e429b87cb0f46088c471899082f700a447389430052257c06f802912160544768876f0f9a05e44b9800d13421dac3d991db0d7e01d403c807b0d2a0c642a794030a8251a440a892b0c4e25544c8417980f201f42ab41599f9e257a0a8c029118200a44c38151111e00a40ac88e701be242c14f897303160f744d04159805201e403d930d1286081429e8d770c4e36d44c8415181be00a4485815111ce0d048dd41518052261c0a8853d12850546014807900fa250c315815112e61af469c415181be00a403c815302a20c2c63141518052089c4a1402981be05640268179005205444c5888111620d140d24151805205e40a8817b25ca01e403e853302fa062c44989470c5634e20bdc87d115605ec0d2c2e11db1062e1a2807900fa143c8ff957c82fb01e446388b110ce22842a9862b024905ee455834512f10546175815082f3054419b81792a3223ea0bcc89d005221bc03c807d0aae1f248aa942e82c34c8c243415182c20544014807900f605e40bd8e0d06861da43be836f2a420b240e5888082f701e403d91e3112505e601481d110d601dc03d81cb0592081c325922682c300a443781e111950546777869f18b20584014815102f21b8c03d80791e8a187c03c807b0b76170413c93131e8217b42db8f3882f3513c34f86850c32459c0de851f2ba905460b082a925e256540a8416180521a140b08179039e00a403c807d00f63d0c15e8637040505e60bc817a82c31a7c342807d00ee01ec6f08dc502c24bc48b38e270c2e08020b0c07700fa01ec6f08dc5057a05460da835e8053084c0148dc500ee0cf480c8177000500a60be822b034a084c34280770052030405f944f090611fc1b281b702a205846e58f850c361a0c35082a704f208c4159818a805305f411581a504261a1401481b3036e086434f92f1064a358a10cc1b300ee01ec6938ddd00f601dc0d981611b5a379487f8ddf098e09620dbc213036605f4115833d278606dc9148296836f01dc109807b1bce05f49e18de5045606940db8ddc82a305f49e1822b034a084c03c80771b8e37240db8dc2805318640be93c304560694109807721fe110c014828702c2551415382590566054410c826911f9086697582190fb2462a159c25900ee06dc70584c71b790a9e03b8e011bf636c4263895312c6154c4a6428782fa4f0c11581a5042601e403b8dc71b9206dc1b08dc2836f1b4c12c898b0aa225e20bec1a5042601e403b807b02fa06dc0de8dc51b7e18648b3857082fb069411582132916445c3428dc521ba372c71380270d0615cc03b807d0182122424285bb02fa09e2115c287042601dc001417d82fa08ac6ec4287834a084c14c80ad04460d2a134c6d51315096647c89630686235a109c1a504b2084c078807900f609a449982a711b509a603c807d0d7a155c3e787710f9a3b44a1188d08427096403c807d0426237c134896c8427084c143822084b3096410942b19e160974174832d06ba156a12cc33d06b60f72109c33d00f201f4a8c82590562088c109893711ea24cc28785530f9a20ac97688a084270acc313897d042623fa159c2b301e201f403b83b708be1e8c1e442bb8f463b0a159c07912fa25b42a9812485634b94078807900fa25e44a385570f8a205431382231329096619e951900f201f412c88eb12f209a62ab87cf0ee23b4212cc33d2a324b94078825904321f641348933102a189c4b692c9050f0a1c6da426980f2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2034c20501e601a45518a9123ea1d4c3ae90d9101e032456e870d0e2a073c5754069840a03cc0348afb23ea1d4c3ae90d9101e03245b68da30e2a073c5bd406981e608149af87530eaa43648ed877d00d243341a0824b06e203242da82210c3e4b243169357142901a6102935f0ea643640938087019201a4a0994a11671049e9af875d101e1c5409340f383aa2d74079820117de07a40438db5040a083c56592cf060e5854003902d0476159c9748b1e83d307c410281e9159508262da962504ba00bc4a7888283e308046da8bee83d307545ae804d0a4a2fda079c1e917de298c106821501e607541828fc881e703cc0f48bef14c607545ae82c90c22010c0f8877d06ea0704420946113ea2fa42a594c883e307a45f787551f1a2b2a079c1e917de298c079808683d307545ae8a63059203241918be917ee518435d8783177a18ac38841d584022fbc0648be903e207a40ea8bf715961aec5de8209044e298a104c20117de03240f4800909fa0e641cb41e9810e07a42e58bee83d307a404384e704122fbc2d98db5042708149b74209810e15f406d41d58412010c0ea8bef15960bd45de41d583aa08269df8be9001213442be80f115960b849ed83af040240b45f7420182fa2ef20f8c53d177907a60648be883c3557c7ec41d98d3a047c3af87bb24b651cc26641d5916e0c8c2b28304839f528404341bd89a225fc1838007010e0da411281b789a62b320d9c215008106961cb89112b4d003e007870a8317003c6e04185801e1c3a0b3c167050105f61db820b0c4e0fec334866b0baa4d3414141798c4e2efa0a2d2cf09d1047627681da80f3042c0338079016e01348d88c051ac2051408e804d2362358404390eb15ae36049f986c2823b46c46b0804d093a430c0a2846925be4a7c80e8355023905160ff814482e32ffc66d8b6882df1fb44e4407980f2519c0b78658828b021c18383ff15ad04765f19599165103e607c817a80f3246c08e8b9e80cf05140b88067016e01e4581406782f2019c592817b8c6e15a2033ca7102f205ec03382051b6a01045e28bfb282a10ec601860918061a3435f86ab241a201c407846d0ed21e0c19e939915a5019e0bc91f50ea6476c0be806717f505f68fa875d101e1d4c8ed81790e2a019c5ef417b96ca01e66da820500f247d20bcca7101b505c61ee81710192086a0b8c6a72362358410a830703fe01040b8820b01b631d4ab6417195a60ffc601416f9c6640b20b4d14f15a1042e0b48c07019230040788be509a6042c0b48c070eb61edc25a410b95b205a40858c0682d708943058f910416091a0b4d3ed0416213c5f2416791d23a720accce50e024c1c5494151981a089456d414992ee0bca06ed0910bce420204fcc1d001a303a03dc6272ad101e6150875280ef0cdc0a98b710b6a123c2ca818480eb118496440298d7609f2007c077100e003c03a807b0d224344355860f0052265406484e28053003c0148077100e01ec34886ab0c26434445f82790b7601e4413877d26ae07c43168d7510e237ac52f407b801e01dc40388bf04f2027c6f588a70e2a22c203ac00f00ee201c45f807504f101e603b88070efa1d84007802901ba01e4475889705c222fc8fe886504f101e603b88070ec2003c014807b00f21a44ad5876704761aaa03cc8c71da201ec03c930d040a1dc435f800f1b6a22d445080db15ee0034a6a40dd81ba01e403d8029001e1a2c96a862d00ee1df49ce922481bb037444b41278192074206ec077100e003c03ec4ef21a101de06e812700fa01e43e385570ed21c9c03b89331da2365c468829f108d049e0938db510ea08143a3802900ee01ec1648274824f24ec3a3807700f635ac43a40dd9852003a03ac0751ac1027e00788bf119209e2014c00f0052027c0a688bf04f231fcab386350b7608540fd83df0bb1027e0148807013e05243b4872701ba172c00740dd80f201dc0938d9701ba21620a4c8070f8e003c03c807d0b96155c4b641279da2237a06fc0c90a99027e06f809f0422201c343897b0a6236d410287c70eaa01e403e935f11564d64288409f8b6a044c343897b00f201dc03d86252a3a0eb4093809f0a3a36fa093d51d1b6a09841f38925205903e606490ea81bf201c3b48ed10eaa042c44b4029801e01e403e8127107e00a42be854b019223fc44e88f501f221bc87780df1646243c0a490c325761274ab840f980ee01ec10440df8da200a406488ff11ea189c093883f0a9601e403d90ef03da53fc46540298052059c10588fe8053003c01480db11fd00a600788fd024e20fc03c807b261a232c111886f01e2139c07c865e801f037c0078029024f01e403b854302e21ca43d9886111f103e631588f4801f03e4014800f00ee049c44084bb10cd049e07c800f0192221c014807900ee07140b4872922aa507207cc207059200a403b807b04ea07140938781244d00a6007802900ee01ec41980f9040e50c413a40f98052037c41f800f059220ca007c00f005203e42a1853510a103e603c807d01f21ca439291550f8a155c00781d481f3003c014807900ee054407c8d9710a1054601480df00f201dc6cb883e81f300a403c807702a21e4426c884c801f01e403b816b001e37e46cb400f801e05bc06f890f02d603e44c5845d0e521ecc380896281f33c8c00788eb066a) (ReplayFast.packedGroup 6 0x15c021868501be25ec29880b90306027404740df80ae010c05c8b09137e21843dc809d0a05015e0d8808d00ae01760db805c813b08141058ee70139017605480b9168a01741a28ab080bb02e45a281b1011a01744ef854b27962c2406f95990085037e05c8541170d017602e81c506e205bc3be80ff013902de17082ef0eaa06f2054c08d017202a406f8bb28153010c054809d016e05f45c540a9811a3b9c44c874b040a0ebc26884a9015107b6482939f268506fe3148c208363023411781b0833f154c0cf41bd868a17fa0d8c08d07a606c20dbc2d5011906c605c816f013a06c405c8ab1017201745d293028363189c5c340b980860234040809d017217420cfc4ab0fd50646112805482df020404640df810202da05cc6c5011a02041a7809c811f1f4c4278042811b023404e80b70172172c57f808f03da1ce406f805d10b6010a06fcaa7147e13bc9e4408d8b8602e40bc80c9051a067c0b78db5040a02341b582e10be24d7c3bf87530eba037c3af880f03e216148fe408d817236d4102816f0b8605e40cf86910be25854414808d003e07c45a48585255615a2046c8c9011905be05c828d0b8605e40cf80c900ba36d410287990be2585424388c91b1d03462a19114817305bc0688b9f03222acc04e80b900ba12ac361839b010d06460b7809d149618a455980d1173e01745c48537043905be55980b901a22e7c02e80c9174e14cc0f88a4b0322087205cc0b914962c2c0688b9f1486032400f8ba7168e05bc4f081410392212c0bc8bb482df0a3452140b9961609940688b9f02de03241918ba7176a0a344f08207128205043a987f301724c320b7c0d1173e0274314820d2ad214dc5c440d181a2292c0b7809d0c520834586805d0ff61ecc363875d08e64e4a0b7c28d156627840b780c9174e14fc0688a4b00ba2e24315911d05c250dc52541918c562e220b7c9e101a2292c04e805d0b6103465c4816f01a2152419e8f47161a0274313819081a305bc58582e313c206c4064817b003e2e9c6da8b4701a2072478d41b182de2e244f08b0b05c6017404e86272bfd06464d38b0a82df2e24108809d0c4e0e6c043805d053e27842a2816f1001023e04e808f01b655b410b417f9d76337426d416180121a1416b83390b31053e173819081270cdc03f8093012a0ac40a7814b0ab503f60338637236207a207cc2171372208c564406781fa13bc07c80fd00ce1a24337816103623ae410b8041040a4a6c784416181f203f4033800d02fe06dc0b08f1d216906de033800d01fa05fc78e90b702c105fe07c80fd00ce0034a3293f10a8214d41068a5082c3197c78e94d481fb019c064806714e21a7c033800d29821a8c33b86370c3a4c4c2f5823102c24fcc04380b708e60efc1e690091946450485585e90f5e4f5407e85231581058634f8067001a4fcc3518087159a05fc5f840fd95ca12545f840f98192019e0b080db01f203c403380fd028e12a49bc8ac917ce2d6c69a8f1d13e61b840df406781e203e40b080db036e1a240de8a570d5a201c3aa87b101fa019c0ea86e1037e3c220eac0411e6e26e2033cbc51eb6019a0dfc205008219dc2f5824b0d121ab4403866f251e0cf40df8207146106fe1e190b5236906f60a3873f294d06de3449204836319dc33d8d1f0dbe35d20bcc63706463d4c0bd416182c205ec0b083030645058607c816102f20c0c34f8bd315ca0b845f8834914f23d441ac942f141e45543708bd1180905e634f815997e20564607416182c21a7c351808702fe12a434f86a3010e05e42cd417f8d861b042cd41618d3e1a8c04385ad01f22b34302817f158103e6277869f02c206dc351808703fe0ffc18380f921d64d7459686050d7e178c2c141618d3e058460786a3270e0c8c00f81bc82c31a7c5f584a915be1a8c04392ef07d21b444ba86c30d7a01e434f8adf0d7e07443708589037d051e398801f028d055635e8f96828f0c8c3984103a5a6053207ec323060605ea06fca1b134a29348c98a44811b18243098a4881030864040808d1b69020606f821927620324078800909a2020419180fd028e4f3c08193390b0d051e078959903a1040eacc8a9481fb08649d881b1270e03240788081028e075407e8a89156e287c35f820702c103f6343903d07fd037e0408d030432051c16d86cd020636d48f9863d0442037c07e835102ae0caa07ec2190102040c6da83e72126051c93b91f305b654740aa800501fa0dec86442218432020408941038432040c0a382db016a02fc47b421b81e24ed210cc1470102553419194d1063d02f605e89f10c8a27e20a3c14700122622107c361000a3e020a3c6570732040eab080818b6a16e400f86870bb6176424781f1041e1b3414581470432020410d859112ae040c29389710d3e093c002421b8cae086c2ed4219828e176c107828b0bb2195c36681f1091e16e410c821ba1e6228a10cd14b1971051e0a385db041e0a2c32b85d9003e546a107c1f1003e176ca508361000a086c00f85d903e2083c10c951b091e176c06486870742220c89e83c12a121a7c297821b87b6195a10cc20f0192153480c420f8446176c064801f0bb20c148839477083e195c7dd92c884031a6465441f1ac4608220f4c6510dce30fc37241cf8d264d0c1258672803f15941cb83f1205a107c00f41278612)) (q (ReplayFast.packedGroup 6 0x3cac0f385f502fd01fe1f48f0125e63a1c72b80d91ca501ae1f48e491e56079c03f8cd303ca01ac6bf8cce80ff0fa402f8fe5247213ca026c0a9009a037c085807f13f626d41708345133e27ba03fc10b01c22b4456284df00fd0386085877301bf01f405482d516ce02045b2804d02161aec5b186050bc62d32054c07d01522d8c5b4807d1a6a272a054c0a917fe27ec4118bdc8153037c50081c9015205e40858cd517c502a606f8c0501522ca40708a6f01d60c0c08540eb94022b5c5dc8be281c3037ca058a0100fa18a407082c902e1038610686290d761994605807905da0f643ac80870fda522206fc041040a34d42738f1d136902a617180df040a03848fa87550efa1d4c86c830f015205ec085871d2a4216047bc40df8082037c17180e1940207243ab834115ad037e020855d1402037c0bc810a81bf07240af8be281af0cfc316858a8173366c516409da6721f6a03ec09d00fa02e45008ad7180a2e845e340bda78e01e205cc09d028e085c6218ad313fa2e8c170933d1a6a57fc2758bfb00861e2c02940a9842e2b4c22981231975027604e807d0192502c56b801f14de118c1918c0b0439027600880c9003e01042a6897b106a0c82046ca57136901f6004807d008613440468ac513de0b840408e77076a2f7a046c00900fa010c268808d01022b4c04bc20b03b5023604084a92512453c3ad8ba30f6e3692044c08115a5020e04089fc80ff155434a86bb0a7e071c23c883108b61f6c19f87270eaa507c0b982ef230a04fc13982df15163ca4510407d801213e403e854d26c901f600484f907d201e4268807d00fe020c254816d15a1020e9e78149040e288203fc0f117ba27bc99c919680fb1b4435d80f1017a01f452e85b101022f7a03ecc1502d101b600886ce80af0d1c172876b0ee220243b1882d1a1a046c5ef40539a1211b43148a50800303f410b804100a60814000935f22aa2d444e68b772c2a1aec21c8a3b073632ca029c21700820814000935f0ea62be402980fd16ed014e17283470e3a18fc5ad400181fa00040298041040a178464296148003014c22980010082015cab3863504fe194202bc041040a085c029805714222f54229800114f63ad403693f70e9101b604488ba80af114c02989b10003000410b8a0d1836196431b81e9112a33cc2198677058e03ac23b85eb17de2354125876716620d74375856f0ad6300c60681c92139014e03f82c70ca2085c1a2805700a601b403e919300fe0b1c353863508d6448c606407fa99a01f63bf880900f901b610b8a0d119237ac5c68a0480a7015c1a286910d560d8c7678805101e1d7c3c1836f054a11d41a28853033a034c31787790faa06140c5805305f5015e1a2805700fe0b1c036898080ff015c1a286910de601b62f086a708d64e9c316860700860d143488cbf2585015e304805680bb0b841a286910e7609c4a2b85810dee508202bc2170d221aac403880f0eaa1e0c02b919303a9015e34886ab101e1e0c50281c510a50116a2b8a350ec218b42bc4023876e406a010d26b1d55004605480210d0e1b2c008803d042a09bc0fa90a68023008436486cb0772004436580450536008c343868500ad008e011802100ba038400886870d961a1406b8a870619017602e80210d921b2caaf841700810176036805d021a13bc628406d80421094036405d80421b24365805c808b49f4010402380420044011804500fe109432b407f993200446458021192e025c11d812d18e9011664c80230d0a010c0228c9507f201fa022c0230d0a010c0228c93080a01fe27d8c96808b008434381ea80471a1c342806d093a010c64c83bf192618d42ce4021811a008403f8687077e010c0418044804301b4342880b00da008c04e849d00fe10b40088021012e31cc1228c78813b01fc008809c815300443284023802201b4209807f004658441228c8c804701fc01180a9196e04cc62e40a980da127400886870d0a02a46478051076e160a054c24500fd008e03f80a9002201b4328849d094201fc36486cb004631bc648910d256e44c411c8c86804701fc008806d0ca21284000824518d644c40118c7a8153004409a809d991e091465b408d80da1a14405407f80da1a1403f880b185d01fe34282ab093a3502036c0110cad008e008823d04763092010c04b0d0e4a1a008c0230042004434386850371008e008807f14cd008603f801100861a1c342802308d630c4071892100da32b400b83e3196200841f681a1196d01fe0088687077e01fa041c411080e32b203fc01100861a146a08501008b329c2048cb6804700443388cfd27bd00860218687196a0fac5b04011808a02c403f80210022020c0118f552aba02341c391350252043c6228c23025e3102046c0110106008c03f8f552aba1a1c8e5814d0119025e343868519ea082c2778bf080bb49f40c74045808a017404e404581521a1461a80b906121b2434386cb071606d40228103012d02e61c381cd008902a6591808d0d0a0c2202ec2db01ce038c0558685061a017438f8cfa813b19c4aac8c76811f02fc05788f680bb017462a408d8d0e1a1410a8444808b1b24365810d008901766368c2680af0d246234043811a06c4342805d1be2015c8c2875b0f6e02a402182e30ea61d7c047804310c226ba047c695068e45b202bc08d00ba) (q (ReplayFast.packedGroup 6 0x332a06dc15f00af02045af80db00ae2d6a06dc04b28821a9c06d8b4b29c61b7202bc6a71b6a08141858a9b00ae22645a583af29c615040fb405780ae03ca06dc60101b637ac079415f96b605f45a54011802245420a3c0110f2504d600890ee806f004401b411980220462090c011024104be0088646825b0044947412980220dda08ec0111be1046e008856c8223004475c410f80220de2085c0112a11041e008910481d7004476540e1802217f206fc0111e210366008903c81a700444bd40cb8022467205ec0111c3902e60089126816f004488d40a980221a0a046d3c11591022638a9161035501765728c0f17e211e45074057a59e0ffa025c05d0b6a1a9c6da808900960f040b28efb005e57bc51591a7003e09fc1838056811340b402e405780ae059a02ec07d0086017435383bf09d60ed418588ee80fb010c27b80fd00ca201c3aa933925122a32032cd0d1c95017654385cb008601f40328041040a02242788adb00ba5852044c041040a172c6c38041040a3c744dc40838b96464456d406580fa172c0328043028e304486988070f62020a032c07d0b961a9c184936b1a1a201486c86a700860efc282907900ca106a041cbd527f2041c021407d802253bc00883390b96051c02186cf0c8e069c007820500fa1a2c041945b13cd020e00883390d9e069c102804309d6361a03eca1117aa13ac248406580220cec16b885d251e003a02ec6130085015e021860b0086184c0434045802216d42478db5234e54741f380450ada044421f902d0b6a123c1e08179000a0134a6e8f34809b16d4262902d2c46582c32b9051083e108414e4045aa3a05e41b08004806300c47bb400f808a0204026800f16ca003c02680570086019454e8045060a05ac4598b66809b0114004805709fa004402b8045009a002403e84d1008615041d884bd01061ee438d94ef00ae010c02e90268107081c97b407d808a00242688ab9176e0b8408f92b10e2e01f409d406180c2010a03ec05700f30194021405780ae011403c84f9220e01e402284f900120c1203cc04501060024268807d07d201e435d808915a22b142aa88250e0206fc31687b1063628843ed833f0b150226041807d07d201e4044817d176d022617080890aaa0fec5e140898d2e03c4022800909a2047c1e5408387d201e40078b5716c6515454e407d87d201e4007804516ca2f7c00484f917f65154569407b84ba42347b48b2f058a16fa029c6bb2605003e0078053008a020404480b717bd003e03d8045001e083403e84f9023a010a03ec053001e18a4106804d0a961aec03e82f30eba5354363407d80fa4ee203dc00f00a61aec314820d0435003e03d800f00f62f7402b807b17f6082c03d8198801f014c00781f9158901ee03d8a5d00a601ec05b8a2080f70114503804c80ab0d0c2f7400f84920d140788967229e4a243a9875500aa43643be935725da0dbc1b882af033a11d4069800e80bb288408f8a5c80af0204022c04500a703f4085404580f6014c02282652a962b4c02e8b2500ae3efc601405780f6014c041804504ca552c02e8ad3164a0b945b283452ace092c02b831480bb00440418053009a01ec02282652a962d9456983452ada02e2022c01100a601ec041804d00ba3ae40228b6515a62fec1a280a8808b011402e8083009a088c2da92c9268a0c1c20c8a8b051e2c9c003404580ba011404640b997f602a63778bde811b014c03d808316ca2a7420c8fbf16cd0176029954b14d501161a1807b0d1601340229237269e1bcc10280ca808b020c368830f06c2011402e860900f50176008805300f6020c0268a6d18062b5475c825117fa0c1c02e823b113501161a182e300a601ecab3824b2a164d443b482050efa36d49128ad304660112029c01100f6013406d8eb92ada02e4008808d00f6170c041804d01b63ae4029868b2bf208348f8860d03da010c6f58b66811b004403d8083009a036c2a5956d15162bd49e493b909a201f2041c07b0b96020c6da801f2a65020e008804d010653bc543807a810701ec5438083164a25bc135408397f601ec0a3810b029a139c1c0407b81063014105808d00f62ffca608bc70106301431384e50cc101ee008807b1d720132046d4c100f22f1c0418c050c4e204456b407b95ae020c6028a6f041a53045e3862726be1d7405e8083180a29bc106935f0eb21e8c3f6807b17fe53045e386270766123478f84590a16021a03dca6f011a2ca40418c05041a530403d8bc6812f0044ab6408d802255b40264083aa960134111954b009a2ca400f817916d24b246da8461021501f61a287530eaa43643be8d2f25d901ae1da8042809b01f4026808309ea01aa03ec21700d701ac021804d011a01f426a408d80d601e403e8b6914021dcc56b407f8022353a035c09700d60fa403e808d16d2129480e81c500fd023627b91910119025e035804d14020d3427b86ad100e1ec494e866b09720ed4041c0c913f901ae04b808300d6025c4f784e100fa01341f480a91b2627fc1e6860300ca082c0f08d70815301ac3a54097821a01ac02683e900ca13b466f8039235601c47808d471c7e004c05595f480d701f4268806b0152071404b808116c902a62688097010501fe99c8717281101ae032801100fa043403586b109a20fa409e87170eaa0bbc16f807f1992) (ReplayFast.packedGroup 6 0x360a08f188003000400640fb800203ea04cc001013105360008434810f0004043414580020d220a1c001170104b600089748247000460541218002402a08dc0011f1504660008f50822f0004a06411380022c82087c00117d504260008afc820700045b7410180022b0207cc00114b1035e0008bbe81a700045a940cf80022f3205dc00113d502de0008a08815b00044d440a9800229d2050c001147902260008a808107000456f407f80022df203ec00117b501be0008b3a80d300045fc40658002305a02ec001162d01660008a3280a30004513404d80022742025c0011389011e0008a16808b00045324041800227da019d403001d001619c806d25220d441c6806f21820952000c001019202ea000c00100660cf4002804125220b5c08c814d020602b40678c39012a011c12b8597039a0692020c04d01a60ef4020800f008a012c2a980510c1232cc2fd8ae280a301040078045009a012c1de800501fa369c98d404d80660444000404b800a034c1de8c0d03a23efc56d4045806601041de80fd00022f540888c111622003c29b80fd077a2ddc5f981cb0fb9010600080a9006700cc07e80d3077a010464289e280830104019800501a60ef4022804b16620b8c1a38ed9150e2dca025c04521ca0102022c033000a034c1de8a8f1dfa2b8c3049236808300cc07e800501a60ef453d83cf14ed00ce000811300fe0002002c0fd000a00041119540803f07ec11682c12799001600280d30d4e007c5438215060e00cc1188fb48067001400f8a870d4e0004183821501a600cc340867b01d63ed2019c33706523da41978b2f058a054c2df401f800a2a1c0008019000a5534a68801f04be551c0d48845127a0b1c35383bd066e03840698f13060e24fc85893471a32046c407805d18861e0c75a862b00b25334512401f800a5534a689547127a000419b80e101a60ef43538329065a0854183867f02a6001c30f86230ba615dc0a8864d0142039c1d440058096000419b80d3077a1a9c12e81450222001416882d705b23da4183829f0cfe001c007903b028635d42e981511c6643fc316864d02960224213832d09a20cfc86d8bf2800b097475883f3053e033a000c041040a00048f788be80030004b11800504120104069801f00d1000607e80d3077a00045f78ac90c12114a000c3bd00fa0014000833901a63c4c022812f0082033c01e804d09a200ca026c213008101160028001077a1a9c0288da900ca020c4068555171e1bbc3ef80d68003000407c40058366010402287952c460c847c0843f0b6a034c1f381790d4e012c35285d9000a21ec10780b70a3204a4087804c808b040435383070b6a012c02085d907ce093402291428203588c0258a69011e54741a8800481a70ef4069807d1bd60404069821501a60ef408080fd0d4e0144032880f0f06053402095670c6a048c0fd896b0bee19e408b81750ac6369c8bf80588203034cab381010c6a01b49548465008215240914101850a0cf402040d38b763b9cab3848f083248ca03fc17900fd02ee078946481530cf4096409f8232003a049cead16a901fe6da9623041e01de03b954a80bb003c35e8ae680b303c45508eaf16a239ec51d403f8762010a014c4f90011003602c8029141e150c01f800d02e100fe01f805982b20036006805d1ea1003600680590152003a02cc059141e14e40068c1d00ba29e457286bb0439016602e8059005300a40bf405d80522dd44c9826a8053024c53c800d013e003c03f8a0f06d600a48278f5102aa51ea014c093001a01740148c1c8127024c03f8a0f001a027c60e8c0f217e2594572409380ba003460e816704ba01fc507809f001e05941cd882726ea1c8c05d8ae480ff017419b800d013e30745f88d210d2a01fc8bb882d0f0603848bf8c0e80ff00340b38c1c80bb003404f836b183a2ccc8098bf11a421a540809176801b01fc5078ae500ba003401f81ad001d01fe03f8093166501fe368812105c601fc007921f181d02a603f80a92056027c5ba8c1d0d76264c069826b1ea1034e9818ae48153027c5ba854701a5027e60e810902ce01fc1b5904f181e0dc43bd90d9296501fe0b180a900fe027c0b68093183901fe0b7807f02122dd20b7c07f02e62dd203fc07f06d605fa03fc07f00b105b60bd8b3280ff058c054405982da303a01fc6c5007e05bc2a3807f1ea100fe007803f16662f4c7a880ad066a09740ae820505e61d6c3db85bd08ae016471e403f941e46140a0844b0ea62dd48ed803f1ea105fe08e8b74824330742be809f00ce0444187812082f73d445e9853d066255a20b9c167181e06ec5f8416f966656645f8416d8a763d440b68c1d02de024c0b8d0f9166505be29d8a791ea22f4c2af8a0e82db05bc35d8f5117a615f4028816d0a7615f40288f5102e2283c35d8549107205a45ba41718d76509a0b7c55517e105b6007816b895614ec2b04169867601b20b3c34515c9059619a81630eaa14540ae402994f20cc404b8a0f00522f4a084c547021201fc53c833105924fd4572410996660dac75191bb14f204443d28a0e81533cbc0964093866e024c096800e8127024c0548a788127264c0e1809304ee021c14a839d15c902a65e985370d7a141c19b862b17e212b4572869d0c6e025c1bf810900ce02a42d587e682bf09b41228241235e)))) (q (q (ReplayFast.packedGroup 6 0x209c12595670e46050c0434041840a01340b180fd024e008c36280c9205a0ebc17182ed0eb61edc3cf804080af049c0698627000203240818ce500ad0136093800d011e01d4026408f81fa1b140478db50002189c03e80bb0222033c06b85550121023e07e8205011e02ec0238627000216d420c9351039e021a047c00d00eb058409a400d824e008c006805d0c4e000481683af01fa01bc02e8627000203240e885530d8a065c089844728e9003607e800d00fa189c000902d075e2cf2006c889001a189c00081ef019201d405b400d81a6033c1a18111001a02ea025c08f009502461718154811f008c089806f021207440e48cd48083043c089804100d236ac06d4085820a05e203bc4b72426190a02dc05b030a06746a8405b83523552029c0531a96064483940538086063c6a64023804607c4029833504ba124c5c1832d0c7201dc02d81b702ad016e5c1863925420e4c399805b1fd501de31c825d066a0a4c14c82d900da05b48df801722b1016e12e908d05d20cd4196849301560244aeb816f11e500be07e86bb025d00b63c19460804f009c0bc402581fa00940168627000216d402d80190a96058414684510bb617640478087018a00bc7c0825b1f7608b432b888d061a001c1cf80dc805b034c03e8077003201741a181610956152c0678141010e3b9c10281ed0d2a035a012c54b02c21af42988815003203f4255802500fe042408182e32ad202143f28205035a1a4c053402582c2152c35e853100b600b407e81250032009405881d1032e05aa058c6bd06221adc1028db50359009629886bd0d8e1e0c366802506de01bc16485ef011100b629881610d7a1b1c3c1881523b6006402e80d3005a0542053cee7010d00b6298956905c61b34a85922500aa099c07c40258a621be401286bd0a62205486c86f90cba00b202dc0fd00b501d608186270c56000405480751b69016e2a5811702c100b6298805b005a1b6a03bc54b02c2003c00080fd00ee189c067805d01a601f40d68ef126a20d0c3a9824b21b2559c783808680ef003c0b0853101fa0484000880100ee1fb421995ef1392021a03bc54b01fa003c0908531102a1f1403b806f0fee074203bc531134e000200cc05301fa006403b800e810b1af440d87cd0109020e2419158801f000402985c30232003c35e8535010603e41db81450bf102162d5865b08f5020e314800f0d7a14d424f402d8866094a007c153001d0066af48018801f03f40b0800f010a029c05880b3016a0064041811d0a2d003e04b816101fa00b40078171010605cc2448f86805b0cdc12f832f065a19fcb0e400f82c2031c19b814f001e063448688f3005a0cbc0198c810595003e00792a30105003e0768161066e003c07380e901560cdc1b3832d0c321952007c0c3056a06bcae8800e81db07340e940c782ca05bc0b9405381fa04440ba833701ea04fc0768053019e154c011839b09262e0c04384330c5a031c9a9850e80a7088c0008627033e008c07686bb170618b402987f3102903b6076817582a60cdc07ac02304ba0cb2076c0650446000419b86bd0a66097403e86270046347c5c1832d05be18e431d814b01da1ada051c1b5210901260b08153066e020c019800f010a19f41d580a301ea01242ee408382a605840ba405380ca014c041401189060042072c11b21f101ce74e817f1d2246a47498185033a334c74b80e500e505fe0c1817f1d2e411c74941b7915a45620dad0890a123d2a0d9c11b276906c608d85f8835b082c00041ab8c0a2b220d4c1912115069e28082dd0d69069623b9158822f045c032855100d1067e2998537019d0046008915880870fac021419d87ea010a0c8c3f70085063e20180428317103c021418587fa010a0c1c401008505fe1f7804282f7102402141798a0e12ca007c529001d05d6295800e82e714b40074171887e003a0abc157001d05be220800e82db147400741678a36003a0a9c153001d0596257800e82c31524007415d82c2049a0acc3330b4100ae040802a811f02d4047400b87d6002a09bcf4f026d0556269857a819b14d4652400b819a002a0a8c0fd00f902b605681c9014105360a681a10011053697984251311050e10080d6825b3d2402e412383c610342148243201903ee0e896132ad100ae0158015078d01ee10a81e305723404031cccb047a3962011c25d00c6049c01195670522021c000830300f6189c069807d0322040203dc02305220004031833f024e01ec105812280f7018c093825d2ace021c0118291066a0a4c16380f1067e054400080f10c0a240a011c06306060974031833f03e2049c10281232ace021c19a80010b5a008c31380cf00fa1a4c07d829f001e067c16f807a81f7034c07d82c30175048e35d8665024601fc3ab829f0299008eab38087000216b410280f10046050c80d4023aace021c00085ad040a03c4093812d0046034a096d567010e1a4c2d6820501e2205480d93730d8e2e7486c812d0c5a3c1c6ba800f0cfe0a7c1b98f9a82a343c4069412f82fa01f2031c063025e025c19a907b272e1f0c32b412f80c6097449a406380c602fc0da8d7d066a04bc04b80c9088622b40ae406382a20cd404b907b024e018a0a8c0c9066a0d740a890ad0e650546033958480c70cd409780970192018c969815c82831a4c78385af104d) (ReplayFast.packedGroup 6 0x2402086b1008a077405e4017802e00040208387002200a4002810d01020b5c03d4017800a0a8a008c001002200240ae84fc802300040408011002e00fc36c40178002004410a8005021a002400a818302f6332c0d08e68802b0854002810d1cdd00460008215000a0434004800d002a3c848cf8e6f00220014086804d048a08a472e4015800a04347314011800a0434665400d8002001400484d11dfa3cb478a4005823a000400280410102016410a800905aa05a404f864f034219449c3804f06f60b4c9b08177034a1874101867f2b890016000804101020164002833b006e0b1c1c3837b05b6483c04f8011072618e40a5832d02b2092c16f921f2c261ffc0be800d14e5004604f801100ba0742008c001002e0cec020803700da0b6c1c3808100b2085400881870136005469481a3024500460008041006e027c0088017070e009c0408059042a03f4002802b00350046000800900821ac4008402b800201040408059042a0cec00486b10056042c6d98d291e4e048a00dc00100120104358801b00f210ac1cf8147230e0ea200bc001001200dc04f82db004e001493e90f51e42442400b80831ad100de32b80278002020402c8215001206843268289013e49bc2f98037074e009c3194059800202041cb95a7029a0b5c021866d132e09b2021c00105ae0e5c0a68df701490016002809f0002010c04086d9001213442c68ce08087000404080fd00b22b0a002c001010203f400484d1072e569c05c82d7091611f40b08e51008608141058d5f1b322c5404a80048087000400484d119c21ee43ae935f15760334561404180d60004020810d00d23a4c0048025008600a403280fd022a131c74d8c81131e3924077842323a60fc402d8d011cbd01ae0008009004a01040868043005201ac00380650952134407884b70f721c6c710813b1eae04ac11a833907ce397a035c025071d01a60008009004a01040868043083a334c74e8245047a3a0c96c800680cb0004020810d01020fc410a857f1cbd010e0329551034201c48d58e911d2e02bc00b804307c23a4a032c07919a5018e587817d163901869298a9480bb000477b800880b7000488786b480830004020833b00b601740eb947680bb000404086ed072208543cd80791a35016e000808100820efc45980fd0676081402d844900c60e2c1c8920f0f360adc16d809f00c201742a980e12c25018604583d500c1018e00080410012075c27e405d80f2354a02dc6ed020e357a020c001067600a4078800107e222cc0408389042a010407983ff011a06ac7e4404180020fc404080411dfa213a02cc6bb15762af40df8a1c80af4564051405580be3b240af82431cb901463668046809f0ae4026c49700c5012e1c381dd25ba09b2023c001001204a406c93b126ca40641c184fd021a011c02581d1038e391a025c137021a09b4025804d1d9209141208cca809b4b3c10a83e703e621ec44c404b84da07ec7468cd11d0a39fc12183131cba38d41f391ad02b5011e078804700024a243ad87b70ea61d7c170810d00121ac426888cf096e129c25489c104da087c05e80eb05fa0d5c1a389f8808f26ac4db8ce5136500668d48018808b032c694401980b6353402d801921050106000869d023e0b8400484d125621c5c3b081390e0e0bfa017d339009d00964598000804735247e0823f208100660c5907e801f0204000400da0b60bc2000c0fd0002003c00c812101e2008c093800c801f0434007400d801a0262007c00101e2003427f82ab18a64cda000c023024e03f400680c900020514012800f025e1aec0d94025804a047401140258192008c093814501fa048400681b280470034017802301e24452011c0c9004600bc07e800d004a1d643a9875d0fda43648ed804700821aec0228711001e0172023c0c900021afc38886c7023604440a880f9041a0c5c2ea4025a30a03240228025001e04d402c80c927560002022c11b005e003488a404180de034400780468047008c2a080d28047010407e807f0d760034363875d019200040118ef102110106011810901fa01fc35d800d01e21b1c3ae80411de20002020c023001a03f403f86bb01e21b1c3ae84670211008e07e807f0d7600bc006802301b612a402080c901e20db4081404181421aec0068001001e08340d8402f805e0134069402f81fa00bc0128041001a011419e811101e2012c026c3af076e40b4000404b824201f402a805c808b00bc0128041075e0034022902d000201ac1db804b004a01046f5812d010d012e00680f101f5010619b8040808b03f400c81210e3100be1d780fd001a046c025802f009a011402882072769014635d866500a2011c2698c82808b03f404480ad19aa0112017c04b01920514000811b001a00bc9da40518d7601a2026c0fd00ca1aec05b80a9001a16c47ed8001040a177a025c0fd0046048408d800d00961fec3d9804d0e02044a026c00d01c9012e011800d01ca03f4090811b001a07443fd80c922aa507400040419e8e003a006c00d02320324020862b015201149e780508083003408c80c9019e035c9e78100801b03f40938023001a010402e86270002032403a804a8083013407e86c100ae01046da80010c4e01f4105808e8083015c02680fd0d82081402080010c4e01f4047c34305c60bb407f93510ea6)) (q (ReplayFast.packedGroup 5 0x1a6c11283ff0e764b64967801f068201843de40238012008c26881cb0e02213c01787b9047e00b2011cacf00ce064a010c6bb0aaa154c00680f302c2007438c8ab70c5604d450f401d844a0d140118006801700a401580fd00120684005927d1e42058c001803100421e6c0718007083a193c0258265026a05841cf801d1f2a08dc7e280351b9d00c60ca80088057003c93e803d042a49dc19e86f08053003c014402385824b649678022805300940018029021a392402380410c0a3a7200ccadb266a2f9a001c0250012000c086803700e5000e2a58009006e03f400c81a11e0200e40388f211efe23a445e8189007e0cdc7d4844d000600c200cc097001200dc07e80190b26167c01d802b008a01e48648f7d19da4d8426392491a9900ae07e802b001200dc6a4906502f641c201dc0090b3e010c86440198076002401b81a7003100ee0058009006e014c0d383e50116198c06080bf117a00ec1404043801200dcac940038006010c56140038006024a000c1d90001013645b80008097000c7d1404780061aa2022c00308e1010e0018eac8083000c5b5403f8006537201dc00301bd00de27c80008067000c5b6402b80060d82014c00303bd009e0018aa28037000c54f401780062a9200ac00316f500460018a82801b000c06d400b801600346a8400b8002002c45b8e9700764ef49b0810d221203dc0578c8100ae00ca005c001001613e44748e96801b000c00a8f7b001a077c21e80170022411200bc0030002457467f81811d2d00360068e96802b017c61e92091d2d004602f9407047e4b747e3400d8002002c27c88e900f23542005d0871d2e482478281310266354490e8f7a8013441c0004005860a000e0028001040a000c0408043001900160008003002200a407882630011000e000800b00360b5c0408041002e3d3493b837b070e0044004841d034249f4002810d004e15fc0018e611cd2396473280151c82066c15685e7072a1d92005c00100360b5c04080171e9a49dc0088009083a068493e8029000a0434b0980031cd2396473280150bce002a013c00100360b5c0408149279e3bf200dc0010012065400bc017127a00040158041000a004401480510036129c078800909a2009c03b402b8002010400280110052014400d868103f607f419783a7010a059c02340278002009c0208005002200a4028810d00121344380802b0f720e3438d875d0382012c09e8ec904860bca013c00100820014008802900a2006c34084a703f600ac1948081004d00ae002810d235e0154764815f19a1009e0008011005203c400484d1096e1ee406a8062803700040088029000a) (q (ReplayFast.packedGroup 3 0x7c86c87bb000e132c2f68d9f002d006600180290016000400a800901e2134404e8958802b002407884d1003600540cc820b001e006200ac0f3158e007400a4001800603c400580290002008400d802301e60074563402381e2153c00484d10ab2453c0cc9599040e082c0e88a230092006200dc00d0066006cacc83ff003e0742010c021002b2fb40798015158d0086078914f009a2b82000c00b0052008400180f100460034000801781fa005a000c00909a2000200ac1ff07fd0006170869d0952047c92a92b10f5e1d840008301044a0052011c00301e2008c0e5804d000603c4015914f01e500ae170800b0052) (ReplayFast.packedGroup 1 0x14007800102564b4c009802528ba42ba000c0250052000c00580f10002005400c800d2062002426880270d32566492a80110f5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33556 : (runProg 6 (evenMask 217) (s33556,get4 s33556 0) p33556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h42 h64 h76 h84 h90 h91 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u12 Z456 12) 26) 42)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33556 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R (R Z7595 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,Z5822,Z1830,Z1830⟩,⟨Z2668,Z7006,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4227,(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,Z5312,Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z6419,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7112 u10 10),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4448,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5523 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6777 u116 116),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z691,Z4654,Z691,Z691⟩,⟨Z1643,(R Z5655 u102 102),Z1643,Z1643⟩,⟨Z2461,(R Z6876 u116 116),Z2461,Z2461⟩,⟨Z3617,Z7457,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7623,(R u65 Z28 65)⟩,⟨(R u20 Z921 20),(R Z5214 u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1857,Z5923,Z1857,Z1857⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7043 u10 10) u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4327 u91 91) u102 102),(R Z7789 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5437 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),Z6602,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3046 121),(R Z7138 u10 10),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z509,Z4490,Z509,Z509⟩,⟨Z1481,(R Z5557 u107 107),Z1481,Z1481⟩,⟨Z2334,Z6801,Z2334,Z2334⟩,⟨Z3447,Z7279,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),Z4731,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),(R Z6895 u10 10),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3674,Z7494,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R Z5249 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u117 Z1914 117),(R Z6102 u10 10),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2859 120),(R Z7068 u10 10),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4363 u91 91),(R Z7838 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5462 u91 91) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,⟨(R u62 Z3181 62),(R Z7160 u10 10),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,(R Z4535 u102 102),Z609,Z609⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6833,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3522,Z7336,Z3522,Z3522⟩⟩,⟨⟨Z758,(R Z4970 u107 107),Z758,Z758⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5724 u102 102) u107 107),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3722,(R Z7522 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4116,(R Z7721 u116 116),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u117 Z1067 117),(R Z5279 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,Z6246,Z1950,Z1950⟩,⟨(R u57 Z2942 57),(R Z7086 u10 10),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4400,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5493 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u12 Z2251 12),(R Z6745 u10 10),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3256,Z7206,Z3256,Z3256⟩⟩,⟨⟨Z651,(R Z4618 u107 107),Z651,Z651⟩,⟨(R Z1601 u91 91),(R Z5624 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2427,Z6857,Z2427,Z2427⟩,⟨Z3574,(R Z7409 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z808,Z5000,Z808,Z808⟩,⟨Z1814,(R Z5791 u107 107),Z1814,Z1814⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,⟨Z3763,(R Z7564 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7605,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),Z5040,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,Z5830,Z1834,Z1834⟩,⟨(R u20 Z2675 20),Z7019,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z267,Z4232,(R Z7760 u28 28),Z267⟩,⟨Z1110,(R (R Z5422 u91 91) u107 107),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z6447,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7122 u10 10),Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4462,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5527,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2310,Z6784,Z2310,Z2310⟩,⟨Z3385,(R (R Z7255 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z699,Z4670,Z699,Z699⟩,⟨(R Z1654 u128 128),(R Z5661 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2477 u64 64),(R Z6881 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3635,(R Z7472 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7630 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5221 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1866,Z5998,Z1866,Z1866⟩,⟨(R u62 Z2790 62),(R Z7049 u10 10),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4336 u91 91) u107 107),(R Z7801 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5445 u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6615,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7143 u10 10) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4506,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1495 u125 125),Z5564,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,Z7283,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5692,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2506 u128 128),(R (R Z6899 u10 10) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3690,Z7498,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u102 102),Z7699,(R u65 Z70 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5253,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1928,(R Z6122 u10 10),Z1928,Z1928⟩,⟨(R u117 Z2866 117),(R (R Z7072 u10 10) u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4368 u91 91),(R Z7852 u116 116),(R u7 Z336 7)⟩,⟨(R u20 Z1193 20),(R (R Z5475 u91 91) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2209,(R Z6733 u10 10),Z2209,Z2209⟩,⟨(R u126 Z3205 126),(R (R Z7165 u10 10) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,(R Z4552 u102 102),Z625,Z625⟩,⟨Z1574,Z5597,Z1574,Z1574⟩,⟨(R u126 Z2384 126),(R Z6839 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,(R Z7356 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z774,Z4979,Z774,Z774⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5731 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2570,Z6931,Z2570,Z2570⟩,⟨Z3737,(R (R Z7529 u28 28) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4196 u91 91),(R Z7735 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z5285,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6299,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z7090 u10 10),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1280 121),(R Z5501 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6751,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7216,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4623,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R Z1605 u91 91),Z5630,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,⟨Z3591,Z7417,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z5007 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5797 u107 107),Z1818,Z1818⟩,⟨Z2626,Z6983,Z2626,Z2626⟩,⟨Z3776,Z7581,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7613,(R u65 Z20 65)⟩,⟨Z909,Z5046,Z909,Z909⟩,⟨Z1838,Z5842,Z1838,Z1838⟩,⟨(R u20 Z2682 20),Z7026,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z285,Z4248,(R (R Z7766 u28 28) u116 116),Z285⟩,⟨Z1119,(R Z5426 u91 91),Z1119,Z1119⟩,⟨(R Z2053 u56 56),(R Z6526 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),(R (R Z7129 u10 10) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4470 u102 102),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1459,(R Z5534 u102 102),Z1459,Z1459⟩,⟨Z2320,Z6789,Z2320,Z2320⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩,⟨⟨Z703,Z4687,Z703,Z703⟩,⟨(R Z1658 u128 128),(R Z5674 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2484,(R Z6887 u10 10),Z2484,Z2484⟩,⟨Z3647,(R Z7477 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3955,(R Z7646 u28 28),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z5229,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1870 u116 116),(R Z6022 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7055 u10 10),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4343 u91 91),(R Z7810 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5449 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6646 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,(R Z7148 u10 10),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4520 u102 102) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1499 u125 125),Z5572,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,Z6813,Z2348,Z2348⟩,⟨Z3500,Z7289,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4955 u91 91) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u42 Z1723 42),Z5700,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2530 u53 53),Z6908,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3708,Z7506,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,Z7706,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5260 u102 102),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,(R Z6154 u10 10),Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7076 u10 10),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4379 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1212 120),(R Z5481 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,(R Z6737 u10 10),Z2242,Z2242⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩,⟨⟨Z632,(R Z4594 u107 107),Z632,Z632⟩,⟨Z1581,(R Z5602 u102 102),Z1581,Z1581⟩,⟨Z2402,(R Z6843 u28 28),Z2402,Z2402⟩,⟨Z3546,Z7364,Z3546,Z3546⟩⟩,⟨⟨Z794,Z4989,Z794,Z794⟩,⟨Z1779,(R Z5738 u102 102),Z1779,Z1779⟩,⟨(R Z2581 u58 58),Z6950,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3752,Z7534,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4207,(R (R Z7739 u28 28) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z7096 u10 10),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4424,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5510 u102 102),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2259,Z6757,Z2259,Z2259⟩,⟨Z3326,Z7224,Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z4631,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5637,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R Z6867 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3596,Z7438,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z827 1),(R Z5022 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R Z5805 u107 107),Z1822,Z1822⟩,⟨Z2657,(R Z6993 u28 28),Z2657,Z2657⟩,⟨Z3783,(R Z7586 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,Z7618,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5209 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1849,Z5855,Z1849,Z1849⟩,⟨(R u117 Z2761 117),(R Z7039 u10 10),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4316 u91 91),(R Z7780 u116 116),(R Z295 u102 102)⟩,⟨(R Z1127 u118 118),(R (R Z5432 u91 91) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2062 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3032 57),(R (R Z7133 u10 10) u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4483,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1471 u30 30),(R Z5541 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2326,Z6795,Z2326,Z2326⟩,⟨Z3437,Z7273,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z710 7),Z4704,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,(R (R Z6891 u10 10) u28 28),Z2491,Z2491⟩,⟨Z3665,(R Z7484 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u91 91),Z7667,(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R Z5238 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1895 u53 53),Z6051,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7059 u10 10),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4350 u91 91),Z7827,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5456 u91 91) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),(R Z6713 u10 10),(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7155 u10 10),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R Z4528 u102 102),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R u126 Z1541 126),Z5580,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),Z6823,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3508,Z7320,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z748 71),(R Z4960 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R (R Z5718 u102 102) u107 107),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6913,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,Z7515,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4099,(R Z7716 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z5266 u102 102),Z1054,Z1054⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨(R u57 Z2938 57),(R Z7082 u10 10),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4388 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),(R Z5487 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6741 u10 10),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R Z3234 u64 64),(R Z7200 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z644,(R Z4602 u107 107),Z644,Z644⟩,⟨Z1589,(R Z5618 u107 107),Z1589,Z1589⟩,⟨Z2413,Z6851,Z2413,Z2413⟩,⟨Z3568,(R Z7386 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z804,Z4994,Z804,Z804⟩,⟨Z1790,(R Z5746 u102 102),Z1790,Z1790⟩,⟨(R (R Z2607 u116 116) u118 118),Z6965,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3758,Z7548,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4219 u107 107),(R Z7744 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),Z5301,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2010 71),(R Z6394 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7103 u10 10),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,Z5515,Z1361,Z1361⟩,⟨Z2285,Z6761,Z2285,Z2285⟩,⟨Z3341,(R Z7238 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z686,Z4647,Z686,Z686⟩,⟨Z1634,Z5645,Z1634,Z1634⟩,⟨(R Z2452 u107 107),(R Z6872 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R Z7447 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),(R Z5028 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5816 u107 107),Z1826,Z1826⟩,⟨(R Z2662 u116 116),Z7001,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7596 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5035,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5823,Z1831,Z1831⟩,⟨Z2669,(R Z7007 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4228,(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5418 u91 91),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6423,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7118 u10 10) u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4450,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),Z5524,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6779,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3380,(R Z7251 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4655,Z692,Z692⟩,⟨Z1644,(R Z5656 u102 102),Z1644,Z1644⟩,⟨Z2463,Z6878,Z2463,Z2463⟩,⟨Z3619,Z7461,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7625 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z924 20),(R Z5215 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1859,(R Z5958 u10 10),Z1859,Z1859⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7044 u10 10),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4328 u91 91) u102 102),(R Z7792 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5438 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z6603,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z7139 u10 10),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1484,(R Z5558 u107 107),Z1484,Z1484⟩,⟨Z2336,Z6802,Z2336,Z2336⟩,⟨Z3449,Z7280,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z720 7),Z4732,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5687,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u128 128),(R Z6896 u10 10),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,Z7495,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R Z7691 u28 28),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),Z5250,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1919 u102 102),(R Z6103 u10 10),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2860 120),(R Z7069 u10 10),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4364 u91 91),(R Z7840 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5463 u91 91) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z6729 u116 116),Z2198,Z2198⟩,⟨(R u62 Z3182 62),(R (R Z7161 u10 10) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z620,(R Z4547 u102 102),Z620,Z620⟩,⟨Z1557,Z5592,Z1557,Z1557⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6835,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3524,Z7337,Z3524,Z3524⟩⟩,⟨⟨Z761,Z4972,Z761,Z761⟩,⟨(R Z1761 u102 102),(R Z5725 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2560,Z6923,Z2560,Z2560⟩,⟨Z3724,(R Z7523 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4119,Z7727,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1070,(R Z5280 u107 107),Z1070,Z1070⟩,⟨Z1977,(R Z6255 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z7087 u10 10),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4403,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5494 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u12 Z2252 12),(R (R Z6746 u10 10) u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3257,Z7209,Z3257,Z3257⟩⟩,⟨⟨Z652,(R Z4619 u107 107),Z652,Z652⟩,⟨(R Z1602 u91 91),Z5625,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2429,Z6858,Z2429,Z2429⟩,⟨Z3575,Z7412,Z3575,Z3575⟩⟩,⟨⟨(R Z809 u76 76),Z5001,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1815 u107 107),(R Z5794 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2619,Z6978,Z2619,Z2619⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7606,(R u1 Z17 1)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5041,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1835,Z5837,Z1835,Z1835⟩,⟨(R u20 Z2676 20),Z7021,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z268,Z4235,(R (R Z7761 u28 28) u116 116),Z268⟩,⟨Z1113,(R Z5423 u91 91),Z1113,Z1113⟩,⟨Z2030,(R Z6494 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3019 57),(R Z7124 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4463,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5530,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2316,Z6786,Z2316,Z2316⟩,⟨Z3386,Z7259,Z3386,Z3386⟩⟩,⟨⟨Z700,Z4671,Z700,Z700⟩,⟨(R Z1655 u128 128),(R Z5662 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2479 u64 64),(R Z6884 u10 10),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3642,Z7474,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,Z7631,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5224 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),Z6002,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2792 62),(R Z7050 u10 10),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4339 u91 91),Z7802,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5446 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6619,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7145 u10 10),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4507,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1496 u125 125),Z5566,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3455,(R Z7285 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z733 71),(R Z4952 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5693,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z6900 u10 10),Z2507,Z2507⟩,⟨Z3691,(R Z7499 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u107 107),Z7701,(R u65 Z71 65)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z1930,(R (R Z6130 u10 10) u28 28),Z1930,Z1930⟩,⟨Z2869,(R Z7073 u10 10),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),Z4371,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1199 20),(R (R Z5476 u91 91) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2210,(R Z6734 u10 10),Z2210,Z2210⟩,⟨(R u126 Z3206 126),(R Z7167 u10 10),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z628,(R Z4590 u107 107),Z628,Z628⟩,⟨Z1577,(R (R Z5599 u102 102) u107 107),Z1577,Z1577⟩,⟨(R u126 Z2390 126),(R Z6840 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z7357 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z777 12),Z4983,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1765,(R Z5732 u102 102),Z1765,Z1765⟩,⟨Z2572,Z6940,Z2572,Z2572⟩,⟨Z3738,Z7531,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4199,(R Z7736 u28 28),(R Z189 u76 76)⟩,⟨Z1080,Z5286,Z1080,Z1080⟩,⟨(R u7 Z1987 7),Z6306,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7091 u10 10),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4419,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5502 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u42 Z2256 42),Z6753,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7217 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z674 u10 10),Z4624,(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨Z2437,Z6864,Z2437,Z2437⟩,⟨Z3593,Z7419,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),(R Z5010 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5800 u107 107),Z1819,Z1819⟩,⟨Z2629,Z6986,Z2629,Z2629⟩,⟨Z3778,Z7582,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7614,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5049,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,Z5845,Z1845,Z1845⟩,⟨(R u20 Z2686 20),Z7035,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z287,Z4251,Z7770,Z287⟩,⟨(R Z1124 u118 118),(R Z5429 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2054 u56 56),(R Z6538 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),(R (R Z7130 u10 10) u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4478 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1461,(R Z5535 u102 102),Z1461,Z1461⟩,⟨Z2321,Z6790,Z2321,Z2321⟩,⟨Z3427,Z7267,Z3427,Z3427⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨Z1659,(R Z5675 u107 107),Z1659,Z1659⟩,⟨Z2485,(R Z6888 u10 10),Z2485,Z2485⟩,⟨Z3649,Z7478,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R (R Z7650 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),Z5233,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,(R Z6023 u116 116),Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R Z7056 u10 10),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4344 u91 91),(R Z7813 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5452 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6658,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7152 u10 10),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4523 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1530 126),Z5575,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),Z6814,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R Z7290 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4957 u91 91) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5701,Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z7508,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,Z7708,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5261 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1939,(R Z6155 u10 10),Z1939,Z1939⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7077 u10 10),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4380 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),(R Z5482 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u42 Z2243 42),(R (R Z6738 u10 10) u28 28),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3231,Z7189,Z3231,Z3231⟩⟩,⟨⟨Z635,(R Z4595 u107 107),Z635,Z635⟩,⟨Z1582,(R Z5606 u102 102),Z1582,Z1582⟩,⟨Z2404,(R Z6845 u28 28),Z2404,Z2404⟩,⟨Z3563,(R Z7368 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z798,Z4990,Z798,Z798⟩,⟨Z1782,(R Z5741 u102 102),Z1782,Z1782⟩,⟨(R Z2582 u58 58),Z6953,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3754,(R Z7537 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4208,(R Z7741 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R u7 Z1996 7),Z6358,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R (R Z7097 u10 10) u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4426 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5512 u107 107),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z6758,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3333,(R Z7225 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4643,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5638,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6869,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3608,Z7440,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),(R Z5023 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,(R Z5806 u107 107),Z1823,Z1823⟩,⟨Z2658,(R Z6995 u28 28),Z2658,Z2658⟩,⟨Z3823,(R Z7588 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,Z7619,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z5210 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1851,Z5856,Z1851,Z1851⟩,⟨(R u117 Z2764 117),(R Z7040 u10 10),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4318 u91 91),Z7782,(R Z296 u102 102)⟩,⟨(R Z1128 u118 118),(R (R Z5434 u91 91) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2064 120),Z6570,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),(R (R Z7134 u10 10) u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),Z4484,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1472 u30 30),(R Z5552 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2328,(R Z6796 u28 28),Z2328,Z2328⟩,⟨Z3439,Z7274,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z713 7),Z4706,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),Z5681,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2493,(R Z6892 u10 10),Z2493,Z2493⟩,⟨Z3666,Z7490,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4067,Z7673,(R u65 Z63 65)⟩,⟨(R u20 Z977 20),Z5241,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1897 u53 53),Z6054,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7061 u10 10),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4351 u91 91),(R Z7828 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5457 u91 91) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u58 58),Z6723,(R (R u42 (R Z2161 u10 10) 42) u58 58),(R (R u42 (R Z2161 u10 10) 42) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7156 u10 10) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R u12 (R Z570 u10 10) 12) u28 28),(R Z4531 u102 102),(R (R u12 (R Z570 u10 10) 12) u28 28),(R (R u12 (R Z570 u10 10) 12) u28 28)⟩,⟨(R u126 Z1542 126),Z5586,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R Z6827 u116 116),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3509,(R Z7322 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z4965 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5719 u102 102) u107 107),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6914,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3716,Z7516,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4100,Z7718,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5267 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,Z6211,Z1946,Z1946⟩,⟨(R u57 Z2939 57),(R Z7083 u10 10),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4391,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),(R Z5488 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2247,(R Z6742 u10 10),Z2247,Z2247⟩,⟨(R Z3235 u64 64),Z7202,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z646,(R Z4603 u107 107),Z646,Z646⟩,⟨Z1594,(R Z5619 u107 107),Z1594,Z1594⟩,⟨Z2415,Z6852,Z2415,Z2415⟩,⟨Z3569,Z7387,Z3569,Z3569⟩⟩,⟨⟨(R Z805 u76 76),Z4995,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,(R Z5752 u102 102),Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u118 118),Z6968,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3759,Z7549,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4220 u107 107),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z5302,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2012 71),Z6406,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R Z7104 u10 10),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4439,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5516,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6762 u116 116),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3372,Z7242,Z3372,Z3372⟩⟩,⟨⟨Z687,Z4648,Z687,Z687⟩,⟨Z1637,Z5646,Z1637,Z1637⟩,⟨(R Z2453 u107 107),Z6873,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3614,(R Z7448 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5817,Z1827,Z1827⟩,⟨(R Z2663 u116 116),Z7002,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3833,(R Z7592 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3858,Z7599,(R u1 Z13 1)⟩,⟨Z864,Z5036,Z864,Z864⟩,⟨Z1832,Z5826,Z1832,Z1832⟩,⟨(R u20 Z2670 20),Z7012,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4230,(R Z7754 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R Z5419 u91 91),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6431,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7119 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4451,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5525,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6780,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z693,Z4666,Z693,Z693⟩,⟨Z1646,(R Z5657 u102 102),Z1646,Z1646⟩,⟨Z2472,(R Z6879 u116 116),Z2472,Z2472⟩,⟨Z3620,(R Z7466 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7627,(R u65 Z30 65)⟩,⟨(R u20 Z926 20),(R Z5216 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1862,Z5986,Z1862,Z1862⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7046 u10 10),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4334 u91 91) u107 107),Z7798,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5442 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u102 102),Z6607,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7140 u10 10),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z519,Z4494,Z519,Z519⟩,⟨Z1485,Z5560,Z1485,Z1485⟩,⟨Z2339,Z6803,Z2339,Z2339⟩,⟨Z3451,(R Z7281 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5688,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),(R Z6897 u10 10),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3677,Z7496,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R Z7692 u28 28),(R u65 Z68 65)⟩,⟨(R u20 Z989 20),Z5251,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,(R Z6110 u10 10),Z1925,Z1925⟩,⟨(R u117 Z2862 117),(R Z7070 u10 10),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z334,(R Z4366 u91 91),(R Z7844 u116 116),Z334⟩,⟨(R u71 Z1175 71),(R (R Z5473 u91 91) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R Z6731 u10 10),Z2204,Z2204⟩,⟨(R u62 Z3191 62),(R Z7162 u10 10),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,(R Z4548 u102 102),Z621,Z621⟩,⟨Z1560,Z5593,Z1560,Z1560⟩,⟨(R u62 Z2368 62),Z6836,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,Z7342,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z770 12),Z4977,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1762 u106 106),(R Z5726 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2566,Z6926,Z2566,Z2566⟩,⟨Z3733,(R Z7524 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4120,(R Z7733 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6270,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z7088 u10 10),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4404,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5497 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2253 42),Z6749,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7211,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z654,(R Z4620 u107 107),Z654,Z654⟩,⟨Z1603,Z5626,Z1603,Z1603⟩,⟨Z2430,Z6859,Z2430,Z2430⟩,⟨Z3579,(R Z7413 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z810 u76 76),(R Z5005 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1816 u107 107),(R Z5795 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2620,Z6979,Z2620,Z2620⟩,⟨Z3767,Z7572,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7608,(R u1 Z18 1)⟩,⟨(R u26 Z882 26),Z5042,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1836,Z5838,Z1836,Z1836⟩,⟨Z2680,Z7022,Z2680,Z2680⟩⟩,⟨⟨Z269,Z4236,(R Z7763 u28 28),Z269⟩,⟨Z1114,(R Z5424 u91 91),Z1114,Z1114⟩,⟨Z2041,Z6502,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R (R Z7126 u10 10) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4466,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5531,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z6787,Z2318,Z2318⟩,⟨Z3388,Z7261,Z3388,Z3388⟩⟩,⟨⟨Z701,Z4672,Z701,Z701⟩,⟨(R Z1656 u128 128),(R Z5672 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2481,(R Z6885 u10 10),Z2481,Z2481⟩,⟨Z3644,Z7475,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7637,(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5227,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1868 u116 116),Z6006,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2825,(R (R Z7051 u10 10) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4340 u91 91),(R Z7806 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5447 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6622 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7146 u10 10),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4512,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1497 u125 125),Z5570,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6811,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3456,Z7287,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R Z4953 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,Z7501,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4087 u107 107),(R Z7703 u116 116),Z88⟩,⟨Z1044,Z5257,Z1044,Z1044⟩,⟨Z1931,(R Z6134 u10 10),Z1931,Z1931⟩,⟨(R u120 Z2914 120),(R Z7074 u10 10),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4375,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R (R Z5479 u91 91) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,(R Z6735 u10 10),Z2212,Z2212⟩,⟨(R u126 Z3209 126),(R (R Z7168 u10 10) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z629,(R Z4591 u107 107),Z629,Z629⟩,⟨Z1578,(R Z5600 u102 102),Z1578,Z1578⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6841 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3533,(R Z7359 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z787,Z4985,Z787,Z787⟩,⟨Z1773,(R Z5736 u102 102),Z1773,Z1773⟩,⟨Z2576,Z6946,Z2576,Z2576⟩,⟨Z3739,Z7532,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4200,(R Z7737 u28 28),(R Z190 u84 84)⟩,⟨Z1082,Z5287,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6310 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7092 u10 10),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z386,Z4420,Z386,Z386⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5508 u91 91),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6754 u28 28),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3319,Z7221,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4627,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2441,Z6865,Z2441,Z2441⟩,⟨Z3594,(R Z7421 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z5011 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5801 u107 107),Z1820,Z1820⟩,⟨Z2632,Z6988,Z2632,Z2632⟩,⟨Z3780,Z7584,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7615,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5050,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,Z5846,Z1846,Z1846⟩,⟨(R u117 Z2757 117),(R Z7037 u10 10),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z290,(R Z4314 u91 91),(R Z7774 u116 116),Z290⟩,⟨(R Z1125 u118 118),(R Z5430 u91 91),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2055 u56 56),(R Z6542 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3030 57),(R (R Z7131 u10 10) u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4480 u107 107),Z493,Z493⟩,⟨(R Z1469 u30 30),(R Z5536 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,(R Z6791 u116 116),Z2323,Z2323⟩,⟨Z3428,(R Z7270 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z705,Z4691,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5678 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,(R Z6889 u10 10),Z2487,Z2487⟩,⟨Z3651,(R Z7481 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,Z7654,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),Z5234,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1893,Z6035,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7057 u10 10),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4347 u91 91),Z7823,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5453 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6682 u116 116),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7153 u10 10),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4524 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1535 126),Z5576,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6815,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3503,Z7301,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z4958 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u42 Z1726 42),Z5707,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3712,(R Z7512 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,Z7712,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5262 u102 102),Z1051,Z1051⟩,⟨Z1940,(R Z6194 u28 28),Z1940,Z1940⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7078 u10 10),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4386 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5483 u91 91),Z1222,Z1222⟩,⟨(R u42 Z2244 42),(R Z6739 u10 10),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3232 u64 64),Z7193,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z638,(R Z4596 u107 107),Z638,Z638⟩,⟨Z1583,(R Z5607 u102 102),Z1583,Z1583⟩,⟨Z2407,(R (R Z6846 u28 28) u116 116),Z2407,Z2407⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩,⟨⟨Z799,(R Z4991 u102 102),Z799,Z799⟩,⟨Z1787,(R Z5742 u102 102),Z1787,Z1787⟩,⟨(R Z2585 u58 58),Z6955,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3756,Z7542,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4211 u102 102),(R Z7742 u28 28),Z194⟩,⟨(R Z1097 u30 30),Z5296,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z7098 u10 10),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4427 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z5513,Z1352,Z1352⟩,⟨(R u12 Z2261 12),Z6759,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩,⟨⟨Z684,Z4644,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z6870,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,(R Z7442 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),(R Z5024 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5809 u107 107),Z1824,Z1824⟩,⟨(R Z2660 u116 116),(R Z6996 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3824,(R Z7589 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7620,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5211 u91 91) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1853,Z5862,Z1853,Z1853⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7041 u10 10),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4319 u91 91),Z7783,(R Z297 u102 102)⟩,⟨Z1129,(R Z5435 u91 91),Z1129,Z1129⟩,⟨(R u120 Z2073 120),Z6578,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3034 57),(R (R (R Z7135 u10 10) u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4486,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1475,(R Z5553 u107 107),Z1475,Z1475⟩,⟨Z2330,Z6799,Z2330,Z2330⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4707,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,(R Z6893 u10 10),Z2495,Z2495⟩,⟨Z3670,(R Z7491 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,Z7674,(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z5245,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1909 117),Z6067,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2856 120),(R Z7062 u10 10),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4352 u91 91),(R Z7830 u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5458 u91 91) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u58 58),Z6724,(R (R u42 (R Z2162 u10 10) 42) u58 58),(R (R u42 (R Z2162 u10 10) 42) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7158 u10 10),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),(R Z4532 u102 102),(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R u126 Z1546 126),(R Z5587 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),(R Z6829 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3519,Z7323,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),Z4966,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R (R Z5720 u102 102) u107 107),Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6916,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,Z7518,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,Z7719,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5277 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R Z6226 u116 116),Z1948,Z1948⟩,⟨(R u57 Z2940 57),(R Z7084 u10 10),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4396,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5489 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,(R Z6743 u10 10),Z2248,Z2248⟩,⟨Z3254,Z7204,Z3254,Z3254⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨Z1595,(R Z5620 u107 107),Z1595,Z1595⟩,⟨Z2418,(R Z6854 u116 116),Z2418,Z2418⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩,⟨⟨(R Z806 u76 76),Z4996,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R Z5789 u107 107),Z1797,Z1797⟩,⟨(R Z2611 u118 118),Z6973,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3760,(R Z7559 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4223,(R Z7748 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),Z5305,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6410 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R (R Z7105 u10 10) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4443,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5519,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6772,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3373,Z7244,Z3373,Z3373⟩⟩,⟨⟨Z689,Z4651,Z689,Z689⟩,⟨Z1638,Z5652,Z1638,Z1638⟩,⟨Z2454,Z6874,Z2454,Z2454⟩,⟨Z3615,(R Z7450 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z851 65),Z5030,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨(R Z2664 u116 116),Z7003,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3835,(R Z7593 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3859,Z7601,(R u1 Z14 1)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5037,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1833,Z5827,Z1833,Z1833⟩,⟨Z2674,Z7016,Z2674,Z2674⟩⟩,⟨⟨Z247,Z4231,(R Z7759 u28 28),Z247⟩,⟨Z1108,(R (R Z5420 u91 91) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z6442 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7121 u10 10),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4452,Z436,Z436⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5526,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨Z3384,(R Z7254 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z696,Z4667,Z696,Z696⟩,⟨Z1649,(R Z5658 u102 102),Z1649,Z1649⟩,⟨(R Z2475 u64 64),Z6880,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3632,Z7469,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7628 u116 116),(R u65 Z31 65)⟩,⟨Z943,(R Z5220 u91 91),Z943,Z943⟩,⟨(R Z1865 u116 116),(R Z5990 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 Z2789 62),(R Z7047 u10 10),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4335 u91 91) u107 107),Z7799,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5443 u91 91) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨Z3071,(R Z7141 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4495,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1487,Z5561,Z1487,Z1487⟩,⟨(R Z2342 u125 125),(R Z6804 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z7282,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4931,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5691,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),(R Z6898 u10 10),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3689,Z7497,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u102 102),(R (R Z7695 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5252,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1927,(R Z6114 u10 10),Z1927,Z1927⟩,⟨(R u117 Z2865 117),(R Z7071 u10 10),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4367 u91 91),(R Z7849 u116 116),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5474 u91 91) u107 107),Z1182,Z1182⟩,⟨Z2207,(R Z6732 u10 10),Z2207,Z2207⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7163 u10 10),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z623,(R Z4551 u102 102),Z623,Z623⟩,⟨Z1566,Z5596,Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R Z6837 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,Z7347,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z771 12),Z4978,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5730 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2567,Z6929,Z2567,Z2567⟩,⟨Z3735,(R Z7526 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z180,(R Z4195 u91 91),(R Z7734 u28 28),Z180⟩,⟨Z1077,(R Z5284 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6278,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7089 u10 10),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4415,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R Z5498 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2254 42),Z6750,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7213 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z667,Z4621,Z667,Z667⟩,⟨(R Z1604 u91 91),Z5627,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2431,(R Z6861 u116 116),Z2431,Z2431⟩,⟨Z3589,Z7416,Z3589,Z3589⟩⟩,⟨⟨Z811,(R Z5006 u102 102),Z811,Z811⟩,⟨(R Z1817 u107 107),(R Z5796 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z6981,Z2623,Z2623⟩,⟨Z3775,(R Z7578 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7612,(R u65 Z19 65)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨Z1837,Z5841,Z1837,Z1837⟩,⟨(R u20 Z2681 20),(R Z7025 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z270,Z4247,(R (R Z7764 u28 28) u116 116),Z270⟩,⟨Z1116,(R Z5425 u91 91),Z1116,Z1116⟩,⟨Z2052,Z6518,Z2052,Z2052⟩,⟨(R u57 Z3021 57),(R (R Z7128 u10 10) u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4467,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R (R Z5533 u102 102) u107 107),Z1447,Z1447⟩,⟨Z2319,Z6788,Z2319,Z2319⟩,⟨Z3390,(R Z7263 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z702,Z4675,Z702,Z702⟩,⟨(R Z1657 u128 128),(R Z5673 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2482,(R Z6886 u10 10),Z2482,Z2482⟩,⟨Z3645,Z7476,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z3915 u91 91),Z7639,Z35⟩,⟨(R (R Z968 u84 84) u91 91),Z5228,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1869 u116 116),Z6014,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7054 u10 10),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4342 u91 91),Z7808,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5448 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7147 u10 10),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4519 u102 102) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1498 u125 125),Z5571,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),Z6812,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,(R Z7288 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),(R Z4954 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5697,Z1712,Z1712⟩,⟨(R u57 Z2516 57),(R Z6907 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3707,Z7503,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4088 u107 107),Z7705,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5259 u102 102) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1936,(R Z6139 u10 10),Z1936,Z1936⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7075 u10 10),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4376,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5480 u91 91) u107 107),Z1210,Z1210⟩,⟨Z2213,(R Z6736 u10 10),Z2213,Z2213⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7170 u10 10) u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z631,(R Z4592 u107 107),Z631,Z631⟩,⟨Z1579,(R Z5601 u102 102),Z1579,Z1579⟩,⟨Z2401,(R Z6842 u28 28),Z2401,Z2401⟩,⟨Z3534,Z7363,Z3534,Z3534⟩⟩,⟨⟨Z788,Z4986,Z788,Z788⟩,⟨Z1777,(R Z5737 u102 102),Z1777,Z1777⟩,⟨Z2579,(R Z6949 u28 28),Z2579,Z2579⟩,⟨Z3741,Z7533,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4203,(R Z7738 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,Z5290,Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z6342 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R (R Z7093 u10 10) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5509,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6755,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3321,Z7223,Z3321,Z3321⟩⟩,⟨⟨(R Z676 u30 30),Z4628,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z6866,Z2443,Z2443⟩,⟨Z3595,Z7428,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z825 1),(R Z5021 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,(R Z5802 u107 107),Z1821,Z1821⟩,⟨Z2652,(R Z6992 u28 28),Z2652,Z2652⟩,⟨Z3782,Z7585,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7616 u116 116),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5056,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨(R u117 Z2758 117),(R Z7038 u10 10),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z294,(R Z4315 u91 91),Z7776,Z294⟩,⟨(R Z1126 u118 118),(R Z5431 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2061,(R Z6554 u28 28),Z2061,Z2061⟩,⟨(R u57 Z3031 57),(R (R Z7132 u10 10) u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z496 12),Z4481,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1470 u30 30),(R Z5540 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6793,Z2325,Z2325⟩,⟨Z3433,Z7272,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z707 7),Z4703,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5679 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z6890 u10 10),Z2489,Z2489⟩,⟨Z3663,Z7483,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u91 91),Z7661,(R u1 Z45 1)⟩,⟨(R u20 Z974 20),(R Z5236 u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1894 u53 53),Z6038,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7058 u10 10) u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4348 u91 91),(R Z7825 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u58 58),(R Z6694 u116 116),(R (R u42 (R Z2159 u10 10) 42) u58 58),(R (R u42 (R Z2159 u10 10) 42) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7154 u10 10),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u12 (R Z567 u10 10) 12) u28 28),(R Z4527 u102 102),(R (R u12 (R Z567 u10 10) 12) u28 28),(R (R u12 (R Z567 u10 10) 12) u28 28)⟩,⟨(R u126 Z1536 126),Z5579,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),(R Z6816 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z4959 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u42 Z1729 42),(R (R Z5717 u102 102) u107 107),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4096,Z7714,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5263 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1943,Z6203,Z1943,Z1943⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7080 u10 10) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4387 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5486 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u42 Z2245 42),(R Z6740 u10 10),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3233 u64 64),Z7196,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z641,(R Z4598 u107 107),Z641,Z641⟩,⟨Z1588,(R Z5617 u107 107),Z1588,Z1588⟩,⟨Z2412,Z6850,Z2412,Z2412⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩,⟨⟨Z800,(R Z4993 u107 107),Z800,Z800⟩,⟨Z1788,(R Z5745 u102 102),Z1788,Z1788⟩,⟨(R Z2586 u58 58),(R Z6961 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3757,Z7547,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4218 u107 107),(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),Z5298,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2007 71),Z6386,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z7101 u10 10),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5514,Z1358,Z1358⟩,⟨(R u12 Z2262 12),Z6760,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3339,Z7235,Z3339,Z3339⟩⟩,⟨⟨Z685,Z4646,Z685,Z685⟩,⟨Z1633,Z5642,Z1633,Z1633⟩,⟨Z2451,Z6871,Z2451,Z2451⟩,⟨Z3611,(R Z7444 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),(R Z5027 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5810 u107 107),Z1825,Z1825⟩,⟨(R Z2661 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3825,(R Z7590 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7621 u116 116),(R u65 Z27 65)⟩,⟨Z917,(R (R Z5213 u91 91) u107 107),Z917,Z917⟩,⟨Z1855,Z5868,Z1855,Z1855⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7042 u10 10),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4322 u91 91),Z7784,(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5436 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z6594 u116 116),Z2074,Z2074⟩,⟨(R u121 Z3045 121),(R Z7137 u10 10),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4489,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1476,(R Z5554 u107 107),Z1476,Z1476⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4730,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z6894 u10 10),Z2498,Z2498⟩,⟨Z3672,Z7492,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R Z7676 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R Z5247 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1911 117),Z6071,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2857 120),(R Z7064 u10 10),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4362 u91 91),Z7831,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5459 u91 91) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7159 u10 10),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,(R Z4534 u102 102),Z599,Z599⟩,⟨Z1553,(R Z5589 u107 107),Z1553,Z1553⟩,⟨(R u62 Z2364 62),Z6832,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3521,Z7326,Z3521,Z3521⟩⟩,⟨⟨Z754,Z4967,Z754,Z754⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5723 u102 102) u107 107),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3719,(R Z7520 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4115,Z7720,Z141⟩,⟨(R u117 Z1064 117),(R Z5278 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,Z6238,Z1949,Z1949⟩,⟨(R u57 Z2941 57),(R (R Z7085 u10 10) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5492 u91 91),Z1235,Z1235⟩,⟨(R u12 Z2249 12),(R Z6744 u10 10),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3255,(R Z7205 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z649,(R Z4615 u107 107),Z649,Z649⟩,⟨(R Z1600 u91 91),(R Z5623 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2423,Z6856,Z2423,Z2423⟩,⟨Z3572,Z7407,Z3572,Z3572⟩⟩,⟨⟨(R Z807 u76 76),Z4997,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1813 u107 107),(R Z5790 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6975,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3762,Z7561,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4224,(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5306,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6415,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7107 u10 10),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4447,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5521 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6773,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z690,Z4652,Z690,Z690⟩,⟨Z1640,(R (R Z5654 u102 102) u107 107),Z1640,Z1640⟩,⟨Z2459,Z6875,Z2459,Z2459⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z853 65),Z5031,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z5821,Z1829,Z1829⟩,⟨Z2665,Z7004,Z2665,Z2665⟩,⟨Z3837,(R Z7594 u28 28),Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33556 ok33556)
