import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s43322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 828753601907441700) (lf 57349)) (node (lf 12819095707) (lf 136348770959446) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 9150449851752004452406) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315431461) (lf 1103509465611436106) (lf 7315431461) (lf 7315431461))) (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 1071957878195994672) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 864776896133988380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 1035951073020133448) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 855785093397463048) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473609) (lf 94560953106443) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 109956934729768) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 6125057699778824273932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416360585) (lf 128649974415367) (lf 12416360585) (lf 12416360585)) (node (lf 101717107957927) (lf 123156845740076) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 134702523777060) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 828752501456273430) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204357) (lf 3293515) (lf 855785095276511268) (lf 1204357)) (node (lf 10805813393) (lf 136354475212811) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 1116992771199778870) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 630578720528236552) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 108863999836230) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 1035913683047989276) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 8634112170965712289876) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 8560172030501967134728) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 116557561364520) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 123159932780584) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1103478675661520916) (lf 6107586579) (lf 6107586579)) (node (lf 210014640652382) (lf 6051207677487115059220) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537361555) (lf 1035927976698888203) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 100061329932340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 134701315194918) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 891795194960723990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 999889283538681892) (lf 1409359877)) (node (lf 11208532131) (lf 123155771621404) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 954868679890862144) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394278) (lf 6051225685288554807304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3539325) (lf 107758045757508) (lf 253969)) (node (lf 129204227498147) (lf 94563771711528) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698537163) (lf 9150639022727563657306) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 819749693805658123) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 1053936877918650412) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429731908) (lf 134702523662358) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3547567) (lf 720657310145576980) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875817996) (lf 1116998269764829248) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 104466222563498) (lf 981894675969933364) (lf 104466222563498) (lf 104466222563498)) (node (lf 1826911) (lf 134701986218032) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7453223280784909303834) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8191210143922015158310) (lf 13221666949)) (node (lf 3557138469) (lf 85767678754844) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 8634112159970596012096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 6494001586253917896712) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302667) (lf 774704900767711243) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786243596) (lf 900819985864507432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1103489669972656136) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 100059182432267) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466531) (lf 8633941012189639344172) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1103489671180615706) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 792714904183635988) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 123159932780596) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095008) (lf 134702925807678) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522869) (lf 7305658338692754096160) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3342661) (lf 8560036937906308562980) (lf 548869)) (node (lf 14966841503) (lf 1053962166686400523) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8486403093894271664182) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603340847549022244) (lf 134705744511056) (lf 1603340847549022244) (lf 1603340847549022244))) (node (node (lf 13490069641) (lf 3162479) (lf 8560181059691454447664) (lf 13490069641)) (node (lf 127005875364007) (lf 7822320292945868685340) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 9150620998433449492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 101164197216264) (lf 893035) (lf 893035))) (node (node (lf 5436219409) (lf 9328558120) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1053952271081603112) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 1103492968776024076) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905708437736) (lf 738667310608580620) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 101165808402580) (lf 136348502523956) (lf 101165808402580) (lf 101165808402580)) (node (lf 101717107859607) (lf 1008926174841880620) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625000986) (lf 1103492970386636836) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326235) (lf 8560027923010472411158) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204359) (lf 3244369) (lf 101166076330020) (lf 1204359)) (node (lf 123705863938193) (lf 1117019160485757030) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 1035951071812173878) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7305577260705321746440) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95117487743109) (lf 3449251) (lf 122058139484240) (lf 95117487743109)) (node (lf 10920940892388331929636) (lf 8634058096983858167836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 127556839325892) (lf 1053962166686400598) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407411994831) (lf 8191246156226359771144) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403094675) (lf 119852807553035) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 128657893703720) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1103490770289606676) (lf 14698569923) (lf 14698569923)) (node (lf 1720439936224313406) (lf 6051225691885624573972) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14698143899) (lf 954868679756480519) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184567) (lf 1053942375476805684) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 134702523826218) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 82469278318614) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 792724799788285990) (lf 2483134469)) (node (lf 11476983971) (lf 774704901304713244) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 9150539929242110165056) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870067985174806694) (lf 693629115311538184) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385035) (lf 3441023) (lf 108857557385286) (lf 385035)) (node (lf 15771984035) (lf 1053936877918584872) (lf 15771984035) (lf 15771984035)) (node (lf 15772377291) (lf 9150639029324633423974) (lf 15772377291) (lf 15772377291)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 954857684640038923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 7822239236948668891180) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429617172) (lf 1103492969447112726) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 109960491614280) (lf 121506840682651) (lf 121506840682651)) (node (lf 104465551409306) (lf 1117002666804314164) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376054863) (lf 134702926594110) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 828753601236353050) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3457381) (lf 891803991053746214) (lf 73735)) (node (lf 94569074278532) (lf 1053928081825628188) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486173379) (lf 1008922878185996360) (lf 127007486173379) (lf 127007486173379)) (node (lf 1925227) (lf 747672310303211528) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 864776894657298443) (lf 1433735) (lf 1433735)) (node (lf 103915460059301) (lf 123157516566568) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 134699301928968) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 109960223064116) (lf 12282159251) (lf 12282159251)) (node (lf 169328347856916) (lf 8043681230626878980140) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1103473178908606496) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 882786896731209748) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 1035944469373550603) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 128657893703732) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 1103492972534120516) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 792721501253402656) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 7305676355290286866468) (lf 286731)) (node (lf 35736342732817) (lf 126458870415367) (lf 35736342732817) (lf 35736342732817)) (node (lf 869298094524989600) (lf 8043735279319965663286) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029942616103) (lf 134706147213400) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 3342703) (lf 104465953325118) (lf 221195)) (node (lf 1035927981531652230) (lf 8486403079600620503068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 1053958868151484500) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 1071957875511640072) (lf 7449960551) (lf 7449960551))) (node (node (lf 10805715081) (lf 105557411561483) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 123159530078248) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103509461450686476) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 747674509863337996) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 864791188308672523) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 1035951071141085228) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 1103509463061299236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 747680006884605974) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3391829) (lf 7305766427282834440228) (lf 1335435)) (node (lf 15101075617) (lf 774704900767809564) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9150620988537844842550) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 6124994647185017716744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611021453) (lf 3187075) (lf 882809985938522174) (lf 11611021453)) (node (lf 1400875) (lf 1117015863360159772) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 136354475212886) (lf 127556839309448) (lf 127556839309448)) (node (lf 15973810352) (lf 74772696924168) (lf 15973810352) (lf 15973810352))) (node (node (lf 12013723795) (lf 126452897726504) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 1117021358502264872) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369429) (lf 1103503964429336596) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341483) (lf 105558888153140) (lf 12819341483) (lf 12819341483)) (node (lf 1810651) (lf 134701583564842) (lf 1810651) (lf 1810651)) (node (lf 3457321) (lf 6125039693076896153626) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 891813892429758502) (lf 9463472261)) (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 1116998268757917760) (lf 43435608825923) (lf 43435608825923)) (node (lf 7047274537) (lf 6125057697579801018376) (lf 7047274537) (lf 7047274537))) (node (node (lf 647199) (lf 9060024331) (lf 1044943972181147718) (lf 647199)) (node (lf 26941055131661) (lf 109955995041832) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624713357) (lf 1103466580228128776) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 123156846141484) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 8633895976193365557292) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1103509462121775126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1035937872303685639) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 1035944469373550644) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 16443179088) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244337) (lf 7453250302382673575962) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3408231) (lf 999890383050309670) (lf 1122439)) (node (lf 1368103) (lf 7822239228152575868956) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 123158724788296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355938164705535475754) (lf 6494019600652427411464) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695919) (lf 123155771523079) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1103463281961631756) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805764245) (lf 119852807651339) (lf 10805764245) (lf 10805764245)) (node (lf 34638307680279) (lf 9150485875051465343020) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038389123694614) (lf 1103489671583268896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326229) (lf 999880487445594132) (lf 3326229) (lf 3326229))) (node (node (lf 4228112407) (lf 1117009265149542484) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 1117021358502264884) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 1103492972668338246) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 855771895499833376) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 7305703376888051138596) (lf 548899)) (node (lf 10805829789) (lf 128657893941354) (lf 10805829789) (lf 10805829789)) (node (lf 5570601027) (lf 9150539923744552026166) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798918) (lf 5903588682303826657288) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 3424627) (lf 107764488208452) (lf 1269899)) (node (lf 57727112241189) (lf 8486457122796149047324) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 9150566961834990714964) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927759) (lf 8191210127429340741640) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 109955994943499) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 15033090088) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 1103469879568367636) (lf 5704933395) (lf 5704933395)) (node (lf 1810621) (lf 101164465651724) (lf 1810621) (lf 1810621))) (node (node (lf 10404368998033136959498) (lf 981884783653765174) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135801968320663) (lf 9150638997438796218412) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920078253867210) (lf 134702523793446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 101165136740374) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3539285) (lf 8191246171619522560036) (lf 1597603)) (node (lf 2617548835) (lf 900805692213231644) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692805) (lf 1008916280579260480) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726941351) (lf 675614716802023432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11611119757) (lf 3416479) (lf 104459510874174) (lf 11611119757)) (node (lf 10994736874783047434250) (lf 819749693805658152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175328513094792527882) (lf 1035951074228093018) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 999873890375893000) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 954857684640104492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133264076869) (lf 1103472078725873686) (lf 51133264076869) (lf 51133264076869)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521685) (lf 1035933476472012864) (lf 51129505521685) (lf 51129505521685)) (node (lf 12684976283) (lf 1053947873035026484) (lf 12684976283) (lf 12684976283)) (node (lf 15101304989) (lf 134702523875376) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 720660608680460314) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 999900283486847014) (lf 10000375941)) (node (lf 3557072931) (lf 819740897712701468) (lf 3557072931) (lf 3557072931)) (node (lf 56630687883331) (lf 9150566950839874437184) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032745) (lf 738665111048454152) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187975) (lf 126452897726475) (lf 130849266401360) (lf 1187975)) (node (lf 11068262641749675245580) (lf 15032811560) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13557596300) (lf 1103475376321282056) (lf 13557596300) (lf 13557596300)) (node (lf 1728691) (lf 666609716570521612) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1053936877918584843) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 864785692227010604) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 1103473178505953306) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293453) (lf 7231889370199221420052) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939732) (lf 1053952273028038728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211743) (lf 15033090100) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269275294) (lf 134706147819630) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 738678305187987488) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3211625) (lf 909828291610361904) (lf 1122313)) (node (lf 56628540137507) (lf 8486322014807327686684) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933166964805) (lf 1008926176720928840) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 7305703361494888349704) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 1053928084040663068) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 123158187737128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103472078054785036) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 828750301761896460) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458903) (lf 15033524276) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1103503965234642976) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 720658409120333846) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 126452897726550) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 1103509465343000646) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 891800692518862880) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7305658340891777351716) (lf 90117)) (node (lf 14966579355) (lf 123159932780555) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 7822320307239519846454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603340847951921220) (lf 1103512764146368586) (lf 1603340847951921220) (lf 1603340847951921220))) (node (node (lf 9740205152082650513412) (lf 3457387) (lf 882802289893998640) (lf 9740205152082650513412)) (node (lf 88859811120685952419553286) (lf 1008911880116764700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745223) (lf 1053965471529648200) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857655943338) (lf 882806691161735176) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957257) (lf 94567328481320) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 981894675969933352) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 1103486371706159116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 206716307161176) (lf 6272631652368769122316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416458889) (lf 128651921014836) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957911) (lf 1035922479141011500) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189267) (lf 1103486373316771876) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244315) (lf 7305649325995941199894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3342667) (lf 882806693040783396) (lf 1335429)) (node (lf 12953329821) (lf 136354475368568) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 1008926175512969270) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 5682263782215928414216) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 108863999901766) (lf 9887580933094851559428)) (node (lf 57727649128485) (lf 1053928081825906716) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 9150621005030519259220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 7453376393276635529224) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 5771689991) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 1035947767908483112) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 134702523645972) (lf 14698586323) (lf 14698586323)) (node (lf 210014640652350) (lf 7305586274501646270484) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14698127515) (lf 1035927979182309430) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 981884780365135924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1103503965637296166) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 891795195497594902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 828755801064947750) (lf 2483101701)) (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 1008922877649125440) (lf 14295802051) (lf 14295802051)) (node (lf 8781695141208057757862) (lf 6272586614173472079880) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 3359103) (lf 999906875724660804) (lf 385041)) (node (lf 15772000427) (lf 981879282806915112) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 1053968771675144294) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 5903624713299868942348) (lf 679987) (lf 679987))) (node (node (lf 46731190509573) (lf 864785690750451723) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 1116987273641361452) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 1103486372377247766) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707))) (node (node (lf 10478164980977407000588) (lf 1116998268757737483) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 104466222563482) (lf 123158724673588) (lf 104466222563482) (lf 104466222563482)) (node (lf 6376087639) (lf 134701986283568) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 738675006653104154) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3375461) (lf 7305793449980110340134) (lf 13221798021)) (node (lf 3557072901) (lf 981870486713958428) (lf 3557072901) (lf 3557072901)) (node (lf 98531217821735768159698950) (lf 9150620994035402981440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 828753600028393480) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433739) (lf 85765396856843) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 954863182198259752) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1103490769484300296) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 675616915288408076) (lf 991351) (lf 991351))) (node (node (lf 10256777044239291965446) (lf 105562176487476) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 134700509823002) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 1044936278552674324) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 123159530496084) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 1053962166686400564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709958095008) (lf 1103503967247908926) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359031) (lf 747685504442744864) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 6494019616045590200356) (lf 155655)) (node (lf 8191210140627843104918) (lf 1117012563415990362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118384) (lf 8633977046484216512566) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603340847951675428) (lf 134706147213392) (lf 1603340847951675428) (lf 1603340847951675428))) (node (node (lf 900799099506311300) (lf 3244399) (lf 96762929479728) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 900805693153017884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 9150639012831959007304) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 101164197281800) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1117002666804314152) (lf 3154468903) (lf 3154468903)) (node (lf 184723389923344) (lf 134699570298892) (lf 184723389923344) (lf 184723389923344)) (node (lf 136905708437688) (lf 8560027917512914272268) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101165137297544) (lf 136347495333899) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802102669479) (lf 8486484153190006341676) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 134701180911652) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375389) (lf 6494001593950499291158) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3260753) (lf 999900283352629284) (lf 1335431)) (node (lf 123708011454621) (lf 1117019159478976523) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1053965470321688630) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 666607517010395144) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731940485) (lf 3473785) (lf 127555697705040) (lf 9731940485)) (node (lf 10920940888539839889416) (lf 9150566931048665137180) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 110514207752328) (lf 1117012562409111638) (lf 110514207752328) (lf 110514207752328)) (node (lf 1076488969238724782) (lf 8560181037701221892104) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013707411) (lf 119856096297000) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 136354475212840) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1103492969312894996) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 6125012668180596998164) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 954868679756480523) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 1116992771199516724) (lf 16711622839) (lf 16711622839)) (node (lf 1567303803656110108) (lf 1103489672254357546) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3326247) (lf 1044917583902081046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8560081975002093977638) (lf 4630618117)) (node (lf 12013854883) (lf 6715389547731715719196) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 123158187917376) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 7305631303900850290696) (lf 1908841) (lf 1908841))) (node (node (lf 647179) (lf 3473791) (lf 999907975236288582) (lf 647179)) (node (lf 8633859947400709554314) (lf 1116987273641295912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 1103458883646619656) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 10537312403) (lf 981879282806915079) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 8043600165833586163756) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 134700241387542) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 738671708118220820) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 981894678989979720) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581245) (lf 116554004594740) (lf 1581245) (lf 1581245)) (node (lf 12913148743045081579550) (lf 134703329247300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522861) (lf 747682205907861530) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3506533) (lf 891803991590617126) (lf 188423)) (node (lf 11074289796) (lf 1116978477548339228) (lf 11074289796) (lf 11074289796)) (node (lf 927851487757353094) (lf 8486457146985404858440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 59930564976683) (lf 747672310840082440) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695879) (lf 85770967367708) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 1035927976698888232) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1103503963624030216) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 12282224791) (lf 116553870114827) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 1008916279237083180) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 1103475377931894816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 891794095449096212) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1053958868151468043) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 136354475212852) (lf 106115691372719) (lf 106115691372719)) (node (lf 843875) (lf 134703328395332) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 891813892027105312) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 7453250307880231714852) (lf 548875)) (node (lf 10625612834976808796176) (lf 126458870685798) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1008922876978036790) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1103509466953613406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 3482023) (lf 104465953390654) (lf 352267)) (node (lf 8486322024707295297670) (lf 8633977032190565351452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1117009263874195540) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833839) (lf 7305766411889671651336) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 105562444922920) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103512759985618956) (lf 5839167571) (lf 5839167571)) (node (lf 25502253148) (lf 828759097855049740) (lf 25502253148) (lf 25502253148))) (node (node (lf 10404098780955983101962) (lf 900819990092513334) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 1053965469650599980) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1103512761596231716) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490077) (lf 8191102048734865047574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3424597) (lf 882795692287361060) (lf 1597579)) (node (lf 123708011454609) (lf 85765396955164) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899512387) (lf 7822320312737077985344) (lf 4899512387) (lf 4899512387)) (node (lf 131407143526567) (lf 6493929528659879837704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 3219847) (lf 882809986475393086) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 9150620974244193681436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 1053968763756265558) (lf 1663051) (lf 1663051)) (node (lf 1949872) (lf 999873890375827464) (lf 1949872) (lf 1949872))) (node (node (lf 14161207443) (lf 126450682626059) (lf 14161207443) (lf 14161207443)) (node (lf 26941055115281) (lf 819749693805723692) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995625029) (lf 1103509461987557396) (lf 51132995625029) (lf 51132995625029)) (node (lf 3252619) (lf 693635711844433940) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 123158187737095) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341467) (lf 981890277923356724) (lf 12819341467) (lf 12819341467)) (node (lf 14832853149) (lf 134701583630378) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 6272613645666841002010) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 909828290939273254) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1008900885000323100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 1008926176184057920) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500754985) (lf 6493992579054663139336) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 100064618266635) (lf 8560289158177139441734) (lf 647215)) (node (lf 24741897609229) (lf 116553870114856) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832722061) (lf 1103469878763061256) (lf 14832722061) (lf 14832722061)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 123156845395979) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 9150404810258172526636) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 1103512760656707606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638229) (lf 1035937874518523976) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 1053958868151468084) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 16443179096) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 882790194729222170) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3424615) (lf 8781695105466144456742) (lf 1237127)) (node (lf 56627600613411) (lf 819740899860201500) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 1035937872303800392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535279146) (lf 828755799051681800) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 7600842271574581133446) (lf 123155772399644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 954868679756480552) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 1103464381473275916) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 693631314334793740) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659209) (lf 15032811527) (lf 10134659209) (lf 10134659209)) (node (lf 30239992635415) (lf 954857684774584364) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 1103490771094913056) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 1044916484390387732) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 15033491542) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 7379562420672666271798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 134703462613062) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 792723699739787300) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 128657893703691) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 123157516828726) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 6051162634893771505672) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 3473779) (lf 107764488273988) (lf 1400971)) (node (lf 26940786663433) (lf 8634031075386093895708) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1035951073825439828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927727) (lf 7305793433487435923464) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 109960491499560) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 126450683002920) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1103472078591655956) (lf 6107619411) (lf 6107619411)) (node (lf 16376365244) (lf 882782498684698636) (lf 16376365244) (lf 16376365244))) (node (node (lf 87421711769747) (lf 123157517230134) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867162) (lf 1103490771497566246) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 8560181053094384680996) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 5704818693) (lf 8486403099391829803072) (lf 5704818693) (lf 5704818693)) (node (lf 131407143297191) (lf 8191029983444245594120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 891820483728162884) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 864785690750451752) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328519692063694858) (lf 1053965472737607770) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974931) (lf 1044909887320686600) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 136347495235595) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 981879282806980652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076821) (lf 1103473178237517846) (lf 51133264076821) (lf 51133264076821)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 1035933474257109003) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819259563) (lf 1116998268757737524) (lf 12819259563) (lf 12819259563)) (node (lf 1810645) (lf 1103489672657010736) (lf 1810645) (lf 1810645)) (node (lf 3260715) (lf 6125057707475405668378) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 1044936279760633894) (lf 11074117765)) (node (lf 29140078370853) (lf 864776894657495068) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 1035951072483262528) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047028777) (lf 738665111585325064) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302673) (lf 85764591550471) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292772) (lf 126450682724392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14765605004) (lf 1103478674856214536) (lf 14765605004) (lf 14765605004)) (node (lf 1108019663920054450) (lf 8191020978444014092300) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447049751) (lf 1053936880133685292) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499315) (lf 8043645201829859950636) (lf 1499315) (lf 1499315)) (node (lf 48934106587207) (lf 1103475377529241626) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 1117002667811340360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592311) (lf 126450683002932) (lf 4362592311) (lf 4362592311)) (node (lf 122610177917086) (lf 1103489673596534846) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424565) (lf 738678305724858400) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 101166881570864) (lf 40134926016521)) (node (lf 56628540203047) (lf 8633895967397272535068) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 8486484168583169130568) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 792708306576998408) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123788) (lf 1035933474257109032) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1103473177566429196) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 7305631306099873546252) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 126450682724359) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503578646) (lf 8634031084182186917932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549287205854937160) (lf 1103473179177041956) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293463) (lf 720658409657204758) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 126450683002891) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 1008911881861595190) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315677221) (lf 1103512763877933126) (lf 7315677221) (lf 7315677221)) (node (lf 3473729) (lf 891800693055733792) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 747687703466000420) (lf 155653)) (node (lf 12819095703) (lf 1035947767908483083) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 900819986804178998) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603340847951921188) (lf 16442392656) (lf 1603340847951921188) (lf 1603340847951921188))) (node (node (lf 9740205152083120300038) (lf 3506539) (lf 891809488611885104) (lf 9740205152083120300038)) (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1117015866312949832) (lf 48933166964745) (lf 48933166964745)) (node (lf 129207784521898) (lf 891813890416492552) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 9060122664) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 123158724673576) (lf 3288719399) (lf 3288719399)) (node (lf 184723389923400) (lf 1103489670241091596) (lf 184723389923400) (lf 184723389923400)) (node (lf 206716307046488) (lf 828752500785184780) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 828750302433935496) (lf 128649974415371) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 1053936877918928940) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 738672807629848598) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3178833) (lf 891813892295540772) (lf 1597573)) (node (lf 15100813469) (lf 1053968763756265483) (lf 15100813469) (lf 15100813469)) (node (lf 15235326147) (lf 8486484158687564480566) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 5903624711100845686792) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 999907981276201030) (lf 9887652990688889487364)) (node (lf 57727112224777) (lf 1116978477548617756) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9150639019429028773972) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 891787498379329544) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 9060401192) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 1117012562409111592) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1103486372243030036) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 675621313334919188) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10671579283) (lf 1116992772475125814) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 123157516566580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1103512761730449446) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 8191246163922941165590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 828759099599880230) (lf 4630585349)) (node (lf 12013838499) (lf 1053928081825529884) (lf 12013838499) (lf 12013838499)) (node (lf 14295834821) (lf 8486457142587358347328) (lf 14295834821) (lf 14295834821)) (node (lf 9076843046387410583718) (lf 7305604282303086018568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 3383707) (lf 1044942872669454404) (lf 647185)) (node (lf 11745452195) (lf 123156845396008) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1117019166458445926) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 6051198665889813790732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 900814488306286599) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 7084369473998944649260) (lf 12953460911) (lf 12953460911)) (node (lf 12544182333624451366932) (lf 1103489670912180246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178761) (lf 828752501322055700) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 1116998270033264704) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222497946) (lf 1035937872303685684) (lf 104466222497946) (lf 104466222497946)) (node (lf 6376087631) (lf 1103503966308384816) (lf 6376087631) (lf 6376087631)) (node (lf 3440941) (lf 8560027925209495666714) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 882796791798988838) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 123155771719708) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007083520195) (lf 954873077937373256) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712016073) (lf 7305658325498614562824) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695883) (lf 819740897712504839) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 100061329932328) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 1103492968507588616) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 675616915825278988) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 105557411659787) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 7822320301741961707564) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 134700509888538) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 123159530078219) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 1117012562409111604) (lf 12953575607) (lf 12953575607)) (node (lf 15101313184) (lf 1103509464806129726) (lf 15101313184) (lf 15101313184)) (node (lf 3408183) (lf 747685504979615776) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 828755800930730020) (lf 548871)) (node (lf 1318945) (lf 1117012562409111563) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 9150485880549023481910) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 134705073340504) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3285391) (lf 882809992917844030) (lf 1138699)) (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 123159530094676) (lf 44535120437257) (lf 44535120437257)) (node (lf 892973) (lf 999900281473581064) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 100064886702120) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 116554004594728) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252492816) (lf 134699570364428) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 828753600296828940) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165808402568) (lf 136348770959412) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802102669463) (lf 8634058105779951190060) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 134701180977188) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 828753600967917590) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3293521) (lf 1044936279626416164) (lf 1597575)) (node (lf 12953329809) (lf 1117019160754192486) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 1117015865104990262) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 666607517547266056) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 3506553) (lf 122058139484248) (lf 95118293082253)) (node (lf 10920940892388331929608) (lf 1035951070067343388) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044945627757707400) (lf 126458870415446) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927409) (lf 8781541966586139164680) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 15033491496) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 1053968763756265512) (lf 26941189365801) (lf 26941189365801)) (node (lf 981901281160872082) (lf 134700107169812) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 954868683447631936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 900825483422728244) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1103490771766001706) (lf 15101305051) (lf 15101305051)) (node (lf 3408169) (lf 8560289131788860375062) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 855785095410728998) (lf 4630683653)) (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 1035933474257289280) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032807) (lf 720650712538939400) (lf 8121032807) (lf 8121032807))) (node (node (lf 385031) (lf 3506559) (lf 1044943972181082182) (lf 385031)) (node (lf 1417261) (lf 100059182432296) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 1103463281693196296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 981879282806915083) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 1008906383632285740) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 134700241453078) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 738671708655091732) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 123158725189704) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548461) (lf 981901273039798324) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 134703463465030) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 6494019610548032061466) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3539301) (lf 91265371340838) (lf 319495)) (node (lf 94569074278532) (lf 7084369465202851627036) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 8634031099575349706824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 8560036922513145774088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 85771235803164) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 1053942375476805672) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1103509461182251016) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 828747003226963980) (lf 974935) (lf 974935))) (node (node (lf 100615985488019) (lf 9060401204) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347742228) (lf 8486403088396713525292) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 134702523744288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 891794095985967124) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 1053968763756265524) (lf 106115691372703) (lf 106115691372703)) (node (lf 876643) (lf 134703328460868) (lf 876643) (lf 876643)) (node (lf 3244351) (lf 101165807829024) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 828759099465662500) (lf 286739)) (node (lf 1297054836638056464) (lf 126458870415371) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 8486457137089800208438) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 614411) (lf 3359091) (lf 999903583229689918) (lf 614411)) (node (lf 26940786663461) (lf 9150485866255372320796) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 1008926177526235220) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960527) (lf 855758701360300040) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879587985) (lf 109955994943495) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 1053958868151468072) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 7305703363693911605260) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 954863182198259723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 1117015864433901612) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 1103475378334548006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 792716003695263766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3473749) (lf 891802891542118436) (lf 1335443)) (node (lf 8265006124671624773776) (lf 819740897712603164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5704818755) (lf 900825484362317888) (lf 5704818755) (lf 5704818755)) (node (lf 127008828350631) (lf 7305586267904576503816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537246853) (lf 3375485) (lf 891817185193279550) (lf 10537246853)) (node (lf 90068884478223274941366282) (lf 9150638988642703196188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1117019159478976598) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973810352) (lf 1044909887320621064) (lf 15973810352) (lf 15973810352))) (node (node (lf 12013756563) (lf 126453166161960) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 864785690750517292) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995624981) (lf 1103512760522489876) (lf 51132995624981) (lf 51132995624981)) (node (lf 3260675) (lf 693635712381304852) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 123158188318784) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685041835) (lf 123158187737140) (lf 12685041835) (lf 12685041835)) (node (lf 15101305045) (lf 1103509463463952426) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 828750302701420570) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3293533) (lf 101166210482214) (lf 11074084997)) (node (lf 1351717) (lf 8633850931400998748188) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 8486484164185122619456) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273269289) (lf 828752500516749320) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81605370723245044590002182) (lf 109960223064075) (lf 122052099637328) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 5771788328) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672909) (lf 1103472077786349576) (lf 14832672909) (lf 14832672909)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 14295408773) (lf 14295408773)) (node (lf 3557187619) (lf 7379562415175108132908) (lf 3557187619) (lf 3557187619)) (node (lf 1098995421161226388) (lf 1103469879971020826) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 747678907372978196) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 1035937872303685643) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 1117009263874179124) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 134705074077790) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326257) (lf 828752502127362080) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1368199) (lf 3457383) (lf 828759099868315690) (lf 1368199)) (node (lf 56628003282983) (lf 8043600157037493141532) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 1053952271081717832) (lf 1646665) (lf 1646665)) (node (lf 13355929156955920744490) (lf 7305676339897124077576) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187857) (lf 123155771523083) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 105558888153128) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1103466580496564236) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 6051252709085342334988) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376981) (lf 15033491508) (lf 12416376981) (lf 12416376981)) (node (lf 34638307581975) (lf 8043735273822407524396) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 134700912476192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 6272586621870053474326) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 15033090059) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 134703462678598) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 882793493264105504) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 792723700276658212) (lf 1106053)) (node (lf 12953329823) (lf 136354475212807) (lf 12953329823) (lf 12953329823)) (node (lf 5570617411) (lf 1035927976699150390) (lf 5570617411) (lf 5570617411)) (node (lf 108203214755541699262988326) (lf 7305541231908302716936) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 3506547) (lf 999906881764573252) (lf 1663115)) (node (lf 57727649128487) (lf 9150539909450900865052) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754491495030974873608) (lf 1053965472334954580) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13503516619794991923246) (lf 882780299124572168) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 116557292929064) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 128649974693928) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1103473178103300116) (lf 5839151171) (lf 5839151171)) (node (lf 7986864223) (lf 891789697402585100) (lf 7986864223) (lf 7986864223))) (node (node (lf 10671595675) (lf 123157516566539) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925158) (lf 900819985864507444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253801626) (lf 1103492970520854566) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 8191210135125922136086) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3408215) (lf 90165859713060) (lf 1089541)) (node (lf 3422855203) (lf 85767678656540) (lf 3422855203) (lf 3422855203)) (node (lf 11953868501719538221060) (lf 8633977051981774651456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805189808295) (lf 8559964864919107715080) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 3473789) (lf 891820484265033796) (lf 139275)) (node (lf 11745468587) (lf 900814488306286632) (lf 11745468587) (lf 11745468587)) (node (lf 99740291233317385788735498) (lf 1117015867520909402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 1071931485487562760) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 136348770959400) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 123156845461548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1103475377260806166) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 7305631310497920057364) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 1035933476740448320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819194011) (lf 954873077803057204) (lf 12819194011) (lf 12819194011)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 828752501724708890) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 1071957877524906022) (lf 13221601413)) (node (lf 3020234789) (lf 900805692213329948) (lf 3020234789) (lf 3020234789)) (node (lf 98530627489893313900199942) (lf 1053965470992777280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757367775272) (lf 8560027915313891016712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433745) (lf 85770966990876) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292748) (lf 128649974415400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120959836651660) (lf 134702523547656) (lf 120959836651660) (lf 120959836651660)) (node (lf 2040053) (lf 8559955859918876213260) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 1116987273641295883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1008911881190506540) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587159) (lf 134702523695130) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 116557292945492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 128649974693940) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 1103490773108179006) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 8560027928508030550048) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 101166881636400) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 9150404801462079504412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 8634058121173113978952) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 792708307113869320) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 5435957261) (lf 5435957261)) (node (lf 846771849111306380) (lf 1053947873035026472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1103475376589717516) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 720652911562194956) (lf 2039929) (lf 2039929))) (node (node (lf 10805747849) (lf 126450682724363) (lf 10805747849) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 9150539918246993887276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549304248486510664) (lf 1103475378200330276) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326231) (lf 6125057705276382412822) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 136348502523990) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 8486367065097252634678) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315726373) (lf 134703731048522) (lf 7315726373) (lf 7315726373)) (node (lf 3522881) (lf 87966836457504) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 747687704002871332) (lf 286725)) (node (lf 14966579351) (lf 1035947770391609434) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 1008916279908171830) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603338648525766692) (lf 134705073340496) (lf 1603338648525766692) (lf 1603338648525766692))) (node (node (lf 13490004101) (lf 3539307) (lf 891809489148756016) (lf 13490004101)) (node (lf 127005875298467) (lf 9150449837458353291292) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 8634112164368642523208) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071985919098699946) (lf 909828288926007304) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5436088337) (lf 3489988619) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1035937872303685672) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 1103490769752735756) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775456441) (lf 7305649320498383061004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87970997764232) (lf 128652189450292) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015777091735) (lf 1116987273641639980) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 1103490771363348516) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293467) (lf 738672808166719510) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138823) (lf 3211601) (lf 101166076264484) (lf 1138823)) (node (lf 106113677893777) (lf 1053968765970890854) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6051198663690790535176) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 12348751952) (lf 9887652997286160605194)) (node (lf 57727649128457) (lf 1008926173768138780) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 123159932780630) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 891787498916200456) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 9328836648) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 126458870415400) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 210014103650366) (lf 675621313871790100) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120407194820755) (lf 900825487650652224) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 1035927976698888244) (lf 12953526455) (lf 12953526455)) (node (lf 6241869853) (lf 1103478677137915946) (lf 6241869853) (lf 6241869853)) (node (lf 3260711) (lf 8560181045397803286550) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 7305703377987562766374) (lf 1409392645)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 8634031095177303195712) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 693629114774667272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 253963) (lf 3408255) (lf 1044942872669519940) (lf 253963)) (node (lf 15772016811) (lf 1035922479140667432) (lf 15772016811) (lf 15772016811)) (node (lf 15772246211) (lf 1117021365481701482) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 6124985642184786214924) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122309) (lf 900814492802809900) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 7379517379178834346028) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200348022960848916) (lf 1103490770423824406) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 7010501419716539875348) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 109960223178824) (lf 88521223397517) (lf 88521223397517)) (node (lf 103366039781530) (lf 1053952271081603124) (lf 103366039781530) (lf 103366039781530)) (node (lf 6376087583) (lf 1103509463866605616) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 6272640667264605274138) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3424613) (lf 882796792335859750) (lf 1105927)) (node (lf 11544076450) (lf 1035913683047710748) (lf 11544076450) (lf 11544076450)) (node (lf 127007486189767) (lf 8043735289215570313288) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355080093896) (lf 7453232278088559411208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 819740897712504843) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 981884780365135912) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 134699301863432) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546515) (lf 105562444922932) (lf 10671546515) (lf 10671546515)) (node (lf 169328347856932) (lf 900814489246040108) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 1103472079396962336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 882786896194338836) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 123159530528852) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 126458870415412) (lf 12953575599) (lf 12953575599)) (node (lf 15101296800) (lf 1103490773510832196) (lf 15101296800) (lf 15101296800)) (node (lf 3424567) (lf 7305703374689027883040) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 7010528450110397169700) (lf 155659)) (node (lf 35736342749213) (lf 1117012563684425818) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194305052832) (lf 954863182332723254) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616135) (lf 134705744511064) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 3309935) (lf 891817192172601406) (lf 106507)) (node (lf 1035927981061849222) (lf 1008916278163341340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 1035944469373567060) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 1044936277747367944) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 105562176487464) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 981901273039798312) (lf 7449468971) (lf 7449468971)) (node (lf 184723389874192) (lf 1103503963892465676) (lf 184723389874192) (lf 184723389874192)) (node (lf 136905574121656) (lf 747674509326467084) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 101165808386184) (lf 864791193073483830) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015642841255) (lf 9150566939844758159404) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 7010510428015306260502) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3342673) (lf 1071957877390688292) (lf 1204363)) (node (lf 15100813457) (lf 1117021358502264843) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 8634112154473037873206) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 6051207670890045292552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10537279629) (lf 3539321) (lf 7305793463174249873470) (lf 10537279629)) (node (lf 10920940892388331913224) (lf 1053965468576858140) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 127556839325832) (lf 128657893703766) (lf 127556839325832) (lf 127556839325832)) (node (lf 1949928) (lf 909801897425715208) (lf 1949928) (lf 1949928))) (node (node (lf 10403111059) (lf 15032713227) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 1117019159478976552) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 134700107235348) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7305604288900155785236) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 105562176667712) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 954868679756480564) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1103492970789290026) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 6051252716781923729434) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 882806693175001126) (lf 4630814725)) (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1053947873035206720) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 720650713075810312) (lf 7047274569) (lf 7047274569))) (node (node (lf 385055) (lf 3539327) (lf 999907975236354118) (lf 385055)) (node (lf 26941055131685) (lf 105557411659816) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832722117) (lf 1103464381204840456) (lf 14832722117) (lf 14832722117)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 123156845395975) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 8486322023603420708908) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1103503964563554326) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 8560027921910960783380) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 123158725222472) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 123159530078260) (lf 1548445) (lf 1548445)) (node (lf 123710025195679) (lf 134703731900490) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 828755800259641370) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3359079) (lf 999890383050244134) (lf 581639)) (node (lf 11544076420) (lf 7379517370382741323804) (lf 11544076420) (lf 11544076420)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475786) (lf 8781397851398063046664) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695903) (lf 981870486713761803) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 1116992771199516712) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 1103512759717183496) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 7305604284502109274124) (lf 974903) (lf 974903))) (node (node (lf 819742003734659206) (lf 9328836660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 8633977040986658373676) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1103486373048336416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277077) (lf 81369766690836) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 1117009263874179083) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 1117019159478976564) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 1103509465208782916) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 101165807894560) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3424585) (lf 7010555471708161441828) (lf 548883)) (node (lf 1297071879269629968) (lf 126458870718566) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 8634031089679745056822) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 5682227753418909384712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3391859) (lf 891820490707484740) (lf 1155211)) (node (lf 22542605918217) (lf 1008922875233206300) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 8634058127770183745620) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960495) (lf 855758701897170952) (lf 7449960495) (lf 7449960495))) (node (node (lf 792721505079361672) (lf 109960223064104) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 1103466581033435156) (lf 5704933443) (lf 5704933443)) (node (lf 2007229) (lf 792710505600253964) (lf 2007229) (lf 2007229))) (node (node (lf 10404368996933625331722) (lf 100064618528822) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 135802505322647) (lf 9150620983040286703660) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1103478676869480486) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 8560081966206000955414) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3490133) (lf 891802892078989348) (lf 1597587)) (node (lf 1335331) (lf 864776894657396764) (lf 1335331) (lf 1335331)) (node (lf 5704851525) (lf 8043681241621995257920) (lf 5704851525) (lf 5704851525)) (node (lf 135805726941383) (lf 675614716265152520) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11610988677) (lf 3391869) (lf 891817185730150462) (lf 11610988677)) (node (lf 10994736874783114616842) (lf 94561490010152) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12175256455500754599946) (lf 1117021358502264918) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1900720) (lf 1071931485487497224) (lf 1900720) (lf 1900720))) (node (node (lf 14161240211) (lf 128652189450280) (lf 14161240211) (lf 14161240211)) (node (lf 35737416572945) (lf 900814488306352172) (lf 35737416572945) (lf 35737416572945)) (node (lf 46734814781461) (lf 1103469879702585366) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 6051252713483388846100) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 123158187737099) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685041819) (lf 1035933474257109044) (lf 12685041819) (lf 12685041819)) (node (lf 1843421) (lf 1103512761998884906) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 7305631313796454940698) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 101166210547750) (lf 13221568645)) (node (lf 2751766563) (lf 9150359765465805717532) (lf 2751766563) (lf 2751766563)) (node (lf 56630687899719) (lf 8634058116775067467840) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 7305649318299359805448) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187979) (lf 15033491467) (lf 127550328864848) (lf 1187979)) (node (lf 59926403915789) (lf 119852807651368) (lf 59926403915789) (lf 59926403915789)) (node (lf 14765605060) (lf 1103473177297993736) (lf 14765605060) (lf 14765605060)) (node (lf 1859763) (lf 666609716033650700) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 1035922481624170540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 7822284272944942678060) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1103472078994309146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 747678907909849108) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 1035937874786959432) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 119852807929908) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 134705745166440) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 7305649331493499338784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3539303) (lf 891813893100847152) (lf 1630343)) (node (lf 56628540153895) (lf 1008906382558543900) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1117002666804428872) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 828759097586614280) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 1035913683047514123) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123812) (lf 981890277923356712) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 1103469879031496716) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 6125039685380314759180) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764233) (lf 15032811531) (lf 10805764233) (lf 10805764233)) (node (lf 11437260579116744491030) (lf 1008922876306948140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882121) (lf 134700912541728) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 7305631311597431685142) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 15033524310) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 864791189785149494) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 1103503967784779846) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 882793493800976416) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8560081973902582349860) (lf 1138821)) (node (lf 15100813471) (lf 136354475335800) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 1053942375477067830) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 630578719991365640) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 3539315) (lf 1071964475802632260) (lf 1155085)) (node (lf 57727112241161) (lf 123155771998236) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527523827993837576) (lf 1117015867118256212) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943847) (lf 882780299661443080) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570207763) (lf 116553870016523) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 136347495612456) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1103475377126588436) (lf 6107586627) (lf 6107586627)) (node (lf 7449862207) (lf 891789697939456012) (lf 7449862207) (lf 7449862207))) (node (node (lf 120407194837147) (lf 123157517262902) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 954863182198259764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 134701315129382) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326241) (lf 882787995705966614) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3178841) (lf 999889283538616356) (lf 872488965)) (node (lf 2886000675) (lf 981870486713860124) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 9150485886046581620800) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394310) (lf 5903651732698609958920) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139271) (lf 3506557) (lf 909834882237677636) (lf 139271)) (node (lf 11611234467) (lf 954857684640038952) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 9150621008329054142554) (lf 13893198019) (lf 13893198019)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 46731190509587) (lf 94561490010123) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681310224) (lf 1035922479140732972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 1103478675795738646) (lf 51132995510293) (lf 51132995510293)) (node (lf 3514795) (lf 720657309608706068) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875818004) (lf 1053947873035026443) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12013887643) (lf 109956934729780) (lf 12013887643) (lf 12013887643)) (node (lf 1810589) (lf 1103492971191943216) (lf 1810589) (lf 1810589)) (node (lf 3326251) (lf 7305649328194964455450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 7305766428382346068006) (lf 11074183301)) (node (lf 3557105701) (lf 954848888547082268) (lf 3557105701) (lf 3557105701)) (node (lf 98531217785703672605851654) (lf 1117015865776078912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 6272640657369000624136) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 85764591550475) (lf 1695889) (lf 1695889)) (node (lf 11068532857727317475340) (lf 136347495333928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14765555852) (lf 1103486371437723656) (lf 14765555852) (lf 14765555852)) (node (lf 2007253) (lf 8781316788803793485836) (lf 2007253) (lf 2007253))) (node (node (lf 10256777031044682629126) (lf 1116987274916986924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 8486367059599694495788) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1103486372645683226) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 792714903646765076) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 116557561380948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309039) (lf 136347495612468) (lf 4228309039) (lf 4228309039)) (node (lf 15101313244) (lf 1103492972131467326) (lf 15101313244) (lf 15101313244)) (node (lf 3506485) (lf 828753601639006240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3391851) (lf 1044936280431722544) (lf 9740205138888510980100)) (node (lf 88859811084653856798556166) (lf 7379562406379015110684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 9150566955237920948296) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139978) (lf 8560081958509419560968) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580074636) (lf 954873077803057192) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264484952) (lf 720652912099065868) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12416458901) (lf 126453166161972) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503480342) (lf 981879282807259180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549304248486494280) (lf 1103478676735262756) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 136347495612427) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 8633941017687197483062) (lf 106115691389105) (lf 106115691389105)) (node (lf 7046996005) (lf 134703731114058) (lf 7046996005) (lf 7046996005)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p43322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35293fc4810a0d49f6137827e912f22e444b86c4a4f701a414b804300f949e61a4840ea4ef487c3e85275a3ce0212939c0ff05360c148e85271911a1e7410a526f87ee0cfa8e8c069240221743d4827d002a001c8e8520180d21d343bd9200a3ef47dc14147ef911a1fba936d1fb0f051ef642e87bca4d70c74355480591422012934c26704d6499e12182fa902b1fcc40a526590ba1e1a3d0c7a101a9498e02d926185d6497e12182648ebf1d7c06a525d863a1aba92dd23f07f94966087834ea4af0d2417d51e58482479292ac06901ee028403f9253a43e1d52928c12102b946de03a91b6a49f02e417e42b381260aca926c6a50d5d460619883fc8f5f46043d7524b8276061a924d1fb0f35491e41787f30eb51d663de885d0eb14916274850ca487043c178834ea423025c08782f12421490611885e6a47f229c3fc523d86320a2a91dc70124731c4c45288b9116d1ec644987b0a37f03548df807e8e7f1cfc41b51b7863246da91bc2250bcd48d63718700a4670ca43595231918e212e45c884aa45f170c5ee522d865648ae325868f0d61229e45488a68ecb1d9406a4831917220c2914c64d21fd47be08691ee9187231446191a2a44f0cac35b52258a02175a39dc10b0e7546f606d80e12379476e19586b28f6f03548ed87b68f6b22c43da5223847e185c14247a591421e92910c79b243f22843a4521780da0a6c90b521d80d603548fc8164a4370d9c90cd1a10e0147fe3db91ff0675485e020807c8ea722cc3a951c1a3820cea880c6c50e26440444a47438e861c9290ac7432345484e30291c98d8a4724431521180b602ea902c09300da08fc90282b5241f1e8c906c8b30f6d47de8fb87a4a3e301b490247a18eba22c43a8473b812e014405d4739902a035439d87668e5b1e843d4872d0e721d1440991f0a4171d8406a473381aa1d743b0872d0e661d1440791f1a3e20202904c8a1101d481e3d4885d1025481611f827ea407106c2b48462a40301f4002815ca3ff22cc3e751fda3f2035239bc73701a947ee4508776a3f31ddc8fbc8a10ec11cde39b8762a3eb04048f9c0d50eca0cf43e9c7390fa547c6004845ea3df025c0e891bca3db22c43b951eb80d6010c07f91e980fa479e06a91bfa37e1d128f2c32500ea0e141454785911a1e123bcc53d19191cde39b877902b947368e687a0a3c707ac0ae51e191621e828ead1d50ee51e064598780a3bf13e42ed480b9162202a8eec0d5233a1d728edc8b30ebd476606d834ea3af03543ae91d58e5a1e5c10a51d38ef222343d351d182ba01f48e7c773239b22c43a251cb8f321dae459876aa393231444a512b813a44aa8e3c7390f514716463887f917221fa137c7a901aa1ce43b2426784ce008c13751c3847e09f28e0c0d50f9a46fe458875ca37b016405d51bb8c961ac28dcc075064a46de120828aa36b43c437f51b380ee107c23751b1804a00e413251af8e461d0e4618743116b22d438951ad89fa176a87ac6e321e946ae32586ae8fd71b7c22285bb0aa11d063a087eaa353092c12686daa2bf0f4c2df915ea34f1b741d6870a8e7f1cfc45651a58dbe1c6a8d1c6e30e49468645287d991721f6239ec8a70e7a1fe41fc519f86560fe28cec72d2337209428451998de2115c2b550eb8df21b7487551978df21b741d4870aa32b1bac39251738dba45ca8c9d12f0075464602d8268a31f1bbc392518d8fea1f8e46287e2a31703c42ec5107879e441a8c4c3cf230f1b7488351858cca1aba8c1c5b30e351f6e3ed83fb23031cf43fc517f918623143eb517d86d244c638991310fb545ee2d8871aa2f30d4c13b8378913322643624833915220ca424c849118a1e2a8bbc8c5109145d642488c5114545ce32f8708a2e304541a7516f8dba1994384516d8456179a8b5c73d0fce0dea41dc8c5107545a61e183c506c20b2a8b3c78f22cb22a43ed5163869a0d1407951618b7e02bc11481daa2bf089c05781daa2131b24884515d863e0b2a290c5150a42456e21e801b100222c439551598b62132426b51578dde0f6c1bc51558ae6454e2898540a2a3091412183c6a29f0f0c1e3809b04860c84165514d813a13dc21384cca297452c758847f1d4d452e89f8eb509063a928a4c33b0f4222c43e65147879a0f1a8a2c0db01be174a8a1c4fd040e174a8a0c3d10e3544fe24a847d1d5511ae03b846aa27b0024002800109ca11f42b1845d02be44ee4089139911a1de289bc46d0c57188431586daa26b0394075803aa2671c4c4339131915222ea897c245048e1b6a896c07709ee11aa895c4f9099944a603b87090dee11ca893c6af0d6e0c74892c50101e5448e096852ca24316dc26d511f83fa174a88ec4e30a15215e4588856a23716dc26f470f8dba1c3a88cc0ed0469445e03881130115445603884a701151756283880b116220922e8c5d501de1742889c71307f222dc45c87f6a2231b2c887c5bf221b0f5438d510b8d9644261e991078b7e1c6a882c58722071c4c4249101918a22d287fc7010c0a43f645288659172219287dc6cb21f316dc38d50f78c76438287ac70121e71c8c878c8a321df231446150ed8da21b2c875c3ab0e1543a609b81aca1cf1ba438150e58a4a149c01d50e38e061af41b350e184920c7c14950df8a36161a61ccc4b0aee30e286ecc1b0aee301a86dc2770551) (q (ReplayFast.packedGroup 6 0x4d5617990f8a6a713a4430535185e61c6a9a7c3f3269b0d6c1e3534b87d203ca9a4c20922494d1e20a845ca68b1a840795343824e05ba9a0c60d08d94cfe01b846aa67b085499dc0a30ea61e6299cc42508994cde13f801908bd4cd627e8472a24b0ca4892533389fa11c2998c76d0ea94cbe20f932d89fa11aa995c82f0a1d4ca62dd8552a64f00e4135532586ce1f643fb83f8a647128423553218c4e11ca00dc15f2272006a17ac2f50e354c7e20f846aa63321843b38745102a4c6298ed2830a1d4c6e24b8084a6330204004845ca62f1b7438d53158ac20854924815ea627057c8f68768a62315a40b2530f8a7a0522986c41f08e54c2e3e9833ea613183423953078b761c6a982d21f01014c0e20f846ca603040424b9244a5ff1cd43eb52fd882a117a97dc4ff01e54be63d28828a5ef107c250844ca5eb016c08682f525e7075405d52f186520fca977d1330c114bb624b850ea5d7107c22652d7a5ae01f2938c0a124e21d5a974c0a10eb20ad295dc7130ffa0fea94fc5b70469109621284230db54a660f78860a52f01f4948d1cf23c54a1e1b3928186f249f63f187d6a3ff0c0c167823b23fe0ad2939c74724df1d4c05152558b7e075438d5223a3861e8c903d20d05710e8e8e187a72272478a1cdc39b0da60e8a902d20708bd1d8603a87608b8b07d42e24777811e1dda901c06d24f947de03691f68a43147c290513780ee44da39cc4eb0e711cb6037872ca3d707948f5519d82064a7a8a5c4e70a1944fe183926ea2530c4494c48c580de488a460c4ed240522fe0479254917b1b7489448bb8c96452a45ccc3918bd22ce0f2919c916301c495d476380e21d8a3d0c0770f4122a60f2928691430794939489f89ca4a4244cc08f252d224e18592049123017c132488f892e44fa040c069010101f6034807c810701a4041407f80d201fa042c0690109064e048819284fb01b413e40a5811e029215ac093056906560488194833302440cc445f80de117a050c08f014112e604a84b888bb01bc22e446380de118a230c06f08c10a060368280850b01b4142427f80da09fa141c06d05050596035816482bf01ac0af416180d605820b1c06b02c50576035815c896f025425b44bb812a12ea051c08f0145029e04780a68573024c15c44bd812a12f215bc093056d065e0488196911b22a444c4873915221ca40bc8a9102d1f9e45487e690cf22a443348899172227a3e1c8b90f851e3645c878c8e63228439848439142210a3b6c8a10ed9218645892808e5722c4395481b916222223ffc8b110351ff63ff87fc8fc31ffc3f047cb8ffe1f2a3d9c7ff0f651e563ff879490a32184428483790c220da3c9c8610f25220e449888290eb224c43a481991262062434c89310d11cd6462873490fb231443e486f918a21ba3f9c7f31121217e3f9885e908f1fcc423482f8fe620ba404c7f31011217642e888e90f7217443d485b911a216a422c88d10891e76446879c8e5f22cc39748039166200a389c8c10e2522de45f8712913f22dc389489d917a1c4a44dc8bb0e251b1644f86c4912b2274362485591361b1239ac8950d8916ae42a85aa80371cd400d47318e62006a397c72f00351cae395801aa5cf07b418683e2a38701b48e151e3824201ac8f152e583c64b9291ec0752479457604d915ca1ef01d487b428b80ea0a2a149c07505250a3e03a828e851b01d4146429180ea0a42165c09b05951c2636e87088aa71b7c2a9446d80ee11b20b7c07302dd02ee04b80ba8ab31b7c2ac45558dbe15522a8c6df0aa1155e36f8556811701c4045470d8dba1c32385c6dd0e1543a604c90e8835b02640d6446f80ee11ba238c07708e145ce37b9172a25b109c896511780aa445a870c07521c14b96048811d0362064a971c5f700754b863ee87c791261f1a3a4c74911421f4493752178202485a96fc3d105ed4b76183810507ee0ce296dc295067549460f6806d06ea494296cc3f706794b5e3a488a10f36085296ac8250a1517162e185c5243911ce03b8472a5a707f42ed52d183fa1762932c3cd07891fc642e87f08f5349943d448238fe6208a967c7510eff22c43bf519d823605723b9d19d0ee54b362718506a597097c87f52c983ce041c8ee52c783f203ca962c24104d54b0e1208268a583036c06f85da8f6f1edc15c52bf86461aaa95ec07100aa022a95dc0510ec7198404540d58ec6035295cc17b07494a16089802b00461e86252808a8eef1e84052476f911a1dba3b0c06901aa01a43b088a10eee4a140ae52b7859a0cea109c3f704254ad6049921ca56718bc35752b190161d1239cc069012a1ce494752af8f022032956c0972557027426d51f7a3ee03528e1c30b23854aa6406881d91662072953c09b062e03ca3aec06901aa1d7445887450102001c93e52a5869603ca951c069254547e606a91f902bd203e06a875d0ec222c44508745101e4a8e03f800908b9133604e84cca54301d418c80f2a53f1234283529983da024494c528980d24a2294ec37523a14a6e28085daa53304841ba921ca51b4a342665297807e029294ac3a502f20e72949c3190d654a3e271806908364a3a948c069251f120422f528ba5160352946c02d01e54a2e3b0921f01014a26004807e8ecf1d9c06a528780d2057a942c36f05154a0e90f88288e6701a439952818eba) (ReplayFast.packedGroup 6 0x47f40b153ff8ce20f5c15883c0a7eb45943fc53ed87ca0d6c1e053d18b7e02e40ef5213a1de1c82876c231145716d42f34a1584ee4132502c5eb0c0927a62af854292ab21bc43148f78bd6484a46cc5b90bc121362da85508a8b15145028793011e43b447b8091038208344288a1527a2179a2a2c95513d2285450290ed11ee0244047854510a61e549ff45458a8a28ac42688d9011a4f442f3866527e925569f68a15109a1a344aa83cd21f61faa9f6c8b7140b43b447b85a90b4e27a450285230fd62132876ca150b7243b29f5c5230fd5275619083f29343148c2a8497d884e11b2466c795038521364d0884d0a8a4c5c515484d8e32501c466813b13aa4fb421b89e90aa24fac426916512fa0db41e6826112a94fb6466813b12fa4fb41e68954a817219c4405407a80e25544d085451456502636e93d8a80f2334218813b12fa4fb6346808f0126098416f87c522ca219c1b586c10c114ef636e910c93f70d4c3f08366919b26842a28a2b0dba1c6c46683cd0d1a2552466c5451456275446689e913421b7438d93ed13f6144c2b993fd0a860f3c9de88f6a7fb20dc45b53f9841a17829f6c5a911ee43b62a28a2b13771b749e549a18b6e2852466c5bb126628142a993eb13f621442e188cd0dda1b442a28a2b21da1c2c4d083ad13760f6c39249338b5e148c2a945458a8a229449992349a571a249e14545909615149e88a148a8b4ff43468955079a212c2a28095011e4fe450293ed280e27a438d8d2b1a1225f405c814511ed501e9fe868d12aa50161e691a4a7f3024404a93b727f14ff64448a1510964f449fe8a050b4a169c4f488f70dbe4f2a9feca1510964f442a293fd11ee16a44f493eb0aa54ff642593d1079e1c6c36593fca7d7024404a85110a464fac502458d8b861632a01c5230aad500605c84dea7ff4ef40e153fb8b6202e40d181dca7eb1adc9f9c1150bbe07f489353f186a60f6c1bd53dd913a220c33a53cd90fa1f02512c8a527c115169f8851127ea4f749e689e927e62814388813b27f62294418887f0a8a4f0c2189159144924ce32c8932a7fb21fc9e18a25034613242cf53f1a7ba4f344f485a911ee28549f98a050b464fec45190ef03464fc42cd85c123454fee9f093f5a79a27a42ba89faa79b4fcc50285230dc6054c9e687010fd6195c4ea53cda7ba23dc9f98a050a461b7c2d18711027602440478093114a228c3c687c310fe43bc0de871b079a255416e93cd09924f0c51253cda7ba4fcc50285a30dc616642e0872507ee4f329f9d3dd0b4e169447b815313d14fae2c685c313f54f7609d8091011e28549f58a0527e64f740e188f712fa16e41e793f527f346944f453f58dc6024404a93b7109a4594453836d0bfa1c029eed3eb140a04ec04880950f1e4f743c553f3a7d6281409d8091012a22d444d93dda2ee45942c586c327b94fae9f993eb142a04ec9fa53f78586451a9fac8b70f2616b4048808f038623dc9f881a3242a17042cd53f382761b8c288852313d227ec456c575115a150a9f5ca150b5a04ec048808f27d61444365852313d227ec2ba854310721e540e193cb11ed4fae50a85ad02764fac2cc93ed8d124fca9f5c5c10dc64fb4463872507ae1c8434785cd0b9e16b446c808d0122023c9f888f703861e3c8b293eb27ea165c9fb83c10d1a255415e80f3016244829fbc3cd07722554341868b14494fd62cf83c3079a255434593f3899228929f8c3d70b5a0f3c0d183c327df1b3438d53ed8b9a173c048808f0f1a1f640e188f70346236404683cf27d60f0c1e3832122c203ca9f5c35127b94fa61eb83c2a7cf16c42648598a7cb16cc0d1859aa7c71a3c35748ad906e22b438153e18dc61c0a9efc8a50e054f761b4897ca7b7148c2cc52a586864a929ecc3cd0e354ede2d293b6a47f48fc1fd42298452086c07953d782a6154a9eac14503854f4e441889ca7a3024404a85a30b5a16d450293b713d14f3e1618680a79b0f2c4dd53cb879e1c6a9e4c2c307814f1e1a486b2a78b090c16553c3812a024c9dc53c1914e22029dfd2390e054eee9dd884ca77b05144be53bb914e1c0a9dcc5ed0ce94ede28a858aa76b01b44099209238e482c008827ea767025c08680f2a763008413253af8e32135a9d6c5b10b3d215643a8854a7571334210911aa753017c13553a78836121c9d2c45f25634ac4040459589fa07dc9c885950452174a9d1c06b0ad2230489d8164a743011c03580f9273a22cc9cfd1ed0ea14e760db80a0a7370c1c1fb83e2a733011408082a7092602029cbc5f10cfd4e56022847b08be4e4e958807ea7231654874538f8c1e1a729c6c113222b015c88a538b83e20dd40ae52e9861608fc97453898e8a0202937d26f0f454e1e185823f06ea488a9c2c04301014b8e2fc92e28c6f00dc095812d08e618c631886370db54d5e01f9356a7070a5c8e1442b885610a436d47b781260c343db53818b6e135a9bfd1cd04fd49461ba925123a609f29bec2f303ae1cea9bdc31b022a100c1a753798a2a161a9bbc75701454dd68a8826aa6e708e493d9371a39a09f29b7c4a108d94db62738860a6d701cc10280f2a6d306dc99e4405880a1c6a9b3c49726cb01fc9b1c74f26c320bc286535f8d421a0a9a6c3f3079e4d329aec31d069d4b1e03992c6a6b749cc03f53598bd618229abc7510145))) (q (ReplayFast.packedGroup 6 0x1c4716847d1c5554ae40892092272482c007815eaa531f743d882aa9cff17b434486049cdb39fc73655278bd6180aa92c311253926be13f836f135d4cc681e829720d9191e3ec836c8c87191c36786429f6f00b400e844c9df706dc9984eef9dde3edc0da8efa9ddf06dc0d88eeeaa471b0c35e856aaa4347b40ae551f8dc61c82a8ec4c90cfd546e1ba831123f94aa695484b6aa33106c25b4e3f83d6511a712d1070359388e4528e198fb20d9a70bce171c4a38540d98e229c2f385c70c81b51c7d385e0db81b11c2d545e130868d0c154cc6051933102914e9600c80072749542e1a786b6aa070f3ca8554a18d1a5282992c5132331433e1e88349082141c632f95189d331be41d4870c86e7545c74c837300ee01d4038801d00563ae483890cf09024c9414b826b20814c9603b807126493a6674c892ca64b418448b4e99a1d601dc03890611d313eb61a993249d333eb41b9807700e23a6423e84972a2e3aa29cac5631ef9432e20a9394a15b097c4b14fad80ee01c47d690618cca12ba823d0030542411a7d6c373139a3e9603b807500e211f424b8e649f3b27342b989f286e7545c1b94f9b852a0a5c73e4f93a90e0d9a71dd277067526be073807700e63ea486483750c2e42e497890d886e743541b989971f3601dc03a8073135e3e4c7d28485075638ec48b8e99932645cca814e3b80e601dc7d280751f26265c3328fad0c260a7c8b9893093f3266c5098277125926be03b83730ac6432a4cbc07700e601c475c8e3b0ac63aa21b9cf9b01d2039c8308373075a0eac1f98e99132d0dce7cd906106e60ea4492899704ee45cc4fc437380e63e6c07480e7135e0dcc1d583f3132e0f6c7ce4373935e3e6c83083ab124a265c4b6829b052e0dd41b99324a0c303a40738075075a0eac4d783f3132e0f6c8304f9b80e2545c746951700e601dc03a90ad214a3e6c82c84850ac6271c8b786f70df254664fc899704ee2492a8bc0eb01ce1762a8ac28523a6059274cc07300e238ec1ba8e98aa270f6c8c7951187f2543e3fe88ce9cff0a5473f550d87aa02e417f53d187aa4f42a85c5b303460762a84c29d1ca5541e171834eaa0b0a6c14b9014aa0709dc4e95501803a00ac13554ff8e2e51aa951c74b10221204951467d8cf619f431f539b83ce4e6aa7ec30524051cb6396827ea9f71b5436c8252a9f30b2ca7bc35b29eb0f341e154f3882a11e422e54f1847253be189827ea9db141c982d305105153ae27f846ca9d318bca2654e78d5217c431f54e581be03743554821a3520a2a3acc4b90d3a2174410419385a253940c98005002a1d62a72c7870f0a1ef43ab82b3000e0282a71d107017553862c281988eb30c0c3ac54df80d607cc3b254dd821a071c05d54db885e1b6aa6cc30b0509535e18c82e704920b2aa6ac13302dd534e0f88164a99f042c0454333812a19b411f833304fe533c3d543338666534615a87bf299f1fcc34e4333866651fea3f869ca99b08cc2f1422984522362a65c89d110619ba9f6c3cb27d95326259866e9e9b01cc0388231030d3c867a48f4d0ac63c82a63c075051a00c407954c5914a219430154c390920702a60c3cb0e3552fea438368a97b1b041b554bb886e52e62f68602a8eb1aec35e9474a96f1af438054b583f65092a59c86310fa19baa58c3d501720beaa57c68d04ba0cc417054ad87b60feaa55c86d0f660aa2a54d04320a619b482e54a7807e1dda9bfd37f0101525604e809b292952962dd84daa94726340a288fea9430974305549f80620a2aa4ec6650e19526e2db92ac912b2254a4cc8370a81525e2df84daa92b1b3c34254938d1e1c8aa48c88914493cee44488a50e093cb679d8f2d03663b32a47c097003e026c018946aa91b196487f548b812e026c17d54898c0a521e43487dca4af0f4492b548586a60da2a41c13b03b952062d6871aa8ff21743b2547d9e6e06cc762547ba3b60b6aa3cc6590c9a24d2466c8cd0e2551de2f68604a8e7027404c85af28e551d62a1836910731f8441c54738a46167aa38c01f00620992a37c61f0db551b62e0918ea8d709ac17e5469913a21a43015467910619c29d3c4eb274d519617e9463803e00c413553d3a7a619c292bc0970136495a8b5d16b1191518601f807f24a62262a2fc2230819517644688c8a8b74ff42a054598e32104277fc1b51dfd515e18f8249051951568e7815ca8a70c64a265451849e094436d544f81260c0c3b2544d84820a32395c06d04721caa9b7c41f26dd512e08a8409069d512630b8460a88f04848fc5445812a13b44305443854e416aa20c31103ea482aa1fc1010206406aa1ec6eb0e4550ee08a943983f603caa1bc115286b07f4079543389fe11c2871c8a721c5230e46188a2a86343f4380542f8bda18229c9d39308b948c69188588a563043476b437f89ca1204958846086ef0ddc35e837ea3ff19b48ff542d8b0a12da3acc2d101421d64159542b83d604840c9542986360d3aa13c10309c647e2987c04d261d509604d832101e5508e340914ca8430c94145541f8236048476051f980d647e2a0ec11b036a49b60f5819324da057aa0dc06304d55066031803aa82f08ec16982b2a82b17cc37d86daa8270d1c1e8941181620beaa07c4f30c1e117aa06c0f101be0a34011808aa80f07fc097816e92fb13dc4be51fd83ca) (q (ReplayFast.packedGroup 6 0x1d40388e6b00ce10242008e7d1d2e0c14084837503e21cdc1d388d29f3b1b4436c83a49e3b01c4a974e7183e6379e2b4815e8143153c03980a100e204ec0c540a19ce202842a780771bce3c74843849721093c7623a90cd0a9e0284020802d003a04047d0811b1e3a3e9414d8305242e1d1c3a6876b0fa6113406c801d0a5e05240d78f9c9e3b040402080771f4a485c3a2874723da1d4ca808fbf1e3a125c78f4fbf80ee028c05281b52aa20b448188fbf077a40427d0c07700e63e8c24b8fa0a06301dc0398f832062046c9c550cd814201dc9254de788ea01dc6f390cca49754f424b849121754336925840900ee04ec07580e9005a495497a871b0d5a512c26d83d505ca0bbc7d290cd052e241446e8145123a24cc2a984cd26271b5434052f580ee38b294fc1f12a49492e204924b24ab039c06c85bf253d492e03b847526a2379ea9d8de69f3b4adc05d4ea98b721c6a738ce710a9d3a9e2d884da9d470a5c80c41d580ee0074015826b1b0d028603880770a9e3a140ea80a09c8b06dc07c80a2814301dc0388ea700e201dc07380d9014214f42bc8e9b1d5239c472285b7046a0eb450f4e7180e201cc9254e4580e201dc671871b00e201dc0398e35023601d473280eb01d255b40af87750ef648348e38e711c8a0ecc1dc8e931cea0c441ba823f05720a1434886690c1a1aac7564e7180e201dc0398e35003a01d473280d90122507470e84d101763a8c75282ed05e6138c73c8e710212511a754c475014201dc038853d1d3601cc71a811b0b7e3aa47ce807100ee387409d8e4b03be03e4ab44f9d844a3e72754c01d0b7e01d403b80711cca01cc71a8ce309a202e47518ea5012a138c9a88e79060a04248fc81e503d6392ca6e8e44814301c403b813b1c52028470e8ce301b2007475480bb27b201dc03884d51d4a122474d4ea980e201dc03980a11c3a04ec0c3807100ee338c92a40a180e201dc0398e350236028472281eb262655ca050c04700e201dc0398e35023601d473280e901ce00a40d681af02921da43b691ed0eaa4e2c0af8e93018207941de80a11c9639d416682d1289639e2714c93313b907562a7807100ee01cc71a8ce301b20074aaf8ea70ac215cc75485b70bce55acab88e9303aa39147148597079a538c89041d580e201dc0398e35023601d4732938b0eea1dac0ea920d0622036400e95731c3a4bd405d82ed1cae0b3473a8239056555ce02381b502910756038807700e638d408d81af03aa05240238e1caae301c403b83b31c8a01c403b80731c6a046c67180d9003a0f34a718e1d008e06d4a15956f82921db43c1556d80e201dc0398e3503e207ac74983b31c8955ae038807719c643e2ab4c07100ee01cc71a81e5023601d47329569042a1e6c3cc91fb0f024e2c74983b325ca3912ab4c07700e206dc70e80d9003a06bc1e680ba9df7011c07c8efaaabf01c403b80731c6a3a9c2b0857706e6287a738c305061639c2aadc3751141554616a80a490bf172c42f877caa8b1ff41fc535181d203642029351069d54c6417850a9d7308e413e4e2981ce00a41e781ac91231f841b6454f91223ae42e080770056552471495450a9e5544a988fa48a9f1704aa2847500e2556c7ce848508fa157c23c89dd0a9e3a72aadc07500e600acaad848120da3ea49d48569207a0a5c492554582fe1792448ceb90b82224471495452ad2557c2ef955aaabf55a42e0855f2abd55a603b80710b8201cc7538e350ac2557e2ef89f2aa8b552403b80732abe3e94ab484971f4242142b09544aad301dc7d285c100e600ac86490871f46139c14d8305275243342ef817f1ff6235c8f5555f80ea01cc242848120da3ea4aaf908aaacf1c048d0d1a106d15596080829b060a21848fc8745000a01f2ab1c74500f9557e2b4954585362492a97cce90e3541c64fe83ab20e122467148eb90b8200acaa285df112254bcaa8955b0abe27caa97c07500e654bc24284811f524cc42b48924aa5f01dca978fa4aa9301dcaa4955f090a558624090a6aabf428caaec4972141553603b80712a9622ecaa6847d1d69551623a80770e3654ecaa28de7090211ec24290c09bcf37cc2468de6aa971214aa5555b80e601c471c856913e5554603b807300e23a9c71a856113e5553603b807111763aeaaa5c481090e435a75cceb90b6e5544aa68485090238a475c954b214d556611f9202a82f0c2ca0b55578d1a09841b694870c155556a9d8decaa9b38a475c955100ee555424b954d2141555603b954d214547c618591f091230bbc4485553852e4dcaaa8ceb91c525534aa4554f918648d2aa6c5b72a9705fc2f3554980ee01c47428e8b08fa3a22aa3c2d52381551603b807119d2338c23c8ce0a9fb0a54a7e554383ca085aa9dc02d003a1b7c22652d590c24b52a9ac1a306b60f0aa99c25f12e93ae6a998e291d721204242953a9d7303ac07380712a6a176475c554189024302a9fcea72a7b42f424690c8aa6738a403b807100563e94a9a9532aa7701d401593a9266224b2a9cc6bd06d154d61b99535143d54de3ec9484aa6b15dc4f955339d4e54c69d4952faa5e43327d2c07700ea41ac7d29068a19b40dc24b90349c5b38b424b849921a138b6864849b219938a6716807700e238a47b584971ed954be14b892c9c5b38b424284811edd54b639a88a29c5b) (ReplayFast.packedGroup 6 0xafc13555d78692574404e80b109a603cc8a083e92bab1b34a7a55d3877a06b40fb840eaba313ec3594975a22225d2a0ed41d031944462d881a32222166aae7c4570c31573621b9154ab97199435b497592ea572a456c1451159572e2d8859b0d964f62456c6e71159572603184deab8f111c26f55c58fc20da28d0c8a50bda225a873cc9d195e2abc6638c2b0aea0d4c0a291a121cd570e44188cb0e4525d6ae08974ab6f0afc0d583cd0b6256daae0c5b10bbd567606c80b12b3956fe4468880ab7b08c42f155bb8c961c02adcc1f701e556deaca803b0162178c26f811500c60bfaacdc889114a48d2acccaaf190632bc0a284370ae63da24bac5b1056212cc1e6871b12ea529eac78c9c92eb0afc1de81ab079a56642d884c1098a027416684df12ea5654acd803aa3fb01ac8fe497583220074033807100ea25d447988cd2b520514a534969814225a2adac6e321fd459e8b3836cab670514ad8c5492b5f20e41b655ad8116061aad5c3230d6156a60948156ab4f0ebc0c455a583ee08d2ad1c6b72b431accacfc661257d567601d84df2b37018c1a582fea94f34c46968d251a3a333427380fd03ea0c44a5355998982027c058809d03222334aca5597ab1e2fa2acac2bd035203ca466ca1912ea23cc4f186891199563e344958eab27150cac8c6c306d1563e2f693dc919b0514466558d86461acaac5c3af1ba54b5e07f92d6ab13040ca76475989de1d620c9c307032549c607c9270a62b07a498a47b783da1eda9a8c10326a1421e07f90869e3b193478e52a382064a8aac3c109067d51060369440aaa303fc10a437f82060dfa9d1c1f327454e3e279938ea4a30c44928463789fe18da39cc1030e7154b608a952ca24b025c892404980925542a70c1ef29c152ee34494baab0b089446c544989e65122ac1c0fd014550ee18d943aa4db0484936539d808e4e722c6c51b0b194fee1e793faab030c34159514b820e452a89fc105227d231618788c4918301bc46048bf807e22faabbc5b32aed492e2d7924aaa5f092ca97525580c6495287dc4e321f555fe10189ae9f43043c7d04e45808e3912a00c5bf280150be344942eaafb0f6c8c752f184124bc2458c10b116122ce03588b2aaf7044c3d0489981ee22627dbc6231f6d533e02894cea723080c9c853c3aaf6023c04989532786286aabdc26112a555e630b872caaef068c2ce5575834655ce2cd86d9078d55c6280956d864603caab5c26105bd08ae11588d8a497068c925556984820a2a9e1c2df279a4f0aaafc35b0739555637386feaa9b1bb4390554b8ca209743468a04aa930c64148553d90ca1eb2a98c035004209aa407c80f0006004c9c9529385220c9c94952f3821a4bcaa97c381051d54b62048234a9fb090414753c1a7821c0a9d2d3a5050153be36b8644a9b3040439654c58db20e82a23d1cf00fd50769a1818ea5bb0b3c96e472da74a1cb27dcc23f29b13bfe02f81569c5338a477f8fb8a6e716d42a94e2d822a179245dce2d11754da61e382e3229d223e7168eb5111e3aea716d54b1c594496038810b22494d4624b8506a3a7474c0b152f584720c4413e525585c6497a925c5230b351dde07e84e90eed485e36d8425236b17d401d515d8dc646d439050fb882e12da878c3f307960f1a866c62729d5411e124915c9d47411c14d8ea2a10f07ac8ea91e2949317dc263867e946328c412e825f149128c65188261146541c62dc910ca06302740398399072246a436d842f00754046621857518bd3efe16182f69f6f1b3c36486d523523e9618c828c9f430b9c7a6c05d01753c7637285eb298a1c02779c9e30aea27ca71cc353220138de2f5864d2a5a1c022a7c61729dd028603980a10a9e38dc24284811f5138de03980711c7211f471b4ebd8b7e077a757c5a50a2a150273ec72121e21c0a724c23929f9391e39e87049c3f0854a98879e935f165c0d6491d808e03e49b4490583ca04148fc48dd87fe0fca469c91d11ba0514482454f8a9e5524050813b08ea01d4039807111a6121423d84812aaa387c83685b7030e3d34723908b0202485c14d83050e8a4784a80903d26e608e44d74e4781d21c6c1e6944a9c5306dc0d88ef29c3f02844698481090a11ec860854f027611d407580e713e615a486a85d312663eda469c0a111a6158c4f980a111a611f403880751cd255342b1954920e20284469847d0b6e153c2b1813b0af238a409d80e701b201cc0388029003a27740c382250aa606b4723941d1c3e02ec1e690fa9c43229c91a48d38a9e04ec039807111a6061a4cbc5b70bcd234eaa480a10a9e01c4aa68eb108ee139474f8ebd132e16dc4698e7d1c4207c47248e969c43046c03880670e6e023c04a8e2109a23aba73ec07119d203f40848e2126a239f2724c071132e16dc0f58e4907663c72469c07101423ac4aa4854f0236139446980751cd603a4073836f06ea0fcc74b4997aa920284aa68ebd0a9e046c0388eb109ca234c07580e701b2019c11a81af1f423e947df80d523f21e142b489972856447c0d18e489f7f3efc0ad89f29f7f5524050954d00e23ac42a7811b09ca234c7d280e701b208d47d083cf1d7a33a4033873703d639240e4871a9d7b01d40388e6b060a0c4c73e86ad1d793e960388ce901fa04247108e7d24aa4d427d0c08f012238840e38e4891a7)))) (q (q (ReplayFast.packedGroup 6 0x2744f18c9d2222327a479c5a30e2216a41e69317013a177c4798aaf15624446b0592a50dc60d8417b83c10bda09549dd91bb21fd4256888809d2c26168c1e69627098a0afcace84c123420f3498b89ed193e565484a51a1a2220274b0985a3079a589c26282bf2b3a177c8d055b78142264a8d0c2bd0562130404e84b313c62f3c64e86e301e65654b0f859b07e2144460983530bda56fc9dc5111813a584c2d184c5098216a48d083cd2c4e0afcace9111262e2ac447d95b721294686b0985a9013a168c1e69627098a0afcace84c12222177c15e8a6511e62abc07995950dc6587c2cd83f10a222a7c53b857506a64684381563b87b64aeab1cd48706d558de435886d0fc220dcb17836aa02340446255599a8ea5662b1ac691198958ce2ba8bd8ac631a445db559787b6565ab17c6c30a8d58b687e8704ac571a44a6556298fc60de2b13c52b0356166ab12c25f1409588e3268700ab2356442a355c1ab8232727a3c65f1e8d58861ad9414ac3f166cb0ec6d929e9586e2548057095d584e1e685b1030a55d4466541189f61aaa9ddc09d09f60ca4a0848cd830a2334b0983cd2776134c17d82fd068654c4b0d934f01de080426691512bb14d3e0d6934eac370f041e283612bfe09aa9ddc5df277558663448888ac2f15d454f56158d1e532ab01c35b07e20f029ddd3bb079a0614b0182012c29580e1e6960307814eee1e68185277658561e396038d9a4f629ddc3cd262e06144669613032206b41b183c107ae4eec64e8c95193e580c64653bb830a12cc9dd96172c2a0cac3449112ac2f314c62585c30dda585a9ddd3bb2b62331ab01c6890dc6580ab0bc6890e855856a9882f6ac270f341a482f705f6574426982f5099a1b3401b91472c230f0410081aca8d702844e652338cb2583a466c1850b620f34ab985df032248cca35809f119951ae00e802b28d548ce04e8185098216c41e69573035206ac26292a52c160bdc12292330781583e2f686892c1b44cc3025233a54a48cca08560ba54a00ec05b82faa99717b434494caa8234a94a0880f2ac13439c3815607813a43942a885530842053c01d56058dda580e2e18742ac0303bc1f953bb998e32bc65d86e727761632affc021004a57f60d680ef099957ee2108550abf30f4498b55f78aee32baafac5bb280957ce05089daabe302844d355ef81422762af1c1ab057e16ecaca803b0162577e22584deabbb04ec1b455d586a60daa016c02d2bb952d619583fc830b52d40c2525ba4b61c0a9dcc689277125d6af193c6830b25d40c295d52bbe16fcaf6c5df1939577e2df85df2bbd57ae0c893b6abbf14541ea85bf017212ccaf586e32b62577aaf5c3d50b7e57a698b8cc6abab16fcaea8cba910b145405c83d50b7e12cc4408885106621449db819103ba04ec2a384312801579e37783db0e45579610c80f2abc713ec26684212801578611081daabbf1c0c45288311096150c9db813b03220772aeec0eb0999575611285e2ab7b16dcade4e219c422322ae9c5750af231d2ad8c575195d56be1cf95ad83fe04bc0d655998e06564e45287d91062564aacbc7db290954e62ba8bdca7fb222444d88a522ca54e438052cb916a45dc2c385c3195d45d69fe85469e8f1bdc31f47638fae0d9a0c2c975056212cc0c284fb0ec616dc26786af0c963d1cacb958f193a331c5578b29246a051412f90e78c8e22927a3c2b109661994acb958f193a56645948c83195e04ec12f84370ae656c245dc57317b11d8e27d85df0d660ac425991752b1e1d8a447c8bb111d1d8e17384df086232745578cbb1652051428a825f2b5e151a1dfc5c3195906164ba95d3056212cc266842d085e0efc3b1832b05ce0b8c9d590e70e2a06149658f4707ae0eec36d86e12b1e31741fc87f90fea229c87787230d1e1abc3258701198d0616266842f05c600b404e834b006e00940ab842d057a4b2c0c28f47899a00dc0128157057e0af415884b329f2563c7a354b5856212ccac754a7a90a4fd41fe4f4798ba32745578b291856051412f83db1e8d4b2e2599174830b0eec9b586db0dee4afc35786650e0e022ca5a8184a1cf133421082e709bd2aa69b595d68ec70afc4ba84cd004a09ac25989752ba613340168037004a055c1df83cd057e1d8c17f84d3013a0af405880f3155242561e685e30e3652d4aea4aa9879a0bfc05882bf057a0ac455494b529f20ebcac78c5d197630ac65783db0b864252554c2b11552082c1f891752b1e439a8bac2b12b2d2aa615f82bd05620814a7c83af2b2e529cac78aaf1652051412f8f448ec74c5c269826b05fd0efe4ba84cd006e1084217842d2ba60ac42598191077e06b406d81ff03ee1d8c17393ab2b5a577415884df0e2a1b6cac78aa89ec719649654aa9806e00940ab8c9d0dc245d435792bf282a0ebc5548145198e2ca432c8f6295532ad45228659155145d63258cbb22ea331aaeec4b32b2d56b62668037004a055c217842d0dba1b6c37b92bf0d5e1994ad6476392ea0afc1e687632bba0bfa456c5131159577626695d9804a09aa3b1c975099a00dc0d681f703fe036c1de83bf004a055cae983cd09a61acc35b871b257e1b7436387630c520e94aebc3af03092aa65548ab522eb4edc8ba8700aba70f3415e83492ba213340168037004a574caeb95d905fd576e31292beabb3) (q (ReplayFast.packedGroup 6 0x3bcae886cd080645a41e081ad006a0b2ab30c1450b5212ccb30868b11364594b055661828a16a4344958f2996598444d82b10d1e1a448b293ed290a59a45a3563dad2e16a40d788cd2d1220ccb4681450b5212cc34494cb113622d4347869122ca219c43e960b229a12ccb1e95bf099a10bc7a38b90ad171b74adf968aad330984b0756978b525a240a29664ad2b0d6c1e3960303595a4638f9112a99b133401285b72756533405d568b8b6e13349d5871b2d16178ab44c5a92d121a24259889b2996219c34796910d5d5a4e36386c90c7d5a4634786912d21504692e9410ad23192ca5d96910cbe590c5e4569197de46145e2568b804a4bcab29c5ed2b1e532c44d88b505621a3c43391772cb61b8cb2996432d162f04af5d5eb078d594eb2985b72ca15a3e1a883c6ad1316a425986892996226c34788672cb65a24b218bc32d1b16dc2ef568b86a21b4c36b888d0c7e14543308bc0ad1316a434488b510fa532cace8be70b6e594a9a7c1ad269e0f12b43c5691db55a16332870eac6f05142d49637285d5a0e1ad93ed07ca1be41d49047073959ce43788a2acbb21d430c52298bd61b94914488786a61bcc39a48338b62177c41988870b624eec54b56598bde1a44ae754b38ffa1f2c3f083fd29660b82ae0c7130ffa1f841b386c106a24f7433782b10d1e0f0435a919f87ae467a443c5b10bbe221a4f1c64b0d6d23ce34794b50d65221e41985b111e612cc4f18886a96706dc1b649e3979e52cc4f155a3ac562de2a59c711193a2ddc13095a30bda4f34a5986aeab4717b4325865f0c0a59cc64d49e3993a5964a65868f0d2259745bc4887896623cc2d888330982027444396852b821c4464e8c9f1886278c5bb82610bda1b8ca6086cb0d9a166c0d491632b465a0c87f55a387961adcad186b30cc20f041f386aaab832ddc2d884b32cb25702b42c833179d221e5e788870e22327464f8b7704c217b43719681acfa43faaf4d48706d9221eae095e916ee06bc2d8868b113a21a4b4082612c1e50bc3258431091e221c63756838cae31a2b40c68b1136229c37187012cfb196458855e9abd21c4464e8c9f16ee09842f686e30e0643fc45288af0c961f6443f87fd06da19bc0dc868f296a1ad2af4d5e92cfa3294b3fc68d292159f6af4868b2922327aaf4cb7b16fa1a24a48525da4ba1ada935d26b0d6d55d62ba857918e1221e26f873b096120ce2d885df110e20cc2d89575155e0f3caf45575910e20cc2d884c111e612ccb3e83cf034655d498b859b05621b649dc83c311020c848b282cb00565784a1283f117d630b4b208b94acfb16c42598a6514a60984b2c8ab12cf259ecb2a8a76acf717b41a986ef2c7e1f743eb88690e6a14cca1756798bda1a24325865f0c0a2ab4b39c86310fa5672b2cc2610d1259cab2ac6f92c95221e41985b1098223ccb2a88870bbe16c455783cf034655d42cd86d907860c84165802b2bc250941f895b1172659dc61548878b62177c4439655106616c447993bb2cb14f069e093ecacb316c4b0b965914a629dcb3bc6e304c2388e1a98e230e055966b2c8a82aceb411cb2b5673913a21a49e64887acaa20cc2d888f30bbe16c4260809d096659cc1e781a32aea166c15886d927720f0c440888707ae0c848b287fd05960fec015820d2bc20764079813b07e20db41b4826106a62d32b39d6170d12524452986e304c259b638188a510ca1f64a17853f06d9595641985b10bbe16c49dd8a64a7830ac49e093b8a79b17b4344942f0c0a10c432584df0d5e1adc04f868f065619bc9e682e0abc302bcaf0483391e65954419966cace30984346966f828a0db42d49130acdb16c42ef81450b5259ae5c982610d1a2242b33d0472abd20ce4799655028a16a4259966710661a24a65889b113a1a3c8b288671106582cb2fc1452c7a5214344959d22e62d3a419c1450b5212cc344958f2996226c158868f22ca219c9f688332c162d8c8c28abb16aa196ca5d48338b521a2444e8883113620cc433916529961a3c1ad81452cd658f48c2836d06d2097c3618abd086e151ab1ec6892c7a590cb2f8b70acd716a434587130f2a226c8b2814506da0da436093dd05620b4c16793d5222606441eb83c8acd3590c5a7566791e659540a285a92ccb1a2444d9165114e20cc1b683690d861af42a385ff0e015956b2a85b10bbe2fa2b31c20d07f959862bc86571e75597e8d594baacbb197c357565b8cae52eab2cd3ed07ca530482386c72caf0e9caaf56558966595434485a92996226c34788672cae46acb21960f2976596412e8ad0acb32d0c8c28b36acaf1a3c3488bef230a2f14a5d865b15b559562d485b129961a3c2ef91ab0d1258cc79d56538bbe59463488be6ac9f46ac79d564d8cbe592e1d5870cac9310c45e18657297152ce34794b2ac471b94b1156478862222445293bf2c8e48d42478c6cac8f222445292350c9612a2b22c68f0d65590e33086aeac830984b1fc35306cd55d62d983cf2ae9536e21694da91232244389563dab3a2e5ab0fc89d11065672b09c3cb262d582e130836cab7f03c4888c0df222156762f786910cdd5656a4986aea7770f3c0d1859b23771b2c38d49fb93f61c4a8d0c3cb06b60f941e15111869e574284ac1452b3123ce26084c52c26168cb1383cd262e1c4484a95730352068c2ef88f3079a) (ReplayFast.packedGroup 6 0x1a242d386e31ec62c82a46d531269d4fa636b83c0a78316ec2ef41bf830a1b7c2d794c1037d325e2189430929f43f437f4433813e446a0dfc185037e10cc2d785df24962ac2219c185192e06fc2d784332782177c5ca894f18bd4f0e8968642929f09844a787f72786460459553c384c206e40dd836d0fba1f1ca578b2aa783061464b85af037e10cc2d785df172a098434485af0a46226c8b28867278110ce2ef8bea837f06142d785df192e06fc9f481850a4616bc25987110fd6154421889330276568c130843316d628962bb8b8088674f0c2198261144a253e2d78523291910ce2f685af0a46253c5b586570e0a229443287d910fe181430193b90cde0964131843108660c3c2ab82b302761ee41b483570e61568eaf4942ea91b21943ec93c1a85e4f041b653e98e22061429185af0fd6177c29185af0aa210c45e18657297221a445587050aee2f620dfcc97030a4fa40df818524961a2429185af1136219c2a88431146250ba0dfc5230fd6148c2d7859b03221a2444d88b710ce1e4c2a88933086204eca5c942f037e195c130820d0bca2daa9f4c689030a16bc44d88670bbe16bc29185510fd659229e0c4310276155a8b4d48906d938961ad83ef0781325eafa81849537041472448cd8b5e148cacb88338276154a345c06300be155a217d1a303224fa20c2c1850d162f4c4198c9722d21b748838a9b0b4e23345bd82610d1a10bcb418e24885f56fc266842d085e5a047125169830a1a2c8b48bd3194a20cc5bd868d04c245349e085a32bd94f06371889b22ca219c1b386c12c8e18228b4c1850d164f04af64e2593f6305a5bcc3db22251a2ea4695c1030a20cc016914d013a45a4b0a868b0cbe1abc92e84fb099a00e421796748d170f2c98b85a309661a2c27d86ab099a00dc712468b8d5e192c5bc868b2b4558568b4948d2b820614419914d2b7e133401c842d085e5a04b0a865f0dee3d1c32286a70515585636e91072d16599425996150dba441c8c284b32d165994ad1868b2c3d5236a4695c0a2d3570436e9107030a20cc5e68a5f0b4e23348b481852b821b748838a5f10662f342d388cd229a12ccadf84cd085e58acb0a8f46ac570614ae086dd220e20cc5e68a5f0b4e2f44259962aac3f2de4b0f8b130cb631aa5bcd61f2d322de2acec6912b3a4714a1e56818dba0d6c37c86daacf31b34a604e25879603b41f3832307820f143668e24aceb0b2c9f686b7069a48f4b3a86d30c8959d61e580f305960fa41e0566b87ca59d28b4d169179d59a628d8b72accb32542d38a96ab77444c444832b114a56ec35a473d8e7a1c02b2fc68f23b55706b4681852b8220ccb2f8c9eacc70d6c1e4565f992a12ccb2985a7152e1b8c2f686892cbe10c4b3e9430acc30f6c7d6565fa8022ddc1309680aca71a24a65889b114e1a3c8d59234a8631a24a1894b8ac430cacb3155eb8a36324aae0d68d030a2f3aaa2c68d1111526621b94bb293221aa965c26104be2aea917c5a92ca51c7689994b8830b5a3438e8833030a48bc2598cbb0a2a2e4c34692ca830b20cc38e922f2b8223341a48185280148be2d28cba830b20cc21084b30e3a48bc55780b9079a00b404e95c1030a0cac17e953100c600ec1b09151078206441eb8cbb18ba4edcaa288528e3b1c7491788332bd658848b4968aac431b748839620aca71694553562189661b748a696530d5e497427d86ab099a1bdc01c842d085e58841458644aca728c4b3c55eb8e3a523636e93d92783168c2df88cca2d308ac8b451038b6e4f62711c8670ff125d6031844c8e3b5a3438e48858d221bac390471d906612cc4428975291a388c34485ed197a169428a91030b0e4edc0c891a1299622d4616871d06a61cd2881c6892205388e25986e30d1217b471185a50a2a4f04b4c958f22021964158835327da2ba29e0d3c10aea2e029e0c5ed27822d349efc353112e4f7a711c6e30966388c2ba8ca69c472e2413093c11c46308aa46cbeb299a1a241e5914d0966594a919c25d21fd25d6442922f106612cc4ba92330a2a1694a4686890bda532cac788b5056245dc2c393b715621c740c883cf2d1e4402a46c5150b4a1b8c34485ed2cca226ca4891010a7a219caf55233896652343888cbd17121b8c13085ed24655236b2f8b8f155609841e7948cacbf1b8c34485ed2cca226ca48853110ce223429e95eb86ca50ba4bad4cd17c22fac28a86890dc629941e785ed27ba22d488082b122ee0d44af54885a45e20cc44283492b8216944ba8aa6ab8323340c294b0910b48bc41984b3110a2ac462f8cbd0d12169428a8185299622d4a58917706565a442c3548d8d123164b0788b50c9621f4ae04885879a20cc25986e3110a1c442d28aa70bda523415893b91102229c380963d8cb22c82a46c0b905fa0954919d48d1641221637183cd106612cc4668185017252c417e832b04aa1a242f692330a2a2214337963d291a2be2b1ec8b5222645dc38f8586a46748cc59054cd8b4a2f82871d16521c548bea6688332c7a48bc2d481452d1a59aa917c5a909662f8c5a085150d1a22d48bb922f0b0d58f62d481af11995336b4485a9035e2334b1e96610b5212cca6694cb04c21a3c8d5960ea99b16a425994cb0d1e12cc2d4958f05624fb434488b510fa226c43391652cbd45a61e5809d0b6e5334a6085e301e2))) (q (ReplayFast.packedGroup 6 0x30b443cd67b13f51c9e393918917d6331c2f696f92dee0f3c43c96ab2d4e222445a889b118e21f444693ff185a33149f686fb2cd521e68c48b9504c2331cb7c83cf034646841e18c2d07ae0d4c37794832dc632c2393d189172a2fac1308cc72df25bdc1e781af18be1c9cb558cbd2c1e222438988b5113a16fc46387cb22ee21f443493ff285e10c421b843b10f20ac41e38191276e453e25984d68e4f462462f8cc70bda2fac5ca8a232df20f3c0d185b327ca0f0c1e3914f21ba30b41eb83f10562411c12895e12d3a13042cf95770b8213f42808727222258d2446c3530dde22328afc3cf03460f1c82390dd229e5a7c0d183cf078e09441e183e90b66457cb4e84c10b3e1b2c883487984c25b6cab582db0cba03ec051875310f15bee3e187f6adf31a343448b98adef462464f55738d9a441aa41c5b303461bbc1a983cf29061d0c15885c12ae54f96130964106a61bbcb6987d70e6a170428893e4adeb491c28356f382121422b56c2612d595bc632c8ae2a1fb43f438256ef82120c248e056ed8c9a196459356e78cb25b9a9e6c4d709664f329efc6e927bd59b6b3685390a76568ab75d42f0a7a0db2b74c68d0d122deab73c6ff21fb43f4a3b56e58dee197c38648399072151a97fd2ff06d55b2632596c8ab770d6cadd955eadc717b4289873510c61f5ca17853f06d548c6376851b0b8648c439256e1816a3af2946c09d2519585612f9614adbf1994b4456dd8b821d0a8e2c3ad28bd1c9e33891c50e4d5b6e13096d986620b6ab26c6f72c995b5e2188608adab1d7c40e90faada755f48bfd17f2c7d570eae186718bda19c2b68c25f2d955b3e13082df28ee5b363e5886cad9758fcb64d48728ed3e4e7c99476aa7b54f41575467913a17b4a3356c784ee186ab62c4451f59536e27d94db09994bee03b92faad8710ac23950f3a1e61c0ab60c7f723015afe25996bd8862135ab5dd1770b115a6eb4d859e93ab0f1c4ea83c2ad731bac63956b781be1762b5ac889118e1c82b59c8ab10ea186ab58c35322f95abe11d87310f720acab56c7130fc20d9c35e93bea96f52dc1b356ab8b4a32f2b54c33107f15a9e65e8515193d5a962d28c52ad4702640139698ad435a541e0569d8056094c16280f2aaeb5a84aba969cad43323464f857718d15a7e04c803121b95a76642857319615a6e27c85d8ad330f0c1e2809b2d295a5e04c809b07895a561b083630075077604c809703b9509e04a9426ad233f6c1fb901cad1f0c5c165568b8dce1ba460d5689875a1c3a9ffc5ef0d224ffca1e4fad8b7a3eb2aeec5110d865772b41c19107855446a888722acaf0f94b2b567584b60d9aaa6c5c32a99599e2888550aca7170ca8f56518c8a1904b27c4ff08d55776aee855685bb0f3c3e287f907f20ff41eb820d0782077c158809f05b9520e44d889d22ca1f1c1b582df013e520ab23c25b2c7d589e37493beac0f4fb41f29666ab7f48d487f88a50d823862a59c6bd1f254f5e02c80ba919b19942544185830a2334adf524b8b764f5a7d6c1530ab123360c285af0bbe00b45f488cd030a492c0168aaf2bfa16bc29186df27b21fac62e8b9319060984a598c2b07b63eb41988b28a96709843469681165217a4198865b296621b430255fba90e2812466c02d030a148c2d7924b0b36589c46655e38d1a581a78ec68d14a92336afe85230b5e1facaf78c5d198e2fa45578c830cae1544371870111461f8c87788a50fb2219450d84c1098a148c36f809d0862112c268803b046e0d8478e8cc32bda30ac1a988cd2c7e579cabe9157041e084412f84f50626480a78ec5eb1e3a181c346825517260f34af182fc805b06149e08185005a56fe36f85bb2b7e133421695faab7f53049ec95be805b1a240c285230b5e166c36f802d0e360edc3f59627013a591cb2786f70aa2112c4b49216ac9f591c26084b32c9e10c4935864b0bda52e4431887d2ca219bab27c9a1030959261d5955ea4d749ac3575647830a16bc36f89a108624f64499813b2b4652f6130825f158926862d789a0805b06149e0802c837f4594a5e402d805a2fac0c286df220e06fab03c26113f557b637d85f50db506fe0c2802d037e57d4ae095fd0966532c34795ed0a4a133407880df069e1acaaf6c4b32b82532c34786891136219caf68431285e57fe130825f159557b62dd855709be1accaf4c059021e02eaaefc5c31961570665e85a7156100b60c285bb0dbe4f640c2958f005956ee82383c0ab1f1b7c88351118daa1b44af6402d837e00b401c84cd09f6037c01181852b824f042dd962b01761a2444d84df10ce10c42f69646805b0614afa802c91730d6cb4a8129078d00b60c281bf0b7600b445c96070b7602d4aef50dd878e0f0c19082ca91730614ae081bf278200b404e84b30d1258aca65958f0d1e0ac488888b90db21494af490e5099a57fc07880ef21e122e60c295fd278258acb2787eb1172437437183db2b75444625981852bfa57040df93c12c561a24ac782b1299617b4b2485252bd213341f79110ac931a3cb15889b10ce16ec2a884312c8f46ac301562b94ca169c5f055fd8dbe16eca6055c1830a570436f91072bf9587e32b8af0ac2b098456155fd830a4f042f686890dc63d8c52055ed850e1922ae0c185278206fcae084b32ca557a636c85250a4e57f41e455c18bda) (q (ReplayFast.packedGroup 6 0x44927dfc3cd1f7d012607d8048a73b03e49ce551b80da546a39bc06b0e6d54ae035952aa40b185c902854eaeb70794b935393891a011403f48a9a546120489c88a9002e00149c94e3f812238fabacc05523255d5e1a3834101e55d562db85e2a47f48fc3805753863a50da461c8c30e095d462ef85e70436449aba7c099013a167aba6c6a70d695a8e36886d302714d361e7809901360384071934d2d45064e07d8192ae9730ec3488c3cae931e043a34b618dc62d82ba3c6390db55d1637d8644ae87184c583574180760684b4c573f8d465cd4359573d8d461a029fcc5c127f20fea871d0e30aea15e461a573b8bb6178ab8ec69f0d01427e158971ca13b026404d83c6a11b423484e871f213d5cb604e972cae7308241e157378bb21672b97c0f12e5d5cd618b831d0d015cce1eb90f4a3b303b48ec5731a9ca4d72b97c0df069d560e0259582a76300d49d8572d884200eab95cb1104ee326ab94c15f001e2182b93c11b02bd5c961a482feae470d8c0b75721840a5352b8fd5df19791f6e3ed8366ae3b1a3c3404b618dda2d82b8dc32505195c660e381cb031d5c5e19486aaae2b0e941d7419b833607640fc8138a7e31bbc9f857138ad238fab88c10f2d9d5c3e26284d6a4fb58fc93e93f0833f067c2cd570d8c2e432ab85c19d07e208640b5820aae131bec75586daaa0b010403f4e779cee3954a829000ae03096c15456ff82661b6ab74ceab07395b3ea7286b29d570d74755569f840e0632844c3af02d2061a73bd69f1ced3aae1af803a9c7b38f42b48eaa9f2f3e5c2b49088ad9b028448b56bd864e0a32879c6e321e50cce18983329cfb1b8c73e556580da5592b5dcbff0d222ff2b18d63117715a7e15082951cc541fe747907f0536416ab3fc5c11c41525e05c9496acf332342e18c949cef4114a828e76901f01bc407566d8fce2322af2c12b025a1b6a610c6e31841088611095e4ac6b520c822829f1ced58b62df84dcac2b0eac1ce5609925a194c50955eb921e194c4dc517fa2fe579aaf0c27722ad574e11f87b6aae72cac13b8cc4aab702b40ed5483853a0a9c7314e219c42547a9a5c0ad05f50f9e1f3934aa8ef1c9c9f7c5b9246d14e637194310a72566a8b4c26122d14f2e27e84aea7574eac89053bba77615e42ba8b66a7772dcc2bb8b64a2bf574c63685771921438e619857718813f561b2854690a314542d288509ec70984adf4675856219d262bc1a30b3d309e0be84aa96c31bac65a4675896619d23e2c0dd01b60fca337cb9704c22fba115c22b0dbe2b5a16fc5ed0cdd0b7672a8f8120024054810955b1fa908ae16e948305ba2d843e2872705be16e41e795eb04561704b3c86e3184e169428a963496c31c9c2dc83cf27de457a3e2c7270b720f3c9f787c495af1c9c46cc5b927950b76ab982df0f8a2b5c9dd8727079e2d8437182dd171a169428a8703085e089446c42dd8dc61c9c2dc868d2cfe169416e8be296c32d8462b868d28ed2b5e39385b92dd2311c5bd86e317a60b7613087032b7e5824453864b02761adc19582dc8f8b0b7c3e28ad70e4e0f3c9dd8f630b721b8c38185150b4a229421788310b823abc01696bc9ec71a2459d86e329225854b364ad785be1f14344947705be1f149dd86890dc658b4a4896ff15ad1f162f6868905be4eec3e28f6316711f1639382df0bda1a24b84809f2d3e0984af0864b0d6e0cac17090e30f895a7e16f86e32c5a2b4a46cc5c111b159de18d83f2984f309c5f155eb97a62decb3b8c16a8ef1694a4853cd87b60fe216fd57305bd330646495e69957491c28549fb89323352362c2610dde27ecb2096d306a61f842c186c494171be48b742dfae020b7a428d6bb11690b7eb7c83cf05be329465b885127763302428c5a510a10b7eb7c83cf2d3e1c9c9dd9709015e282caf585b905be2f7c64985a5170e09849e642df94160f3c37688510b4a027c2dc83cf16fa27b416f8bd49417027c2dc83cf171e282c6558be50dda0b7e13082df033a071c2f185db0a02449c359864b065651dcacad6cd05c10b7e13083c3078e0f5c15882df2d9e1f0432590ef2b294f36a2d889d086221a49e653bb8e4e0f3c0d193bb00564372610c6ed0dde3082b84d121005a4eae27c93aaa77716e41e781a327760f0c1e391610b9a173ca125707903a209ab82c6f70cc61c22b81c3cf2d3e1c9c0d190dd22c200ac07984c10b9a55dab34c5152cd15c0639396fd879e16e498b55eb8a2a57aa428c5c310a15bde2d28c22984f309cb3b8b8c9ec71b8c7b18abead07458c208566b89d20c3c06a54b3a9661812393d58f0e4d46d62f991b4916f111426b48518a3622dcb02885107ae5a0c2c44727acd65bdc5c982610d1a1c9c37195bf0cb22ca2b75c68904c2226c8b288672dd55bdeb3587272dfa1a242f696f6adfb59acb7e8726adff0984b3656fd8d1217b43718f63297a2c44b369490adef1b8c7b196e7962215d458c566b97d22cf4b3586e327ca2b62b71c5c317015b5e2e1842ead4f10c4b33567b8886155ab35d18917d550be346942eacaf20bc3cf56358e0610be45288a3109643bc2178588ac5b1a2412e96e6a7cb17b434493e4abc358b43025483a7da411cb2b86c7220d50be130889b10ce45941b6836702761b04b6b8556a7cb19649194727a3125bdcb7c8cc7172a2fac393826106b6) (ReplayFast.packedGroup 6 0x2a9291fc6e9247d509e02b92eaa7e71b7c97553c981de449a4f8c13b0e2a1c5c36e86df03ba528c4f852ab8e2a4aaa954c6af09fe12ba700c71525452806ba986ae924f192c38a8e011402249456a8927028a28f49548b189403192c36e865917be28044fe8145154a32c438a92a99be25d42951c6b727e6179a700c6dd0dbe38046494e0395a2051451c4e018dbe19645864df18e2a08bc2f34de983fa462c0fe823529ba1b7c36e957508ea23ac08d80f309c2140427c94270ba216046f881f102be1df489c881529e61184bb58de91bfa380c951860f19ca129c7004df19bbe106c954976a9bbb01349e449dd91d637dc6b981fd29ba2774b9381f11bba37c411a9349284d37c60fe96b693bb1b7c36e957508ea47ec89c874b13ba03d4088950519c527760fe94dd11d627746f88234a9bb1c5436580e52e9e174a6f8c1fd01e6138428084f91be637c46ee942788061aca6f8cdf1012a37ec36f86dd2aea046c03587150d9607c418a920b284e174407e810919c6167c6838dbd010e0d24a6e49dd83fa462a4b6c6df153e2f640a28c8c91d71b7c4ee88eb028a25b2bf7c5630ac237dabf6c6fb07495b1e37996c6afd75e2caa486b0afd321bc3eb57e784ba39fabf2c42d0b261332af2d5e500755f8e15f9146afc339642429034871f0e3c14557df84be52caba9c5012ea555de2649576afbb140427c9396ae73080cb9c501f8b621662736d01f1cda397280fd7dd05360a5c80f57dda0120a8482557db807200c40158023079e5a829d4c24127510ce6bd682a106713d8e371868d1ec55f6636f85af0e35596e2d685b90359253eb2d8579129d5f3e0308550ae3b0b0c1e283c10dae04d4abf86849f6b17c4b8e4eedaf9e3ed4776514985aa03ec8a457d78fa20ceabeac129025a166abe9c69f272d5f4638b871503b15f3e0db8eec9dd306dc0d88ee8af9b0c4414157cb8c265e5aabcc4f32af15f2607b8080af8f079c0838766af8b16ec2ac57c3aa1e52b279ec5a911113ce679c8d55036e33d279cc1b5036233da795cf2b1da53be677c8ec69e6b00940454f2f9db23cd40d98f409e573cf40d98f2e9df33cac0d98f389ddb3be40d88eec9f6b06d47da57c195be098456557bf84be0974599549fa93e03cabd6c0432f595ef61538084af77010c03f57b98242057abdbc5b523495ed61e981daa6c34d843cf57b3849218a414657b18b0206b219cd27706715ebe31186daaf5b0a8403e57ab8ac615eabd4c03f00fd5e9e1068a2aaf4b1f4c89f4eeb8126024477553879d9e3afc76393871d9158e6b1c9516af4720243ad57a1820e0852bcfd53102dd5e7653b8a4104ee2ab2bcdc249063e0a2abccc4f7084e11cabcbd3b508be5e56009801924055e4e23e8506af2301ac036837caf1f47ec398851d2e4d5e3626493acaf170c9c14855bf8b9a177aa59d5bf0d7252caaccc1450b52566271dc1011c760202a2ed45d0e495e262dd84de90ab215430c57878be21902bc2d5d10d4219fabc1c87511955e062d38888a46717b443488832466181293cc3d124f14f86031972c9c7b15d471e93e0a4fb1bbc93e577f8b0a3f22a6cc30529b145ae377916b231d5df616382bd0e4d4a2e034928aaef746a414757798c5e4dbabbbc1090676142441787d4aeeb010408e81b101fe0654ba4807eaa5f54bc23996c300720e2c147577383e61584b93577189e253cabb7c4e50ac653cabb6c427229a508c2f88472aed713ac20d845caecf04740f18194adbf07a4aa85609825e55faa99c1eb02bd4c460f99310a793105423c939f8a7a10f29c4ce45273e22ca925c10101011cae14b872aa40b17c49e7505f80ee01c422284aa9f1f068c36c83c29de754dc4634a1fa4963bca50cc1a314270f3c1e149f989e608e490249f38b62166a4e6c6ad095926d60a294849337158c80349518b521522496c07500e61b5c36783a091af255430e472b80861cac9c44373925a235c50f80a1139a1994b2a88d7143e02844e686650e1225444da899b11ae287c4f9837301d2039c03b807500e61bdc1f989f907b6417c2b48f8e92a3235c50f80a12dbe273246bc8d714261b94b0489512ece26d438088ab0f620f349e4832b1432266ca9990da94331b9438088a510fe2864bb5873c943343d41eb835b07820ac4161867114314f269e486b2aed70f5c1ad83c10d220b0c50c53c992a2235cb048a130dca1c0445283cd115621d42f5868f279227e430d53c98d1e5da450c90f507ae0d6c9e4576792a2235c50985eb0dca58241a483d12ece1a3c38090f511560f5c43a840b0c360e9c4fc57698d12219443f8a05246748cc3385767a78e2542919c25505620bda4a8c8d7142617ac372960912a21a3491951f586921ada7cbc3490d61235e32c88d69c7b2294418915291af235c074807700ea01cc0388067005602844e686610c861a3c34f8a19246a388487a88a507ae07d443f976713360f6c1ef89b507965da436983c113e60b2c2e48e3d059a0d248fa8f96aed301d403b86430d1e191436b83c1056219c2bb3c07700ea01ccbb2c6fb2e8a1b5c1d25763879a4f22bb0d3cf05864fa2bafd4c125e15d76191945129f1599631d96bca547139495155878612561ab16c0b92c590b7e34482de98af16cc62b46718d1219c245bc5bb116d48be9179664a9731a24a5c51258412))))) (q (q (q (ReplayFast.packedGroup 6 0x592c72f8613145a268c7338e6f144e1a242f695c50db21b141f9870d875a1c32362c97f013602641e28ead1c6a1c644ab89bd2e9e1b145034e6f813a026c3414e6781c60394070809b0132399a72fc0e301ca038404d80991cbe399e3558e750dae3a0272fc0e300620a4c04e8e670136397c737860f0d06289ab25c6d32b8b038c070809b01323a0687883c89ceb027404d86849cbf397c3368e6e871f038c070809b01323a041c786d30df643c21c7ce8101c6038404d80990c960e3c36b90f12c96288a1c7ce8101c600c43258645071e192c3228e811cea1c3451152af83660852740d2af1d01505e904845ea55f1bdc3258708a4cb192cb254e819d02026404d96629d033a0471a83ae9d03026c04c9663134a3a0471a89c49d030f6c7404e358136026471a4ead813602649324e3587960f12460c8c1255e538270ece351c3a288a73ac0e301c2026c04c838521e1288ea4d8a229c3b192c37b870d0756183407180310516399400f95c5013639d414c8e1d241e47c270ec09b1cea025ca0b8e1c9c6b192cb6897df1d5a194407180e1005e00c41468e65075605bc4868e3506ea3a4cb4483f2afbf194449e4ead8c961c3407280e30062525437c86ab05263ab43088e64ada324d4071801f00620a3473282992b8b09ac72b552981ca038c8b986aaa96f54a41b550e78cb2097c8739234a88f25f426d52a98d125b42929d4b9286221b435e95c49c6f0f34173831b078e08040794e198e2237a632c97de9b8f0f346dd82bf2d4136ee01d81ab2d31358e55785a7197504f61ab813d06d134fea2b8fb70d01287e36f8dbb25ee36f210ccced043238224fec2e70e7527de09f8d4d2eb635da4efd253113127762498499090e37acc008df2924f12046c34779898619fa29dc6cd0e2e4272298c145146908662408df8828312046fa413f843204fc493813b0dbe277cc0381410ef260a210cc13f0dba1b2c4758a1f13f90506c0f814108120cac09f820d124e1b7436f8bd90432324cc098c4107fa1fdc3fc87d9114e52da200c865057738643608606843304fc5ec981f028204540c1980713be1b74658896d13ee100410c92a92e29050609f8bd91b8e050449382bb0a761b742008b1f04be1b74364960f2f0a32da200c5310a7a601c09f89271c6e198465642bb8d921b7436f8c93302652cc34497851921050609f981f028208644b641419b8e607c0c19807288e277c49386dd0dbe0aec0208de500fe1d148f684010942050464989dd2ee65fccaa749dd8dbe2c3425087151a7e0a6c26b8d3b0c5e5e62200d4470082379403f874f105e1d148f6880b13be358c200896f1a8d100609f981f041a1b7408d97732fe605841b783af044608b420089dd1bd2378a6b1d44713be04fcc0f8df31a965dac08d8e712a6637f47038d632557165c88f4ddb8e2a137a0a0d81f0dba14f40a08d4502c25fcc1b797f11bb50aee38a8cdb19ce0424c0c84df027e607c38b92ab304625b466a822104ce018c13582bb05f5606667389df199e601c09f981f27660c04c0c84a119c6139471f8cd1038e25b2c0cc13f0dbe1de46704de5820604046e04dc7b03e060ca2389df124e1b746768d511b8e010408d81011bc9601e09f92189bcb01fc3a291ed2fe605846f2836f2fe310041d757158d8e1b3436e943b08124a84b8a5447827e1b7436f9446a9474a84320428184720a5c14049df827e1b7436f89df288f11d4aba49dfb03e05e40bb8cdd00823744081807f0e9621144ef853d0af5486636e86df2ae9277ec0f817902ee33740208dd1020601fc3a7882f027e249c6e886df0dba55d423a97f11b9a25be272850891db097c58b413f827e607c11288eb124e528c4b7853d0a6215e40a28e37151623b4c038aa092df04fcc0f8225294623ac117821f124e1b2436f89df302652cc3448c912d1a5cfc07984f90a0219fa0a1c6e9243258fa09fd81f0462249c09d86dd0dbe606409f83af17962f7c29e857930522efa09fc36f3032607c11288eb124e04ec36e86df17962f7c4b78a610a7a15e40a1813f177e60a40c18e01288e33846a2816122721d2c03f81031bd5511e250982b304e351c6f981610206511ac13d8271a9605843be9139102a1d2cbb5807f1bfa03dc2688d0ab057338c6738ccf09ca0584282c77d105e1412c14c18b1b96129c6eb5819b03e089449386dd02f205dcc0c8bdf14c214f42bc8143177e3374bf88dcd1ba2609e272982582064d92c10cad904ba2cf2c0fd81f0e2a179c5ec532780c64c9c226581f8e2a607c2f3896cb03f04ec4939821303d608e12f8b18b0434f44c0594bcb03f1c542f386dd196252cc34693d1170160761788266b0371b041b358198dbe2f2ac0bc2610dbe097c55f5815881e0ebac09c6df161a097c5e5581180aa09ac12182670e2e533c88b82fab01f13942bd94f3101620fac06c717094a55eca6782fab0171c542f358098dbe2c4412f8bceb00f1984700580585864fb2c01d6450e4138de2f586e50e0238dc452836510ca181a8e4d1c90c05600603193f2afff124424b8deaaffb08e4bfdc30504fd5fe63a98e44afef02c417f57f590162002bf9c1f12e4d51a62f59468afe3375c2508dcaaea3040c9c954a38dba528ab9ec6c92e79537636e86df18de2f240a28a948e3b1a2438e54a397be1b7436f8c93028a) (q (ReplayFast.packedGroup 6 0x27de1a48343069614143578029005e00d436386cd051a27dca9d8169074a0e846a893490302384c6998e0f196b158409f49f7868600d414686af2a6200dc4fb8cb51af6184ca3e8d86996b0d241a18035051a27dc1a585052c965ab43578029005e1b1c3668e012d120e941d0934903025ae43098d3b1b42347465a813ead73351c6fa8d292fde04fab56c6dd075e37343098d98ac971abc01b947c93ef1abc01b89f728fb13fc23949f7aa6251f46c38343006a0a342828029005e1b747008d8d2d1234e42b189f6a8fb00a40178e01068600d4146834b0a0a5a24b25947d1b355a260b9816902f605dc09793d11aba35b46cc8d2303625e72b25c6dd13ee32d469d947d85322c9a65ac6af005200bc2b485631c1a36848939349040608e414c8de124a235924fbccb50cb22c6a2f1c5e30c22184c6fd45e39b4a183c6cd450599ce0d24010962f02d2333c01b80350d8e1b3436f83430bc651f4226850525ee1984671828d19d20e842b1817f027e3332282c9f70bc60d24b178169199e0dbc08c8029005e1abcba98ceb09ce07cc282815ca8fb27dc2f183492a6233541a18ce128fa17fc676547d99c258bc0b48ccf005200bc01a86c70d9a1ab467784e928fa198414683a5074250ec0bf84ab19d2333427e813f0ac233aaa3ed62f02d2333c1b781190dba199c306947d19c6105422f8811227205842b18ce8a8fb05a4014802f0e2a1b1c36686dd0dbe18bc1d2943b09fa33a42ef957493ef008401b86df08ea1134670848919d1178e1a480212c5e05a4667836f2a62335408c80370dba1b7c66985e308ea51f422686670d5a07940ae8ce10c1a33bc3bd8477238e338c3178cd7062608e414245e399a60d24b17836f0232178c0938129199e33440f5815d0efa20bc4fb562f8dba0ebc66e49f7820e143a2f1ccd3020e54c466a834906960d0c2f1949f0d5a33bc27489f7104e14224fbccef199a00dc014802f0d921b3436582cd241a1d4c9ce8ccb05ce1a0466c830f04760ad43368ce509f244ac079859702ce04e22f1cccd19a6041c38a85e319d6452c414882b23f61e740f48215036227dc6ae812f031127dea9886dd075e0dbc0b488b31a7260240a289f71a9a54262ba8beaa93f00a401786cd0d96449c10382030271380e7018afe93bb0d2c23a947d293e27747048deb1be6121c4ab8ce6a9df515ca2982fc93bb58bc0139509293e51f423a87150e2e0d2c1a186af19ce37ac4ee93f305fa53bc26d562fa8fa3822ae2c4f523d554ee36e83af1bad53fe01c802529fd54a63a98898aa1351f423a834b0116015c6f5949fa8fa38242478e04a8fb51f424584891c1d51f623a947d299e527c9f98def093233829f9c05d27e5527e10c847f0932338aa3ec6af08ea1c543668717069651f4a3c84db05fa19eca9d84fb293e4a9aa77c67b0d9a1c5c03b84ff01e6527eb9c8184a8fb37bc24a8deca8f31c5436f806309b64d36210844ca50f1a7cbc3507fa3f254ac816c01708b93a3e83f902d20b60a5c747507fa0fe0a7c14c8e54a0ff40041528e629fff5524bcd8fb49e57451c10083c09cdb087c2f24e61ac6a41fa729c6d70cf243c2136ce6d1cc209b47958e6d1cc209b47294f37a5962b3a730ce6d05460a9414c8e609e570a747284ef7ae6a1a8c35849098dba242438d85b70b621742484c9090d5e1a8492e86b70e125254a1b86d10e32179c2e885d904065e324e5cb650b5229324d3c6ed2d71256e089895780ae022a490c02300721132484c0a106e6242448dc5b7262d242635b89090e320cac36e87090e1e1be420289932a26269a484c7090b821b449f380a1138e170c4e54903828a58bc8be4027804e196448480270cb2026c77b8fb5126e4a1c481865712363ffc4ad864d12ae0274b5696eb116e24824adc09d0b4a3cac45b8f3692af026c344868d12b63ed44ab5287812e007c04d803104d649961e682fc9fff3ffc2d8949b1ddd3ffe013865912553ebe28985750a853cbe04e809b01320f141e487190db2167a714ce291e5d3cdea4d89e69e57526c4e74f298dc646ba48dc0270cb2246a77bd479004d288ebe1957c804f009c5114eef81ca038404e80992e6d009e01380e5006645cc2394e99861a1cda737c097005e007c04c815702fe076a733c3cb2139038e36986d70c7d009e07180269cbf51f47944e359dea3ebc0da8f3681c7038c386c6f924c9038e38680e301c2192c1f9809b01320f243698708934b00cc00f934c8e1b0384071864b1d32026c04c8e3521e21b4c386426d853e0a9c1528ffe804f09b449e82a5054e0a7c07180d7003e026c0188099134a009cb318a27069e09947ff8385202926964c68099234238d44d283d706a61bbc94345898a36162270ec0f728c1289e04d809906b6451a4e2c1b51ded0e3e7778f2a84db09b41c789c5004f5f7c51680e501c6038401380d701360264325949f1d02281e36994ee938b035c00f864b011645bca4a95290d5d268e76285ff1da11b162ec85ad0b3d0e3e32596550132192c1c791a113890e3e07180d7013602641fa835b228e542a136c6c5071e026c04c835b228e268c70e8613003e00c4136838f0ca2038c018828d1212240c1308e509347007c018809b01320d6c8a3826d27da038c06b897f12ae09841468935069e542472846c5871e387407180e10c96) (ReplayFast.packedGroup 6 0x142427084e709ca343c0ea94369a07249c6a2946528c2040c36f806304d6090467d8d031a261abc27492f70a12341c41486172412487c944d289113d340e4938d4500c609ac1208cfb28ca1c5426d802b0206518c45f834b06861ab427d8d11258e059ca1d829f19e60784a928d02a8c35194166810328c15196a3c9464a9ff0b34a3054799a8a249c6ae5465924e35c668582cd1c39351649382cd19f203dca30892719f203dc047871705fa01a438a86dd06960b3423a89dd0cce1ab46c58d93090213a46c381d50c5e136c6bd889909ee0c4c3a892a703c22182493c2f11a8a35c44938475091a4fcc6c24927816e35c403b8d45124e0bc41738d7d012622fc03487150dbe0d0ca328d910d5a4bdc6c984d709d20c3c27b91dd03c24ecaa32cd7100ee351449382f1012e22fc0b0864b28ca1abc27397531b1d35c66a2892705e201e40b086df1b0e12046b886ad1b2251e425694ff2b16346cb25c05902ad562e36f94dd0cb2380aa7fc8bf05ce1b340e39146a8f3120427282f100ba519636f80b90a12055c4148d1b243e54126b8cd4505e2361c24084e5124e0b9c6be8d931ae213446c4866d08364d9e8df85089ae30bc41738d7d1b260c3c36486811a8a361c24084e5124e024c04b88bf06863614022841525da36246b880752e1a35ea6b8cd7109f250da976d2cd0cda46fe413881d097135c66c78d711b0650ec0c285029ae301a40fa91be9a8b0bc46c5492785e2040c6c548bf86860d2445f80ff01ee359c9218cf6917f351445f84751ae20bc46c28d8b27e6249a6b8c4750e2a35746c5848109b644b46c34d5d88ea1c54a3c84de917f0d0c1a482cd117e362c92194611a1522fe6a281610dbe0b346ae92ed26ce35c468288bf035e06dc77f8d26a6cf1c5416684db26ce518467b536780c609ac120823700561b7c17194ff02c20b34a328eff28c233f467d8cf10616010403f87450e9e1ed441782b5229614249b386691a1e034467a912b0b025dd2a32c6df0e2a1c5c36e8349059a06bc0ed88bf19fa33ec9b38829243e1e94042829f1a22340435692f7075e344c683836f11894d9e8a585091a1e13841018166a5db1b7c6b38d8519f222fc0d781b71a36358603081569abb35141788d8509a235141788d8500ba058436f8d891aba01fc0208d1b0172055a6aec4e326c535160228d4505e2362c246807f0e9e0bc49958d8a9aaf184c6bd4d458862376a0cdcd15273a33ca0b3c71706964a94953809728c9058636e83492a62059c0cd8127025235741d7817f06de05846c68d391aae359c8f1877d105e362c07f92ec82c3066c6ae817f02ce592c36f8d45004200dc226871503361b741a48d5d02fe179c23a83af06de049c0b3811926ce5eeca4f87450e9e47b441781610a1e352a6a2c16706921b746ae83af06de066c0bf8129024e592c9b3958b1ac235148f191390e965ffcbdd564b820603fc6ba558b86921b746ae83af06de066c0bf812702ce046438a936709225eec3a2874f23da20bc2f3949f02c2354c2ff8d509aa71ab46a58d5309d24d429b3c3490dba35741d7836f033604a409381671aca4d9c6a692912f7535760b38d5d020637426aec1672a6236046ae8029005e4a94270803700421b7c6e8958b089a372cb25848d26c549464b68dd09abb03bc0cd812702523574a988d8102ce01e4014802f006a0d0c928943b0319592e9c98dd0a4a3350436386cd073e37241458d99052e08e492852b3acca4acaac5c1670086138423a93648337066c0b380792a6204641a48d8d00861cac1b7816903163534844815d22721d2c9b3807f020638129b3c167006e008436f8475089a37b42468e04a1130dbc06780c103e2554c6f083851b411cae36e958a8337059c1a58343069254c4014802f0e2a0b340cd85e70bbe50dc27e84f909c21cac0bc90891a3634b4021896ca113010409f896d1be6158c6a5496d82064d9a395c0792a62046401a818b02d204bc1458d5d1ba236046e68dcf1b320244081849708361caa0cdc0790dba1b7caba8475033654c436686cb12da04e40bc89f99b021414691496dab4a06bc0e388bf19e233e4282d49f027d066ea9886dd13f2527c8448d8082cf54c40108029005e00d438a834b06860d24282808b08ea066c356957b0cc24e341468167254a1384b2589f702e605dc09785e72fa236046e98d23293e25b2b25d53102321c5436e83af0302060c0bd836f0bce54247028df51a9a38446d08d770c2e0c4c08381e50a8a1cdaa84c9f9293e34e42b18d86a93f527c36e95093011527e36e98090aea380612f8b2a93f304fc5ec98231a35059ea9886c70d9a1b74365816713ee0ebc0c096d1074927de6c08dcb1bb2374c6a08dcd1b3210542b1861713f2097c5ed419b86960084282808b069254c4014802f0d921b1c36e83430d5e27dc35280f302ce5a240cd86452c96128c1d78d810bfe372a0cdc02101161abc0b39689005200bc01a87150d8e1b3438b86cb0c7648f47009787073e0604a4f819b2d725f0c6a68d2f1c1a15a44b657c3ae6e5e762b1855f1a9d5e1e01a923d005200bc9a483852e6e35046e685691ba95cde36e8b190cb232c2b68c20102715a260f0860d08ea0464704953b1aa20dbc0ae877d102a592c31d8df909ca11842b18e0eac971b1c36686cb2fda0e8410081810271))) (q (ReplayFast.packedGroup 6 0xa643568cef062613a496a429999d21abc6769349053233aa1d1c6cd0d8e0d2436e826f05020ebc1d28181059a22c410687150e2e077c36e86df0bce1dec1d18cf31a2a06dc09f8a970aea2ac21d1c107041a1c542f3806d059a079445f8cf107461ab4abd8d35007a0c4c3bb43a3841a1c542f3807706960b343578d3309fe009c0b3934904020e8a45fc07706960b3428293a1027e33e42b09463257a343c2528209224d22c66868d4d274234ba3bdcd0b1a5a4e846a543a3841a0e8c08d93a11e724c5468743a39a6634c414cc5612e6d0a060ea87150d8e1b341a58349059a0e84b178d011a824e8469180530116128c26f426f841a1c5436386cd06920bc4137828107460e84a9d8d810532179c57443a38d9a1b2417882e704a61b1c36e8349075e0e94357834b03aa0bc43bd807705ce058427f8167040222c46678cd919da334414c83a2916301dc04b871500a2533c251803b084e135a3bdc077012e335469c81811b1a346c357813f0ac24d246c7428184de277436686c905e20b9c129820d03aa058438a86c70dba0d243578281075e0e943bd88b1053233546c391250bce5f0c6c648b19162333c66c8ce719c60794185810709ca5f2a458c09700e20144a67803b087e12a23bdcced1b6a35447048df90302024c18581e5020e13943df8d3285031b1c36486450d9a0e84a9d96ad1b020a64575426f85e20b9c10681d50d5a0a043bd88bf04de33523bdc6ad05e20b9c0ea86c70d9a0d241d0962f299e22c49c6877b08ea27da45fc20d05020b9c356892505e2075445f826fa71a1dec13748bf841a1c546678cd919ce024c08384e923fa33d4674477b80a26032137c925041a1c5436486c70dba192433385e70ef6542413747bf82361cda137c06d1b6637d47028d4d01262314272810703ca09ba3bdc18109550a0635682f105ce075438a8cef00a2533c458980d271a11d42f38e1113ee0604a8441d582c21b741a481d5117e0b9c49383af06de1efc1c283870ef603fc14086ad11a6554c492c30b062636da469c0ff00d2365469d88d31b3e369404981e5227259aa140c77b01fe249c1a486dd075e1efc1c3838506de22fc17381d502c22774bdd874523da4784469955305020c4c14b860d238636d430985ff1b6e36b46d584ff2619234e36f8d3b1166478c68e8d590396592a3bdc92706921b741d787bf070a1dec1b788bf05ce07546b58d690616554c0818d748f7f1dec1a486dd124e0ebc1b788bf05ce075403c81610dbe234c49281872c9606bc0e587bf1ab634f48438d6a8f7f22fc03c86dd0692249c3bd81d505ce0ebc4698925030e1b7c0b0964b03960dbc166823b19ee03fc3df4cf79ade34dc67b8d548f7f22fc03c86dd0692249c3bd81d505ce0ebc4698925030e1b7c0b0964b039606bc1b787bf1a86421c6af47bf83aa08ec45f80790dba0d24493877b030e1b7c0b0964b03960ebc1b782cd0f7e35346b28cf799ee478a3dfc1d50476010c1668d052b021ee43df921f105e01fc6a989dc9a0b079c45f80790dba0d24493877b030e1b7c0b0964b035e0ebc1b781d50e2a55443cd91fb02c633d62f3949e924b0dbc0ba83891a32347c6928d1d01fe0c34aa948d38ef60d2436e8927075e0dbc45f82e703aa01e438a813b030e0e2446985e70a09234e6bb8db31b4203fc18595528ef70d2436e8927075e22fc173809703aa0584366834b059a05fc0bc8cf5043e08943bd88d3228d23ae0498e9891a71c5436687170dbe06b41e095bf070a5c5403b88d311d60a5c69d8d9b0ac636823bdc7150d9a1c5c6978d1f1a2a1dec68b81ad078256fc1c297151a3a01dc14b8d290ac624923bdc23b06de478c3ba877b241a471cac08d1299eb249c36e834902f205fc1d7836f117e0b9c0ea82cd19ea34bc68f8d15293e08ec68281af038e49b468b4d139a4a0e149c18d1c9a0b54b40f081fb02c6349467bc775241a560267ac9270dba0d240bc83af06de22fc17381d5059a14146d98d4d0476046c844815d0eea483405c952d03f656046f0414182823812493c927117e025c0ea804306960d0c67a92c71ba613849284cf58dbe058445f892703a201e40c541d183a2592a493cd6d01fe075445f82e71b5208ec0348927054a0a5c6eb8d990d5a01d46e88dd909d233dc3a297bb272611d42408cf51b9533de1878093059a1ed443082b503c207a433681671baa13e46e749279ada03fc0ea88bf008601f43a7882f124e372c2688dcf1ba2138c2848475090233d69f98dcc924f17fc6eb86ad1ba237642469244917f0754021825502c21c5c1a5834905fa22fc682810300fe1d148f68d451a0233dc67887151a1a04fca4f85e7044a1b741d7836f02f2249c67991e319e933de36e83af06de1c540ba817f1a1a33cc2f38d1319ed35166828103117e53fa689d49f03ca058a493c09b077a07dcad289270359341645f8d709a07158c09f49278e2a1b1c36686dd075e05e41d295bf254122fe0ea86dd059a11d44ee86ad0cce183445f8d0b1c16249c6cf862f1be6277e2428e04924f0a5ca7895290f4522fe36e847513ba199c35681d50206125c24088bf124e1b74333927b1b4218bc6fa4927859a277a45fc60d1a26341c3178cfb052e49ec8e694f083ab249c6a28d5d28ca040c4938d4528c622fc1a194611a0634149c9874f105e) (q (ReplayFast.packedGroup 6 0x1a4c94ec6ad1dbd4a1608384e30a0e20a4904976b24ff157c76c5271904a452a936d26d03ca27e475f526da4a201bc04a84e3020e2184412810712dd49461808303060a0c247648ec72f663b7a4b7ce6f12dd490e22f86131db9481e7378ecb02120a8402180810e9e20bc90352199d960a84084830928ae0cec1678ec8a40f1384b79508982224ac470a8e6f0542010c74c508787fe3b3280bc16f1d7d403e124824124c9402e27f86ae9e73092412082f9250a402a137c24100463b1479c826f0115402e1d186ae9e73095406f8f39094a268e25189a31db93ce601c846a9e5b11ac06f808a9e574d24b434eed8ac63b6274cc103010139be23e8ed89c170b3c96d481b8212206c41284f324fd37661c48ecc9b4b11d423f8da49b9f0c3ca684db5862e36d41a74db78e3e3b3a6dac2c3030a36ce27c97e49b575e6c6d4c3851d9936968968ed29ae7478c7604d718946255a6b7c06d0ece480c4118019097935a604995589acb060c7664d179dae343630b84f30212357470a8ecd03063b64761829908fa20a4904845f08c2106c686855f1daa345c76d4d5f8c2e13cc90487a508be00642a74d5d82120c4c14d8d5b890255e2449c295059e224a6acc597229935562748ed69aa7184414e83bb1a8f024c0488ec91a8b0ef47604d438cd21a721ddc30500da480c3b291c1046e08fc42e82cd1d921a741d883bd0cd20eec86e4d3d800600449bf4d3583fa13f403b86271dba009c3538d3501e534ee04a84e30eb934d60fe84fd045e1762694d12d1da934960428e149a3f4a7475f4d17841a07940f18ebf1d8258241e78ebc9a2733c46898ecf03da07c47608ebf220e5822689c4f90182033cb8b86690cf614247649207104d343e6688ecc9a1b004c184810909ca01bc8ee4d05a8ae3b2219ec30902121394037847f1a0a3434ac382a7053a0a8c70a8ecd1d8e3b140c191e51d863b3c0f3833d281e004c8ee433d9a0a3434ac382a31d8a0a9c70a8ecd03063b0c14e8ec723ca3b3c0f3810906120cf416684e500de204c904885d24164e3c0498669208e3b22686cd0d054e0a741518e151d9a3b1c762818323ca3b0c1fb8ece9a1b183c23f84e51a1a117c9048d0e9a1b11fc2728d0d1a1f20a4b794d0d882a3b4400c800906120424682833b059a183c23f84e5243e1e94040827f1c2a3b1c02b92c31d8a0b3c76490470cd24e3c40d88252de5341623f84e50faa20bcb794d039d9a33ee0bd8e1519ef121476c4cf389ca3b5a668c1791d86078ca038ec093f305ec76649f78c4a51ba4eec4a12199249eb5493f52ce9249649295411d3d249623b847b1d61234e05d84de917f3bb4796477b879a3caa395ccdb07ee337a0eacc49150e05145dd419f8b66067a0cdc19b20160c1c807419b86060c3480b416782064c14966416183aa05840cd8cd30e5605fc0bc8ccd19d2333c09f85630ac2338c675807702cd1cae0ea819b19b90e7e33386ae83370d241cf872b06921b741cf83af02c235b40bb8d410336348c038813f0ac615846e68dd502cf07f40b3439f833601c40b086c70d9a0e7c0c1817b1a3235dc69b877b027e158c2b083a51ae635e41048166873f374c0cd8d2302c235b4038813f02ee05846b686c70d9a35041cf85630ac207ec6e68dd502cf13f40b342f19b1a34e46c38d031a35066e0b0818102fa35b20b0c1d502c21b7436f834b0692066c1b783af2c5e0bc402981730116055c6a08475035e07946e881072f4222ce995879e85e30d2436e819b06de0ebc69182cd05e234049ce87570f3a06dc10687151ba222cc6a0872b0bce27e4bd081e12f3d22ce0db804703ca49c2178c3490dba066c1b783af1a46083438a82f11b02179c282872a8eef015c26f428180aa4b120cdc20d0e2a179c3bb8281033622cc0b98dd32432021c96289f8916708343bb82810336058436f818900a6055c05c92c50e2a1b1c366871705fa076cbcd83bd073d0a06106828103191dde0cd820d03aa1c5436e8349075e0e243bb8ce9030e4ea466a85e71163527cc118bd88eef06040cd83490dba0ebc1c488b11a5e08343bb48b183021b741a4819b075e0e141c4820d059a1dec6a688b11bc222cc17382f10eea36cc6c6920d047656023bdc18106921b741d783890eef1c5436e86df0bce55d404392c52a1209be13783a389fe599431d803908e5066e0ea86c70d9a1b741a482cd0336335c6d08d99075e06040bd83a51a3a34ec09f93a10ac6158467d8d9b1b46533c892826f894a1aba0cdc19b04de0a06039834903aa58bc0b5816709c2083436e86df059a33a4c05957508ea339c083850d19ba209c0ba8753199a4e742828ccb05e23352137c19b02e605ec691820d03360d24c05817b03aa0d0c6e9832b059a14146c0924305c634046d480f9036e4e7402392e90eaa1e948e18fb90ca254f473f419b87460a04137816106920b343bb88bf0ef6066c6838d47274234a20cdc107053220a441391fb0ea6066c462c1e50ac6058a45fc6df0302014c0ab81af1a0235046e68dd103ca44f493847778d8e1b3439588b103020e821d1c28104de07546678ce31996079407c8ce90ac6058c3be882f19ce0a662729792850309bc036820d03aa1c5436386cd0e2e1b7436f834b06920b3403b8281075e0e941d18ccf1996079404780f92742333473785e719ce) (ReplayFast.packedGroup 6 0x385407f81e124023b14021929700fa3b043a2820323da3b6c0b1930b8ac23b62900c0c31dbe385407f860f1da6121c10580851db61d1410191ed1ae50ce60618edf1c2a03fc76781e101da3b2c18383f7054e0ce41b7930b24010ce670a82a71d9e0fdc18380ff2ad23b140218339059a0b3c764824921ee43841658ed30c1a19ec9d38ed48187385407f8ecf01863b0410198078e3e3b6ac00d1eb2fff5e6c0498ec88c1f03b431d944c841703fc2b484f111523b5a061c0c303c23854048820b1da6183c27984870e665ffc15282411d89082e10681590322082c04880c301de1a3c70a8cf1300200e4126824104923b1423982a50c7a47ac8d484ef2f263b52c00c0c31c2a3554bffc121012207840768760818703b470a80c3061e0c541848ec91d9e3b2c124820504023afc76097df1d8a010c15292972fe30dbc14557df87e246daab1d20310c2001cab157d180ee009c079831b245a3b2abe6c4e11dae1264be5c1030a195f0e01a83932e515c861438cf10c7618bc31e8edf2f3e3b748d48e152f865c8475f57c384823b1402182a504923b241878093064a00c401595c501e6138427e8edb1dae07cc24c8103251557160fd82091d86571476d579f8482008c045979f1da618bc4d1579f8046022c23a82491d923b7c1878287006a1834279979f08c25f0cb948ebeaf87359476181e52a565ece0838ed6af3f00d4b948f2aaf271a04bf24f2b9dda3afa1bfc2491d920904762803100565e4c31d837f1e563b4abc9c03928fa3bb4769578784923b241208ec5007200c4015830f1dbe5cdc9a48edb0ad23b4cba1c63b28f95cde1878edf06063b2c1bf953aae5308140b74dab9b563b229d2c36f00f201bc27281032e6e1d1490f880b23c25e1cba18ebf274a3b1c1c294571d9e5ca476453a5890e0a7c30993a4ae8701e4b9b874510165e1c243864b089e0e2476384af053e5d0ab9bc48102065ef404297bb1d960a7c7628ec7048246dc1c497371d7d5e1e2728e1502061834240889f00124d92bbad79b1d915cde081831908fe009c03a84e506de0e141c58381051a3b3c30681f121963b44b9b8ec52f761d1440591ed113e005c0ae573783e233c4961806304ca046417188eb1d915ca60f89304a5673afc18c828d06de3b646b28ec31dae5c549598ed2ae2b041c46296ff853220bc3be56e98632514c14892db1d894b1e08a92c6ada3138c20b84b8a9e7013c20a810709ca01bc414882f24125dbca79845f1d7e157c3068edb28ae081c764809304760c3c3988767023225bc0b756ad88ea124c236841f1da14fd69fa8ecaad131834b43ced7063e3b2404983191d960c9c76f806b060203c4076810909d21d9c3af87f30f021a74336871f1daa3b6c2ed85810b2e3b04a0f8198aa2b07c403583752a2a482c90e87a5002a0a12a8ac00f00225452b35c3251a1a3b1a199c4ef0665562e1508abc92df07940f387d59d7e0e4c767437f8c763b4c3148edd01ea037c06d80dd01ae0dfc70a93a91dae3b2c18182cf05460cec3ea882f12dd0dfe31d8ed30c523b7407a8043090e0a9404087450e9a0dfc3e98ecb2b0f0c0c167833a86ff3b5c1bf84e509d23b4c31d8ede86ff04547618ed701ea036c8f6880b008618340498cf12b0e3b4c240837f113e3a6400b874b0f3a562c067830d061e3b3c76f86330c7256fc75f856902ba3b6c1b792f107ea085aadfc39302de04c4b7f558b80d247ac4308ebf03c6079c7608ecf0726501aac3ced7008618bc76e955989323a643a7882f26a23b62aa8c23b06160a5c13f553b9dae550407a81131c2a3b5c08a8ec32a763b1c06e95591da6554414655598226385476b80f509024d8cbdd55518072037c239554189c61394a9eced52f323b4aa9dc09303ca0c2c14b955323d654941b784e709d23b347678edb1dbe54b61ff92f0aa530c0c16782b2aa1315a480b520783e607a475f8ec302ee481c70a54ff901636a487b90e11da618343148461090e3b72a68c4e723b9527e10494798cf61b1636285daa8df3b348f28ec4a8cb044c25286b6a8c320a441291fb2e515036252862f281a11b2a0cc01f013a035c0138ed51dba022c76b84a50d263b4a9fac6ad1db94ea6038811301e54e8676192e900d201e407a8ed9031e0e241c38ec71d9e0c440f38861000625b29cecedb24fe3b6c681880b25d203d422e801300123b3403f8389070e487c76394411d9d4e3e0f3830710c14c16049830d24154ba69749305270705e476652e99dae05ec03984e509c613a47698ed51dbe02742139799225a4ba437d863b010e5ba2982c4e119e238540c78389071a0e0c7639305053e3b5c76e84e509d23b4c76f86272d854dfe958931589ca138c27384e91da63b5476d8edf1a6a5e62982ce1506de03142708ed919e2063c1c68383070e3b3c76b84e5092e3b4c04296c30e8a18348f097cca39b09f48e68084a5d3138404e84e509ce13a47698edb1dbe109c235808926914b6e14b92c59d9a0e2476352c3884a5062942cecd07123afa936c10908ee4b0a349ce6f0d2649b47654693820e106c271807102264a1476d869303ce07940f18ecf1d7e3b0404c8ed926925e4c76f88292412117c30b940707263b1a349c1070836138c349845f24124b0e41492cc8d273b64083841b00de138c04a9793104e209440e88610972)))) (q (q (ReplayFast.packedGroup 6 0x7fc10082031d7e3b3c76d930b2a294b26417914aa403107c991460f9dae05b40618ec703c207e40fb81fb0c1e3afa6f3cecb1ae74a7476e416d8206041c6b940e18c1a05b476980e11c2a480425284a31dba3b446f3816d1da65e6476b80c31d8e01b40f080ed1daa105c2838827104a207443085ff09720c2c1828ec50cd23b24765824305c60b2a900c16d1da603bc23840e1a402030c763831104f609d476792dd01c14806306816d1da6030c76380ef1db25034768936f1dba0a7c96480032401503676b80c31d8e01b40f08045272648043a2827723da2184048800f1d8205740ff8ebe9bcf02546f34f3980fe002422f416d9e7205b2894c477268d05b676b816d1d7e07e41038edb1db2179423e855f18e13ce676b816d1d7e07fc760809103c2030c763806d03f23b0c08382051d9e0c441038edb08ea5342307cecf1d82507c18883750c1d23162ea846082db3b6476b84e501863b1c2b1816d1d8635940fb81fb1c2a3b047678103225105b676b81072dfe030c76388c502da3ce29fac9f91c294bd61ba92f4a5bb473c04252c981863b1c14f92c91db6126c0428745243e47b4a208ecf040a080475f8ec10ac2507ca99520181863b1c03681e123d2024476081ff0402480296dc5f10cf61902964c0c31d8e078410382091d7e549476752019a3e3b3a79cc3751d9d379ebcc8ed486ff12641bf4dab820a04046b9cec31aca38520b6c1e1040a08041048ebf283e379c76d40e1840a08046b98ebe8187030c0708e151bb23ce2070c0e1018607e476180ff00d2081c76d82051d9e36ac0f0807d243e05b4bcd8ec9260a09be2738ed682db376406140e1818603b407380e119e2010c0228ec51da20904146828b0df60e440b692c2818709bc06151eb9b523b3a105c62f0519030e75f80c304150dfe273928a84173b0c0fd8ecf03fa3b6c10595c506731c7c76f420b9d8607ec0fb824b04920f22061ce151b5603fc1058edf2b8a09041248ec51d92010c03e87450e9a47b43e983391d9e030c96e93f486730784100837f283e057a105ce1501fe36ac0f08d5523d60ce4001800500861cdc762830904165f7c76543399b5647ac07f81e1067201f40079454867301a46d581e101fe47ac94b91e91d820c541008ece84df3ce46b28cf103120e041c5833904de10acae2940d25661ad219ccd6503123b6475f8dab1da6158c19c8e6d16310ce67698f3907160e041c280ed04064804124945729f2571430685f11dbe0ce431f4f3981da0a2cbcd824b1e720824900c20307913ce66d5979b01da0a2c125826f1da63ce475f8ed90ac635942f28b189e7308140ff83c89b573ce475f89f91b553ce69008f391b554806bcd8ec9012603b41458023052201ac06d8dab1aca022c7618475240218ecb908edf1dae3b3c18784e925914806076828b0046036c6d5808b08ea3594761979b1d92024c148860d03c23b4c76c85631dae041c272846120fe204418691391d9e057c100941e9e733ce430692010c5218bc76f8ed30673036c88a8ed106de35947618ed709e6105408384770672117c76788110402082489c941f26223b6a900c28702b23b749598ecb05463b148f1c05504d53ce66b28ec301b603b4a26828d05223b1401c836f23c63b741518ecd1d960e9c1a78ed91e723b4cb8a8ed6a3c735947619115281a3b647688ed31dae231489d976e9b5707840768e151b565134a2b82911d8a54bc764836f25b63b7c049830f1d7e3b341c292011dae3b0caa0810303ee507c39b4daba3c63b743148edf1b563afc1028207300e3b3a6d5d1e31dba18a476f862f1da613cc70a96651b563b6c10481fd29b559968f18edd01da0a2c1208ec51d9a599432f83aeaccb385476682a11d9610241ff94dba4023b0a6d5ced30ad23b7c30681e106de058c3be88152836118c03d8013002e1cdc18a830f1b563b3a8f1ce1503c203b46789665054a0a9c76d8ec51d9a3b2cab4944d07120e141c0836f07163afc76780c31d8607dca258ec1283e0b8c8f18fb50eea1e04a7081990e3e3b542c094db1dbd5996103820903fa3afc0618ec2ab8b03b414686291dba5994769828b06de18340f08ed9090605ac75f856302c61df440a8cf308c154be76282a505424fd2a0dc56908c147ae347836f01b603b4145979b052209047648ec501260c3c8f595c52f3e38528f5c36f2f363b24187809301da0a2c1208ec500460a440f080db23d6022c13784751da63b6427985632f6641fa8f5ce15018647ac76e84f30c5e3b4a900c0c31dba385407f8ecf03c203b4034920106de55a4bcd82911d8a3b2431786291da63b7c2799305243e33dcbdd520181863b7470a80ff1d9e03bc678820b1d8a0a847658ecd0d5a3b7c19c8ed30c5e54ba19cc1e1062a13cc19c85691db6080c760941f0c1f024439b4339aa5647f404980131d92118c30694568417030c76e8e1501fe03b412094e9289a3b4c30686291dbe13cc865941b1da1030e70a80ff01da030c76f833924020a94762956928a6183c1b7860d1da6121c1058edb04063b048f1877d227220543a5807f0012227c76b52018672030c76f8e1501fe3b3c0f080ef01da01a4678920106de46dc76280432f160a2cbcd807d0c1a18e431d82371d921d1490f91a91da60c3498287b5274e13c476a8edb2fca602633482b8a403) (q (ReplayFast.packedGroup 6 0x13cc277953c8f773b7c31e8ec700da04bc30687bb1aaa3b7c76081ed0122033406a87850e3e3b6cbee81ed0232030c2ed93698b0206623ddc12f1d8207b41eb863d1d8e01b409880cd006a47ac764823f0f76560476682cd02f638546aa8d69052e4ec476247bb8122033408c87bb241a1e143af819909e613bc2c08ed3229a3b528f5d4f5059518f66ec9368873318d431e86da819b0c0401a80cd0516527c76f91eb1da60e6406680d30232030c678836f06be54ac30686290d52230476e81330a563afc2ed8edb26221df440a941b08fe3b5aa95c0cd060200d4146549f819a0c0401a828b062a527c76753a3806e5d0a8f5c0cd274647ac0668037062a5d0c76f549f9b5203329d1c0cd06024da601a828a87330334180803507320a2a3c4d4e11da90e6606683991dbe0c548f54165a74605921ccc0cd0602046401a878909fe140427d8ed71da63b6c76a936905260dbc73783991d7e15a498893a3a2765daa1ccc035019a0c049b4829319e204bc099839907263b3cbae952aa6d31e2427f8ed309f63b5420d85011db63b5c06680d3023200dc0108029005e33c430686291dba11fc22f880d0f025a54a7088c1026e3b02921d3a31d7d1e2601783010052033401b8021006a33c4b4a8789051a230631997468f1300dc06683010232030c099852b026e3afc2668ec11daa1aac306863b1da62304398c5db1db50ec6a7a9047079103361808029005e00d40618ec7060a0c2c7658ec9019a0ec495282ca87633b1c1858ec906223b3c1de80cd06263b7c06183b109773b6ca4f852b0bb50ec6763830b1d920c4c76f867b1daa19a41888ecf077a3b0406981190b0a53843c488230975033676383131dbe13ec76a84ff1da6106c2808edb00523b5c1858ec9060a3b2c1888ecf01a603340648119006e00840179695077a0ec4760858529c21e0c3c49209104612f487d86691da24da476282390e62010c70a938d1cde490a9c5c1f519a20e1c767527b83e607a475f93831d8546fe03484e702da2184412919c934713a476a938b0cda105c8df437f807211ccbcc947d08de138427e8ed51dbe025493d8ec704923b24336837f094a128470a8ed1082e46fc8ce437f84923b2418782411d8a3b6c0b68edd13463854152804306fe07cc0fa8ebf2f863b3a93dc09509fa3b6c23a84e102da08dc036831324f63b743d58e151aca3b0ca97c1e929a11eae3088313053e09fc3d5882f2f9949ee23a84a5094238547688417008a4674ac48827052e207476284b9048619063368ec88a971a3c11b8039004633c430685f524f60dbc1ae95ed0df60a1c3208ec72af60c4c1428e1523c21d1476b816d27263b44250844d225a152c26d527b806a030c0b74da5806a030c80b84e902da1834035952f24f63b1c124862f1d923b74049830f0eca218442e88250d3a19b476a8da50a1149eea97816d046e00c406183132a66024c04a8ec91daa0c5c12184f71d8a4ea470a829704fe47843a2927aaa670c4c03584e902da08dc061920b0f4a0a141ba8ecd1d9e0c6c46e552f806200ac0f981e503e23b6c7618ecf09fa50ea888c35d222257b2a95c30d1d9153e60f8921f00d605b49828ec90e8a202c0ac800f002e218418883071d8e3b2ca7c8e1528ae183431d889f1da553e612492b32f3534160f8806b02da53cc2128745243e202c8f6815d001e005ca6d8edf07463b4c272889f260a1834682442582da33c49c98ed1084a01fc23a848109323b4c76e862f08dd53ce0f8806b02da000c004800500860574762877d23f6514c40a860d113e3b4c31d8edf29b713a418a920aa8833b3c0f88ebf03ce507e0bc8ec2a4970a6c92550319da611d4818860d0c2e3b1ca298ed91d8a53cc8a550319da610542728475139b117c9048829229501967688ed3082a1394037809d08ea05b406184f9139a3b7ca0f8ec300ca01c408993a925424a9c18d8ec71d923b3c30b81e7282e4c12032c09d09f2273476f8ed31da2030c6788e15095a510430686171d8e514c18c92a11f6e3b1403294572a920a3476480352a765e4c8188ebea88313940b690caa83f3b4c2728ed102da030c6b281151c2a4a84b868ec6939b13e4061831d27522732a06c47502da143a9c5c16d259a3b52991c4ff01860c749d4801f004e55ec76e4d29812a34a2944c0ff00fd020e3d591e1102a1d1422f80090105231624084f3251207d40f98ecf1d7e4c8c30688c4a64712042799323118b05b476c855f11894c8e30b8ec707265522944c48102da13cc037830f01260354430876722721d1440a93232512185c76394532a923b141b7804301025ba475f8569205a4c42944c093061e13cc037816d0ece2054430874509024a22991c06f02da1d9c40a88610e8a12043069288a5bb024c16791c0a59354ac22e460fa65a0816213841f09b10786061830106124ea476540c383c2385406184751dae036c76c895709123b420f0c0c31dae038624b8ed88187030c7638ed701c2139c76d82091d9e081c75f8203283e05b49c5932b0ef9038676b81e10c1e3b0c0708ecf040a08041048ebf283e3b6c76c856102be4b243be40e19dae05b407092dd01863b1c03681e106224c8c75f820729a23b6a991c0c31d8e01b476b816d25ba0784188920b0f4a0dd414280150e6d4b7676b816d01863b1c04880c91d82) (ReplayFast.packedGroup 6 0x1e949848fb8866704c475f81f107ae0ac40358119006e12ec0cc85810cf218d4763823f06663b548a68669270e1edc14d829d0c56385476e84a521990cce08c81311d7e07c425d8199019a024c2c086790c6a3b1c1ba85c51db601ac01b84730c1a0ccc7dc8edf0f4e34d43f7939b1d8519e627e84f71db6161476a4635819a04c475f81f100d60ac4362944f10ba00dc33c8edf0f12183431a94231daa19b434e4787a43a1d261b7828e8d8b00dc270862b0cf318ec239462b89c23b7c277976d1da912ee0988ebf03e2024c03580cd0f0a03540998ec709c200dc239863b072f355476f41338f0e1fc43de87830f4a08fc1ba958104fa0cc49734131806e12ec76f81312a760e5c25d8edf063a3b2c1938ec702660ca47678dab019a3b340bd8e1519f605e404287491d8504ce14d93f482630e5c25d8edf064e3b1c1918ec9047e0c747658dab06523b3c078812f1d8204cc09880cd19e2183431889f71da63b7414e95330f5209fa25dc679072e04bc7608091026604c40668cf109763b2c18b83191d923b1c36287a30f4218348f889f91c2a0a7c76e87bb0c563b4a3ddcec700da13cc79c875e8f431b141cb84bb1d960c64763806d025e3b0433c8091019a527c3af89f91d9a385407f941e8f1300dc23946c5825e3b041cb84bb1d960c5c76483191d8e08fc33c80f1019a046401b920d0f020ae40cc86690cda16042668ed489770e5c0788133026200dc67884bb1d8e1b147698733873211ca362c4bb1d8e36ac4fc8e1509e600d409881330d8a3b340978ec10cf20244066803507120a3c3068cfb0e651b1667882a71dba3b341c4828f0c5a5eba25dc39701ba008425d829b1a2e0a7470a8ed30f423b722a7c08508ea11aa25dcd5500da36ac33c8397025e3b0404881330262033401b87650fa6471c25d8ecf0a9e38546b2913f1d85153e33c806d025e3b0404880cd24160e5c07880370a9e3b4c6818d5e8a9f11cc235860d08ea1d7225dc0f101ba0c84764823f0a9e12ec7694679872e03c406e812f1d8204cc09880cd006e00a401780c103de078c0f68edb1d863b3c9a48d6528760c9476f8e151d963b1c14d84bb1da633dcabc44bb818633c4be88edd0c5611ca1cbc133026200dc0178cf10f120e5c76f86791da612ec76192c71d9611cc916862b1db912ee1cb8edf1aaa12ea31ec6c51da912ee0978ec103c619e476984bb1daa18f4362c60d2f3118f631e8ec700da04bc7608091019a00bc01480c30f1203cc07a876510ba03543c284bb1daa0e5c76f8119006e06642c08d43099919e61cb8edf21e200bc01480c30f1203cc07a863d1d8e04bc76080cd0c2e13cc33c8ec303c64da233cc0f51aca4ac42c7ce6f2af2385225dc3971dbe13bc259802f0052030c3c480f301ea18f4763812f1d8204cc066811923d61b1476d4397a1e2030c3dd8ecf0c7a3b1c097813302620334678858f0cd20e5c36d86791ca63b241b7823f24450e5e3c48cf1018604bc09881330f763b3c2c789f31daa43c4017802901e603d476080cd02320e5c66883f307ea458c765833f0f9e1e04a7084ba93e719dc33d8cd10db5163e878802f0052030c3c480f301ea1eec767863d1d8e04cc098812f019a00dc67897170c1a18c44fb8ed31dba54ac76a89f3099a163cbaf8ed706de139423f92f98a124be4141552ba1e200bc01480c30f1203cc07a863d1d8e04bc76080cd09d64da40f18ec31aca4ac4737872d1c294da66819796a3d701b404881ef01aa1e14a7050f1805e00a4061878901e61eec767863d1d8e04cc098803719e251e476e90f11da644dc2528e15053647aa878c02f0052030c3c480f30f763b3c31e8ec721e23b7c68b91eb9d963b341c383ff0f8943c6017863d1d8e1e24a3c8edd026604c467889f721e23b2435586ad0cf63b2c76b8ed5053638546b286931d8543c609781310f763b3c15880c321e235be1c38ecc99a30e5c87847899e721e22411c4f91da91e263dd8ecf0f123b341c38cd08f13138431e8ec700da04bc7608091019a03543b2878510ba1e2476f882309ee13e476986171a860612411c12f1d82024406684e10c7a3b1c03680d50f0a1e2476f920b2412046476a94e11db613f476986170836340c22f478982321e223ddc12f1d8204643dd952b0f0a208c3c4c50109f61e2476d4823aa561e143dd8f39025e3b040f683d70c7a3b1c0488133026203340178035018633c4411860d0c6227dc7698edd28f254cc76491eb26d219a433d8edb1daa13c42c28d6eaa6707b40668119006e08fc6b491f1033213ac3d185811daa4834c0484cca8f3030c14e829f1d964ea470a5369a8f247aa411d52b0f0a1eec79c812f1d8207b431e8ec7023200dca99954110463b54a9e93692255208e01b87bb2a8251f47698f39025e3b0404880cd03da18f4763806d2a661d9c411841b0d56030c33484bd2af716042ed55418f763ce40978ec10c7a3b1c01b81332a6654ac3c281191db61e24760953d13e727cc266553d80da19a433d95d31d9154eea3e8ed2aa6751f46798ed2aa571eec79c812f1d8207b431e8ec700da02440998131019a33c406a8ed709ca138c7698ed50c625e623ddc7bb1e7305b476b47bb9dbe1eecc03949f006e4cd47698ecd0c7a3b1c30b806d025e3b0404880cd03da482c90f920902f633ec79c8e14a93f))) (q (ReplayFast.packedGroup 6 0xdbc39b45c5818a3b0409b80c11da604c401b8021005200bc01a8cf105160a34b8486231dba4acc19e8eca872f04c475f8ed71e72033408c8035072e1d840f88ecf006a0cca231c4f925550e5e0608ed30902000c9b24339806a0e5c7638339064a5fc419c81311d7e07cc0608ed30ad2031476080cd02323ce490e80930d890ce679c8ecf01823b4c08c81311d7e118c0f98569019a48741f1833888c70e5c763836f02623afc0f98035051e5a24145439781823b4c2318edf0c2e04c475f8569018a3b040668397012602f47649515077a3b3a1cbcf39072d118e0988ebf03e603047698569019a046479c91f907c703147608037012602547648ed509f619ec0d584cc872f04c475f80cd03e603047698569023247e2099d3b52f2a118a062c0c11da604c475f80cd012203147658dab02663b6c2789712826703047698cf3005e031476581330052030c6d5839701e604c475f81eb012201ac06681190ebe1e040cc83bb8b024b02062c3bb1dbe031476381311d7e07ac04880c11da6033408c8f391dae139476697130e6e3b6c1b783752a5a3b3a1cbc3bb1dbe04c475f81eb01220304769806b019a138427d85010ece3b5476d8ed7102a106c2b48e6f08b904ce6d583bb1dbe031476381311d7e07ac0608ed3019a046406180f106520c8c7678ec906ea04cc1cb819909e2160439843bb818a3b1c0608ed30b8a0f8c0628ec702623afc18d8ecf06ea3ce41dd43e39e72030476980c51d8e0f8c2e2cd171d950f8e0988ebf018a3b1c1dd8ecd06ea3b3c1f1854f818623721ddc0c107763b4a1f1c0c11da613cc0988ebf03d60244066811906de3ce439b40c5806a03141f18dab1f4a3b2a1f1c191018a0f8c01a8749072d0f8e0608ed3026200a401780350186138427984f11dbe3b6c193829301e60d7c09c852b25810cce6d4828a818b3ce40628edd0c4618a419980c11da63b7c1ddc4f3072f04c475f809103d604640668736866703047698edf09e604c475f81eb012201ac0668119006e00d4061836f0c563b2c6d5828b2f361d7c07887810332160434084cd1daa538439840c581823b4c67981310182064432580c5064e3ce43198ebf03d60244769806b019a046401b8021005200bc01a80c319e2035489c85c526223b6c28085db0a565c2414540c5ad46038c31f86d5027103061cb8e150d2a18341f181311d7e033401b8029005e0ccc76383751d9e031406081f303ca07ac76d8ec31d8213f41de943b1d923b2c11f829b04fe47843a2854e818b04c475f83e306663b1c76683751d9e0e5c70a80c50d2a18341b780cd01861ccc1dd88dd1d950eee1cb8e15018a1a5430680cd006e36ac14d83bb09fe11ac23a8d3d0eb90eee0668dab018a1a5430683971c2a0a6c6b48ec902623afc1f183751d9e3b7c1dd80911a891cce18d83211d963b246d5829b1ad10cce1f1836f006a48f4bcd828b1d963b241928dab06663b3a1cbc6950c1a0f8c1b781311d7e00d46b28ec303ca1ccc1cb8ece8e671ccc0988ebf1aca3b0c0f280c50d2a00a401780c308ce1294a328ed71dba03cc0b6832906360c9476f8ecb1aa63b1a399c03700423cb225dc0df08d5031625d80c51d9d12ee06886950c1a0f8c1b781311d7e00d41cbc3751d8e5a1c14540c5818a38542708029005e030c25d80f306520e5a25dd4650c1e3b5c2738eda818b0314270869507c60dbc017803501861ccc06e84bb1dba0a9c14f8ecb25423b1a399c28b1d8e0a7c76e84bb8c4e0e5a062c4bb018a138401b854e897701e4270869507c60dbc0988ebf0e8a478476b84e909ce4c5476f8edb0976189c7638edd06ea0a7c3998ecf1d9a54b408b47338d2a18341f181311d7e00a4061837523e23b3ca128ec88d2b00dc34a84728a1305b428446c5877a3b2234ac1311d7e033408c84e109fa13dc76d8ed51dae07cc04a816d23f204c475f84fd26163b6a1f1c3e309fa3b6c0988ebf09c207cc76b816d0232033427b8ed5012a1cda1f1c03707c611aa33cd7791db912ee27493a31dbd0f8e1f1877d105e503476b43e388ea04c475f86791d9e1a5406080d103ca12ec7618ecb1aca38541f18ec705363b5c066803708e6183497c43e3864a0f8a34ac1311d7e04640ae467982623afc08c81f102b918d631d86b48b2b0a7c69e91f6897704c475f806b019a00dc2ca831906360c5c7638ecf1d9207c404984bb1e72482a2cac1311d7e033408c8037005200bc0618cf101e64ea407a81151dae385476181e502ba1cdc89c809100061d2c760807f026a04dc23a8499226e3b721f1c02f0052030c07981311d7e00d467881f303ca07ac76d8ec31d82165409a839905190cce04981311d7e033408c803503e20ccc76583e31d8e0c6431587371aaa3b7c31d828c8c570c642e2c0352fe10f8e2e281311d7e0dd411f83331d9607c4049806b019a00dc01784bb0f72482c15c86690d2a3b7c18e93230d5638543138edd28f24742199c1311d7e07c4049806b019a00dc1f18ed506663b1c1ba85c50976482c2718ed686670ccc2e2c4fd09fe0ce476d433399e20ccc7608135026e0e643c443e386663b0409b8135006e33c427b83e30e663b1a1f1c4f706663b040988ebf03e2024c03580cd023200dc11f837509761ee43f6920b05720acc1f18669066235648e18edb0f4e172489c94d28977) (q (ReplayFast.packedGroup 6 0x514c0f08ec68723019470a829f054a3b1ca298ec4840b009c76b80651c2a13ec76a84ff1da64a3c40a874f0a023b6c24c816d03c23b1c31c807f00ca38540608cf1000a01140218ed11d8a46dc12092c306de0e4492141e180ca385414f808480cb030c03880651dba009c3078edf0d2a08140f08ecb063a1a9407941e19dae081434a860d03c23b4c3078edf00ca3b7401380710186139423f8733064e03cc27d863f1daa20a420d9416840b1a5430681e11da6183c76f80651dba009c03880c119e203740898ecb1dae139423f82051d8e18e439882a31d8a3b3402a956904820e0401d88c12586104c2168ed108be3b54904926c8e631a543078edf040a3b1c31c863300ca3b740898ecb1dae0784769847f09ca359476180c319e21cc475f96f3105a1f4c89f95bf1d9d1cc61028ec700ca3b740898ecb1dae0784769847f09ca03d434a860d00de3594761807101820794b798829105a209490487d308be1904230913f0026106c7688ecf10c23b5402b97872e5908160f08ed300ca3b7476b81131d96037c06e802728f2081234ac1e11da6019476e80270d2a3b1c39880dd01be044ca3c8ecb040a3b5a398c1e11da6019476e86951d8e184c3078edf004e3594761807101861ccc765831d0e623b5c0798ed509ca11fc280841b139a3b6a399cec703c2019476e802700e2030c14e873301e6033476b473380ca3b7414e81e11da6184c3078edf1aca3b0c19183291d923b3c39991f08d2b183c76f80651dba009c6b28ec300e2030c193978b28ae5af4a26896f1d92008c762869501e6022c23a900f1aca3b0c3078edf1dae140476d816d09c2024c0f08ed300de1434a68882b06061e74765821707ea5cba34ac09303c23b4c03780651dba03d40898ecb1dae0c0c16782a309ca47020f0c1e10c1e3b7c34a84ff28ca11c20f0c60f1dbe4c8c76580651dba18ec763829d1dae27e475f81e11db11a563078edf26463b2c27f80651dba009c6b28ec300e2030c0798301064e0c8c1948ec71d923b3c14e823f0d2a183413f87338f4a1f4489f46959aca3b0c3078edf06523b3c0f383231d92024c9918ecb00ca3b741938ec7053a01b41808dab1dae44fc3e6886109c63b54213947c8c1f1a3c03286ae840b0c14272847f0c265bcc41492090f4a4cda0f0c1e11aca3b0c0f2830500da019476e8dab004e01c424a94d11db6183ca32820509d23b7c9a4940d1d9e5e944164205860a01b48ee41e1860a019476e80950196004476a842709ee3b6424a96f310521e94984827e80cb078476f80651da6129410290cc80cb0194765925113f23afc76b8d651d8605b476c869389ca079423e85630d26004c83f41e180ca3b2c9288ed702da359476189f91d7e079403584e903c23b4c76c82990ac65182349c47d0d2907862528d291dae05b427489f91d7e01ac0328ecb24a2359476181e525a901966b28ec3283207840328ede83c33b5c6b28ec301864c8c3988ed30d263b52032cd651d8650640f0938d1da23b5c6b28ec3094a3b4c81886931db6019476a41e1a71a3b444fc8ebf1db207842b185611da6183c76d41e19dae3b642448d651d8613a40b689f91d7e079463885e50c1e3b4c349841525923b5427c81e08e6313ec18e93a88d2b07942b192c88c83139423b92fc8c7f139473796f2819b3b4c763830500de05b42708d0d1dbe13ec2808ed51db6025420d8e6f019a482c904927f08b903360f48ec31aca49fc70a80cd2ed518ae1958edf0a023b6c037816d09c209041248ec51d920c0c90392dc8b8b3b2c6d584ff09ee3b7c76a828d048209247628ec9054647fa1bfc1f303ea1f52105c37f0415163e27e84731db2125c0b680390826109c76a84e328ae5af476492ed1dbd0f8eaa48ed7072f3b341c9c36f07120e141c583811d7e341476743398182030c2b18ebf072605ba199c29b1b56487c042431f9d7e07c468f4137883e2772099c319066504c60f49444818b0e0476640c181823b4c6798ed7018a0c7c76140c5872e3ce40608ed31aca39bc70a80c5019b20543a78084818b030476980c51d8e39bc017802902663b7c19c8edb2ea63b2c1cb8d651c2a536430681311d7e033403581371e720f8c98c976b08ba3b5400c8d12872f04cc76f80c51d8e0ce476d8029005e0c7c7618d652ea6385414d8eca863f04cc76f83e31e7204dc0988ebf019a04640f291f882670ce476d831f1e7204dc0608ed302623afc0668119005e030c1cb8ecb1dae04cc76181e5115238549d484f91daa02548fc413382660c7c19c8edb00520e5c7658ed7026e04c475f80c51d8e3ce406680c11da6185ca8a8ecf005e3594a1b84031cde385427c972f28920a5c76a88131d8a217417186410d3904ce76b80c11da6031476386171e7204dc0988ebf019a04cc0f28ec31aca163a1cbc0c11da6031468b8ec6863f04dc0628ec701823b4c0988ebf019a3ce418f8edf0c2e5454767831b1d9659ac76b431f826e031476381311d7e033408c832906463b3c76481f106ea4ad209bc0c11da604c479540c5818a04dc0988ebf064a3b3c0f89688826f04c475f80c11da63bb406283191d9636ac0988ebf064a3b3c0f8831f1d92024c0668119006a1e1a062ced71e7203147608137026a04c475f80cd023200d467883971c2a359476181e50b8a3b7c46083e30526) (ReplayFast.packedGroup 6 0x8fc04984e500ca385424080c5060a0a6c6d5806924ea019470a8481018a038c7638305053636ac8e681f10859038e06280e3064e476a071ced700ea031419580651c2a030c0718edd004e0a9c24c80f302da1714769833d1dbe18ac28084fb05263b6c76a836f06fe4a142b481652ed6001440a874f040905b676e80c5065605b431a8ed282db18340328e15093203146d5833d1dbe13ec76a928f102a1d3cbde40e3818a019470a80c319e2038c76984e502da1834314862d0c463b7c18481e104160a847628ecd10364794ab483890d3a3b3c1c08ebf0cd21c7c36d81f11db61ce476a84f90b264a32105cdab00ca3854102803d0012010c44f8ec5102609043e992b704d1078627280651c2a12046d5936282db038c76980c50656019470a80c3289a3b1402182a1040a1d343e99219051a18aca6340e38c5e082a062c0651c2a3b2c0718edd018a05b4763862f07c505b676b8ecb018a01dc061847f02da13a42718edf1daa0c7404e80f282db3b2c0718edd253a3b2c0f083911d920c2c76b816d00ca385403484870126482c3d28fb906de11fc06280770182030c2348ed5013a03cc18d84051d9d11a676581e107223b241858ed702da019470a806908d2121e23f83911d9208fc7668ecb018a01dc0f080e31dba030c068944106360ffc07986ad069e027476f82cd1daa19b46e7447f87223b2418580651c2a3b3476b816d1d9603140f0806909c213f427b84ff1db63b5476f8469271607cc75f44698cda024ca3f439180ca38542348ecd052e3b1476b816d1d96031403b806901864a9c1c8925509fa13dc27f840907fe3b4476d8ed51dbe3b0c767848d012a0c4c0f394d088d33b5c0b68ecb018a01dc0f080c31d9a11fc953846909c213f427b84ff1d8a3b6c76a8edf04720254a788313238e133c901447f9d9a3b5c0b68ecb018a01dc0f080e31dba019470a806901863b24049830b23e21e948e3848708fe03cc27084fd0eca3b6c267d38b29be3afa23fcec9013a24d423f8ed4890f3b24049816d00ca3854034831d06363b7c767944129b511fe31086270d0e3b7c336893688d33b5c76580c500ee019470a80c3254e495427b8ed11daa11860228166818b3b4c0f080651c2a3b5c0b6848109ca03142438ed4885b0dbc6878ebe880b0dd480b42efa60a1e947dc40c5818a030c04e92a11d8e3b4c0328e1501c63b743568edf1dae0c4c23f82971d8a33c4202871b05de099a202c0651c2a13940b681e1099e432c7684391862e541a062ced303c2038c76e80651c2a33c427083910e3210b423486ad1dbe3b5c2028ec71f6e53bc230862d09de3b5427c8edb118a3b246da80c50db513be0328e15090205b4243c5d5251d101616684e100ca3854189847f052e3b141718ec9118a08fc202447f80ca38540b68d5a88d30d242164461af3646dc17e442d81c6078476e86ad1dbe019470a8ed7090205b4b9784e100d210b476382671d8a3b3420483ff1d863b3c1c981e72f363b24bdd921f260910b60328e1506263b3420483ff1d863b3c0f387391daa13e4c0343919da633c421683912e5d10b616680e303c2138476e80651c2a33c43568edf1dae1c6c17282ef1d923b1411d88c5080b373c76d866d10450e462028ecc840b120474c4167891a059a0f0ced701c63b7410286ad1dbe078476386171da618341c8897d1daa13bc0328e1502da10b418b834f05c63b1414b80431db2125ca76442d82da038c76e86ad1dbe078476386171da618341c8897d1daa019470a8ec9085a46cc768442d89de10b21c8c1e11d8e038c76e86ad1dbe0c4c2508ed71da20e440618077254e3b2430697991dae13a40b680651c2a3b54216c4170cda12e440f921f272508160f08ec70c1a038c76e80c30d5a0d1476f8ed70626185c7698077040a11d42508ed107224a9c0798ec9013a268a1c8c4fd09ee3b6c76a809507210816061820509fa3b6c8438db68723128476880651c2a49ec8df420580ee03cc019846c83c3183410240e380ca3854071860d03c21182102c06507c638520f0c0e3004e030c30886131dbe3b4c18e92fa81c7019470a80e300ea3b1c14f893101c6078437d807700ea192c503807307423b4c0328e15274a3b5a0f0cecd01c60784074854e83c3019470a80751d8e0a7c0398f391d9e0c4418f40e3804e019470a80c1018633c4071829f054a3b1c7628ecd254246dc120838b09c20e0479c92c31da207848658ed283c313dc26c40e383c23b7c0328e150186038c7638391254e3b2479c91f123c21d1404280651c2a126c76c40e3840a078476f80270c96030c95084691da6038c76b80651c2a121c01380c119e205b42168ec5236e090437d92c31da2190402288150e9e3a62234c4e1018211a476b847f007a44d41438da488ff019470a95591dad08160328e15040a11861f18ec688bf46a4146442d80ca3854243804309c2030406193a701023b543a284f910163b6c230941b250a5422102c1e11dbe019470a80c306260e449538ec91e7247c48f08745085a3b4c2798204885b019470a96ad00ca34921c8c31300ca38542708f39040a3b4c27e84f71dae3b6c76a84991a761eac0f781f5047e3b043628ece840b121c39641e1804e019470a80c3063a3b5c079816d093213fc27d8ed31daa4a3c40a874f040a0e449d380431d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33cc76980d1019a3afc06280f501be037406b80651c2a0dbc0088ec71dae13a42718edf1daa109c8e880d9a8f24c8476e40119dae003e6798ed300ca385427384e91db63b7c31d858e800f003c0038ec7002200566d480cd1d7e031407a80dd00ca385414891b91d8a0a841528ecb1dba04543178ed71d863b4c79588a88023004400a87450f6a033475f81eb1d82003c0038ec71a8e059c76583bd1d9251bc11d95288023003c0038ec71a8e033475f80c501ea019470a806923d2001402187371d8a0dbc06c40078022003c6a38007002a1d3c41780c5019a3afc0f28ec32562142406280cd1d7e079476192b100ca038470a4015818a033475f81e51d864ac407a8065002a3852003c16d1d9600440668ebf018a03d406f80651c2a01a4430920b23d255943a287a5000e021413f847508ae18342388ed282db00440078d4702cf033475f80c5022a3b0c0f28ed701ea019470a806910c21d1400ad31b1db1004600780cd1d7e031407a80df01ba035c0328e1500d20a6ca3c8ecb1dba045476b8ec303ca351c430920b0e8a48249c980111da20024002873704ee227c9008ed28023031407a80651c2a038403f400f819a3afc06280f501be019470a80691d9e07c40088ecb1dae003c76383752a4a0a7caa98edd002a3b12007c0cd1d7e019470a80c500223b2c08a8ec3001e3b3c8db8ec53002038e0328e15236e3b1402180c507c6033475f8ed703e203d403482a5247a5e6c76e824b1d9218b4982921f0849004600780651c2a0044150829b01c63b141208ec68023031407a80651c2a033475f8ecf03e20044a928ec68023003c0328e150022010c76280d984820314060c0dd051500460668ebf1d9e07c40328e1500d2031407a91e9001e3b3c0668ebf018a0374049800300223b240608ec50486038c06c874523c20594ab48ec682cb0dd413e40e3818a03740328e1505360a2c76340d9818a03d4032807d1c29030600780cd1d7e3b3c0328e1505420304763837512150306bff800f9d9e038c763816702da3b4476b80c101263b2412480951daa031406c93e11d8a003c1b780cd1d7e07c407a80651c2a0594765815d239e5eb20b6c167001e000c1b780cd1d7e07c406280f500ca385476b848d28aa01fa0b3c0cd1d7e07c406280f501ba019470a806910c2482c3a292091dae05940b38ecb1da207249cc82a11dba3b14a74944d1da618343204167819a3afc0f880651c2a01a406280f510c21d1406f80d901ae030467881651d96045c76683810716059c7628043054242249458ed3093219e20b3c2412585059603283971c29038e1b780cd1d7e3b3c0f880c501ea037c0328e1500d25494aa9829f05363b1476e8ecb1dae0056071886124161cdc3a287a5000a00549c9807f050a3b44240860d26de3b4a071c0c51dae033475f80f500ca3854049800f1d92057492a91391da21d2c9c940cd8182030c0b792c501c63b2c0668ed30182030c0b780c501ea037c0328e1505363b5c08b8481045e02143a285d92739038e06080c302de038c6b78ece81c7033476980c1018605bc974836f01c63b1c0b286170c2635ca0b2c0c501ea019470a83112aa63b1408a8ec303ce01a48658ed124aa0bbc76440e38182030c6ec816e819b3b5c76c80c1018605bc974836f018a03d406f80651c2a33c424b80e31dbe033476581151d86063c1c98387071a0e0c7638ecf2d860c440f3860d0c4e165476e40e381c6033476540e380ca385476c84970182030c0b780c501ea037c06c80d719e204540c7838d07064e84b61842b0e8a152c01d803d00fd033603280c506564e0c08b40c5819a3b4c0b280c509fa49ec76d40c5819a3b4c0328e15018a038c763829b02ca059c75f81f11d9e030c03b94251d920c146d5816d0e8a1d348f087d323e20cec705860d059a3b148d8847282cf3b5c0668ed3018a038c763830500ca385414d80c1018605bc1b7816d0e8a478413e8283000e1834bcc930d1daa059c768416d9dae033476980651c2a03140718ec7053636ac0e480851da211d498f41659dae05940668ed3018a038c763830500ca385414d8dab02da3b44022848d251634f404a863c82db082c764809b02ca03347698077018a038c763830500ca385414d8dab00d2030c20f816d2416025476a84f701e60c8c76f81e10c1a34f4134c475225907860668ed3012a3b5427b80e31d8e4dbc2a286111db905b60668ed303c211ac0f080cd1da613dc76a809508de18340b6420b9dae05940668ed3018a038c763830500ca385414d8dab00d2024c11f8d69289e482c30687bd243e0724768841f03c225f4a758ed51dbe19b415c41e180ca385406280e31d8e11d419941c9808a123474c416d82ca03140718ec7060a019470a829b1b5601a4ab141659dae09bc76d80c501c63b1c1828dab00ca385414d8165063e3b3c0668ed300ee13a42718edf1daa02749a441658182030c974816e819b3b5c22780c501c63b1c18280651c2a0a6c6d580c31aba033424084e51dbe0594764809b064603cc0398ebf039223440b641c983e20724767416581c63b1c0328e15018a0a6c18284e51b561204396860d1aba3b7c22780cd047e05947679717066619a43dc82b8839303040618cf103d607cc0f28ec11db63b0c1d9871b039216440d6416d80d249d20b2c0e31d8e) (q (ReplayFast.packedGroup 6 0xa600e802900e22ee25f1c6592c3d2ea65d4879a97bb1bf41d74bd380ee12bcaf84bc780c64bda5dcc15703152ea68fd87bc9187097c4614b41988616a454148a19f9a3ecc7e38f751142390a56ec68919392a363448c5c861b0c4418690428ad7146c2e1856a94d305340aa803a8f9f078c3e7416586220592349c1070d250a66083829894030f34b8e49f982025ef20f6c5a927a9064e0f6819293e70a6ca2149dd89d654623d0c6c90f4127362729128934716ecb3d498781ee5ea24c2c34925bd260e01f97c89303157cbb8496f83625d9a4a8c5af27b510160e28404926f023c77545398d1214e2492c0712eb123761b0969c91a30f3cba048c58d12570a461c6891f2522a627496ee913f1a24b65488b8d1a55aa42fc5b12e1d208e1e89724903f0d74af6402d8cd200b240dc0ab2b8d204e42f97268fe344b426d47ef8cfe1a1427f956c8fdb0f2cb4c47d580be464a3e7c0f9255d1ef60f597b88f7701ac0f887648f7303ecaa347b78b2e44aa3d5c3230cf64f123d4c6d129891e9e3d38925090a11f423c8e9c8f4f54fc3d3849109123a923d3d0bb092e3a6a3d0c6cf0dae0f8a192c3250521048e0918be88f0f1fac368916e8ec31f9c1bc46158d1a44ccaa545cd869249a4b92456d89624c34257448787a6121a224c15508921552279d54b1c46460222cc28704a5101ea87872486e353549a18552850b16e48b642578dee469a11ec5eb2d8d0576106832b24b5048eb46878717e2048c0ae953917a5057609185b50bce1e845ee41238f4e1e1c5f884070d5e192c3b088a3107643bc45587b1114a1acc19585c115ba05743d485cf17c62f7428d86e3234615ac2b684f30245057656e87a70f0e2fc420386af0c961d84451883b21de22ac3d888a50d660cac2e084e10b9a2f745f186e70a36468c2b5856d024707c43258981130a095c5f686150c2e116444b82ad0552048c1b88043047a1cbc3ba815c84af07c418a864b1302261430686610d3a2f1c44587f30f4a1d9c03d82af055a095c1ba82848f532b743c38bf1080e1abc3258761115e1ff445287c30d66260c4c39163254a2ee45a0918104565514a5781bb14d11e9e3c38bf1080e1abc32585c122b9101e2db84068f4710c42599380880f2f744c389830bce1cb4325868f0f0e2fc42e0840717a615d48ae44078a02101a3d0c98713061cb432585b50dbe1e1c5f886e70aee2f1c3308add17da1c0445288652a964f645a044078b6a260c4c384070e5a179a203c64b0b6a179c20384d72fca1542203c20d0f0e2fc45ee86e70b8211145e3857725a65f648ae868f0d660cac203925b17711e262f5864f0c311e1e2e085b70bce083411890eb1772288c5d44761aaaa2f72137c3d104dd1d760a289508e93113402e91208e670a548a4473183d2079c461472d94021ada362c5bb0aa11a5616482528d0f16e42f34679a31a0de2320c6e9247518fe3d682aa8c7b097c310463b90e65b1a31ac8311faa225a317c04b087a5e8c0514621913a1c4c43487e10c4118ae346826110ca1f64310d81b0c0917a62f486b929261a02307c0d30daa5e322eac5bd079e077a2e2d1630021165697186848b27400481083751f01164601c96508b1f079410a454f8c525e2a2a5c64d0dca486a215c42b08d514260f292d689df16a4ad944cf80ba4ce2243c3a728bd11feb6f9221251111a6bd091cb261d10b6276942c884b04a40d64405825207dc0d643e3885611ba1cbc68509a20bf218fc25f063e0db21c9c5f901a50e46aca8604871b453496d8fb487170b0c93243838b764c5a1c0c68928cd0dfe34f9204867b1a8c9a2433988961552199c69f2c850c7ea43860685df08bc2f242a58b522a32145c09d09f250d2141c3cb081909f638c840c84df0d24205426585b24b841b3424b888a5f12124c51b2dad09063b68148841744c4b2341e186f615848c7416d8cc23e5a0b3c659163104ce1ed96a881c708242ec40e185861a1206cc03b0bf20b24069c4c90d09033e55885a9193d0336b558c9e818b16f405a844b09b9030e36b86cf0739019627381f510c10056194943880230f4c207400f820e4db2003c01506de030c76380cd1d7e001c062800f236e3b14b9b9774801f01940078010802b019400780c5022e030c7638007019a3afc06280cf1d9e005476497371d8a09040994015819e3b3c0618ec7002a033475f80651c2a031407a8249077a3b0494b803d00863b141718264819f031476b80c31d8e00540668ebf00ca385400380d3019e03d418a94f31dbe01f43a294f92a41030e766800706223b3c1828ecb07fe0c2c76483131dbe031476b8015019a3afc0328e1501ea037406183bd1d821ab476e83f309320dbc9488084802b001c06280df01ba035c00a8ec7060a0c4ca3c8de6802b001c06980651c2a005476783071d963b5c1cb80e2802b001c0698014801f001c06281151d960c1c76783031d920c2476f83051d8e034c0328e15001e3b4c06c874529fe0ce476c40d9818a0454765800f1da6001c1838ecf060a3b1c844946e801f001c1838ecf06063b241848edf060a3b1c6d490f6800f0314003937f00ca003c008c1170189003e008800719e63b4c06880cd1d7e031407a80df01ba035c0328e151aaa3b5c76f84e709c6003c76d8ed51d8e109c766952d1d9e0364a924011800e) (ReplayFast.packedGroup 6 0x3c4e87e81229de70f5492745bd8b7a48da778c6e724753b2612e954b0662155e43687b31d91007600e85569acb00746b24e6f803a39ba6d4c01d1b51369600e8da48fab00743ea4a69803a29a23f6c01d0fd9341600e8d048fdf00743f7472d803a1cb22cac01d0b290a2e00e828a845300741144eed803a46d22e2c01d0b890cf600e833c9dd700749f04015803a005271bc01d1c6d371e00e8dc69dcf0074b844dbb803a36ea76fc01d27913b7600e96a09db70074bab4ed9803a5d4a468c01d11a1088600e82209daf0074b9643e7803a0f9a755c01d1d5539ee00e96829cd30074b4a4e5d803a485a72cc01d254d2f7600e943697a70074a124a29803a50ea50ac01d254927b600e93b293b700749a449d9803a458a4e9c01d224d03ce00e80f28077007401d49c7803a43924e0d12d0c91266e2d48a8e8ec7097c2f58353110e1d8a4c9c5b72d1a179c9d5810d25e63434012912a931f1a343448b6e854b1694152498987a6461a4b4cf6316d124e632c864d160d24c6221844b01b1245e00e978d03564f9c26483bd0b2a1a0c9a480ab1d4d243e16193e901c123ee1e78f8f18ad1d263a4915891ab14042ec47a9879e460a06cc01d2f1a06ac06c46538db6184e00e92e2882b148c9f34373803a025cb25803b21ca0d5622186c481d71bec23940e9882a10f2073c29519ad02867348e59052a39ea00ec373003a01de118899680eb16bca014073852e3e2a038c3cf2a6900ae8f08745249500a6272845c803b0dcc00e802901d20eac49c802b126219344879623115e1ff445588750bd61b944cb820d07fa0cac359868f2d1a186430d85c10c250076015801d005203a41d5890f00ee01c45b0837327de12bc2558431132e08340bf80732d1a170403a864b01421c0451440a199e6262447d89ed0bd6051418f4075914622bc87787fd07fa0cacc01407381d6039c49985db2781019e1ea82f68057007403b80710cc212ba00ec0a1122e25a412f802901d225a41d595f30142245c1b787a9131e274c67988a510ca1f641b3835506ae028448b865312d2235403b807500e601c4033801d005609ac681903b1cba40247c48045082a184c39787752621263e03b80752e8a17c4af786591c32583a3d4c02901d225a41d595f30142245c03b80750c96199c37d8e192c1e276434f898e81d31ea40508969122e097c05087a9132603a44ed899b00ea01c448b950104da0cac4b49661121d266e4b480a1003a00ac4e3826b0142245c03b807500e6197c4e9825f04ee400c4cd8f7c937317ac18f47a9805201dc0389061075d03a65ee802986e601c4039818d044a00a482f80e88c27185c3098e2081d3243c03a807301d20e6c3d483d7138228541b9820d26e604ec4b483fb0fee1f644dc836c942b27040398029044a51aa4e0c07300e20632074c07300e206340508993041a01cc038818b027603a4af986e9121e01d4038896906a6559ca5394832d9926e612f96cc925b16a47d740e980ea01cc07487a9125a5a024b1cbd3204903a648780e901ce1c3cb4283f312c6197c1ed80a100ea274c50a8916931f17c43244963ad0a56da487d5f1131e26e4330950112c601d40388e8f121d263e4b1807700ea263ca8089c1204a40045e9c617205d2706856890e931f2704039896300ea3b5c1eb839b131e1a3c372860d17a6243c13b8cf30bd65aca76bc68f1dae43d44e04ed78c1a2f4eaf589c1abe22f4c4e04ed5aa3a1b549f34e6b854239aa4b1c963075e57c45e9c0710cca2f4a4b1ced5114a21944b195f100ee01c45e984ab0cc210c44878d0313713b56af880711416270491a864b17a5089e113955a9da70b241e34ed18a4643a2644ced10ca2196c6444ed19616193c5974ecf8c9647d2766d13106d21b0c8ba4ecb8d1e45fa24fc5eb0cb6127a764c65121b53b1e08889570ab13b16a5c8ec3a8160b7a760c05301153afea6784d89cbf52f4c104e359c6a397a752caa71d37170c54f4e998cda41e2737c0992b7138d671a81b703623b9a6a9cd5317c1394e38a85de81f703ec78c81091e2503ee07d80fd20f5390e38b84109c2b1c7c85c44bb883e128c25d4db59b6a142a705d0e318a215cc6244013a0fe004c9644de783ca07c47f84dd9811e02547784dcf879a0f026dbc4e30a0e36d692380a49b5716d42ac4557a1ca155a6d4c6db1b4b14ac294803a91d707c44754d738bce07f42ef4c278a9a448a40ccc270bcd127e434881910ea181c24f82970c390c2e07084fb279d0ad602d826a847f08fc18582b49a4b25bcba48d249adf17e416086809ad30f3416182fa827306ac295813882cb07c41ba91d302c9359604d95709abf024494c4d5d8ac21ef2098c4e3020e04c48cd4d5b8902536269dc29f093234ea6aacc071852115c60d4d038bd6097c6814d538b862f626a3c6df260d35161e583c09a87350c523864d1485350e328865915650306060808a9a7b01c402995e49a6b1404359485f887e217a694d13b0f79349602080ff00f9347e2db8d178d6e344e26d810f1a19343e346833104ba0e42686c4db1e9a135a682c7192545340e32886068cf319e41fd4cfb9c3a0aba67bca8f0b4e31e2679c6e50ca61c02678d02920fa0a5482b4bed8e32177c2f385c117d93346779957c97e312141554bed841a288a5f4c09705f12ee601b802502ad))) (q (ReplayFast.packedGroup 6 0x16a455641f5831e049c0c6416782ce44d4325875c834b0c1471d4167834a059c06d80df0761059e0b380ef034a192c8fa81f508ca278cb7686af09f6190a0fac1f502cd1c0e0d487030b3a1b64b9c47038352167a2d0c16121f10a1e50a82e30ef5059e325926b21fa0694013864b02ce28541434167a35606943718e6d0e06228c877868f02ce1c8ca8f85c307ae1704b1e8185035258742d049c59df23ba44e28fb0877f0efc65c51498c9a196457d413986c604e20d2c1a527de1c9c0d250ada15a304a89dc68d0d122d4289bc05f00753c763448f1ca0770f2c81d41a5834a196489a864b21fa1d74872d0e51621069689b868d0cb2069289bd13722761ba489a864b277e43f43ae8e6ca277021c32c8ab8a26f44d4325949121fa1d7489b86592bc62b6289bd137229244ea3aec445116e4fac3ae5149810e1964b758acca277021cb785137810e19645765135a1fa195c32c8b04a2671b7c2da93d8a2331f5c3f19156a1cb16a452050cd8b465302856c5a914ed3e4e5bb85a5171138f605884da9b8f08840ef4d3ba19a2f3a49ccda50b311d768a684a88d5316d428085de8c874d548904633989615d46214631ac2e2a5a2f9c0df01de08d22b7c6af0ade347a2e6c6af2822347a2b7c68f299114b649990ad134112b6346889a88cb009c32586af0d6e0cf40b09730810f43f40434449a8ae513417b4087810e5bb21f6c6571271021e043864b08ca0fb422444658df6021c1d3864b23ea0bbc1e595ba88934934013864b13b21ada143d74d01e506963448ac882d7036cb5b415d87a21732043c15d004e05ac0438209034a590a043c15d010e590c34f8185116d05ae0ae8087004e192c8d5846502d61124b0d84a92eca11041438633051111960ae808723561a9435380270c9603cc04484450961112623283a32fda1b642248eaa88cf111425443b1804e192c50a86b686bf446401d42898dbe271c77341a58d4a119a043c087051206941af80270412192c1d880df13a50d7e0438289034a1bec01391ab0d4a1a7c7c983b0810f06940ae80270c96190c043820906be119e35383b086bf069404382090c96057432180270d6a0c6c1d840878c96057432181a50b82009c357868f0d4e0ec410381fd2fda0d7c50384651d56021c2338e6d1cf9119e9f784b11ac2061a1d8c5d90bb603cc11790ba834b15bc29681a483eb1a948d541a583ea0a1c144815d004e0d6c0d283b1030a119c89943b18c960bba1ccc5990e2a1b6a0d2c35b03ea0a1c144815d0c9618c40d282ef8d3e1aba0d2c6e30ade0bbc38180270c9606141d885f308ce12b421f8447007606941cc86a8895b13649d783c129ae1ada1ccc8a321de009c32580f321d202241cc84311c7a4f8c872439989ae12b438a83988d532a7c646959917b1119e35284670a0518c617786fb004e192c2d1922f2e1617cc354869f149203cc40d88d08be70614a4b872685df192c177456f8c9639b4177d24d05dd14b61eb864b27c643ca136d2b9073907d60ae864b0c860bbc0fa83d70d5e1a3c73690f283eb192c37d9287030a0d6c0ae864305de39b4371860d004e557c1d2817b02f205d40b4816b0e0612bc25891ab114a228c23284310d1e1a9c418883b01e603d40fa86310a5a15bca8185f321e616c422384db1b8e043c133969104da28c4586875d15a907d66f08e0d1b4237fc6748e0503ea0c4469d4e6d9cda59f2872d6792a3d39b62ba816685df009c32582ef0d5e39b4872513187de0fc407943a1873a0e841f7936a8be7196457a415d86b60572215c41f2c9d05768d586a502ba1bec215815d004e192c2f99745050e44a62dd91290aa615442218a68a25316ec2929129138d17ce01385bb0be510ae36f842aa25329a422585588be717d42f94be38bb2080c2cf45f38daa17cc534855282bb0d6c8d5868f225239f40ae91310d3e43cc1eb85c10d4e1a940138be3050e44ce0c283b10352407c07951318cae3f1a80fc5b11d4e16640558da497c705748d591290d1e43cc1eb8e7d0b821a7c35286fb0c960e741d2817b030a170437d8be32e8a223c36a901f1f8d2f8eb27842b083e1c5426b415da3561a3c8948e7d0b821b8c5f1864b0d6e0574baa42b585ee0ad417d44cf89ae133c26d51298cae1964580857515fd449e0b091d8a2471a240915119af9e154a87ec0270c9643deb4690f18e5a265a872c6a701e5190e35284670c8543362d48a64a1970d6c1f295af2341101e20383fa802b08bc00a428387ca0a0a85dc5ad0bcd42b62208a68915b16a4456456f8df6144436a86d92e8a0e9422781590add42261f680f2a10f0f34bb0507fabce597c9e65079aa1a525ca008063269941865de85a51781417e0dd82e0a0770f9c76e50318d1e5cca80bca4d0b4e2da24cdc99b18d1403e2da85e09fe33fc4801c20d132d3fc65118fd58b825a327e6c68924653f1e63c85c318e13ede10697549f670f540edc0b90b7e076a7d7d79b2785319e11281d8854b0a9454485a90b4e319a354c6a929ce13dc9cb49c193824e5a7d2c2fb225e0ad27c9c35b040e080c1d883a49f1f09749144f8b86a6152a7c4c3d11a8d264e4c990f89efb530c2c5487d90c621f43384f75938e154a79cc0dd22313cae7958ad09e3358fca42825502763c62796c4312bba4f7a795c26115793c669e896212a19) (q (ReplayFast.packedGroup 6 0x470c907823ea3e3060c2f34e7992fa53ac3414e659d46399414a8e78a3d7583c66351e9898603ca8f2c2db2df65aa243ec87d1cfd476e3bd81aca3a7198435a48d78de609dc32888d72a9547461a186b2a39b0974b064b0fab62327251fca3f0b4e16a458751cbadce2caa8dcd3cb0ad908160218204a31b5c4405d515f867a1a028adc09d01ae3432895d12b1ce9453e01d84cb0b2945062f5861a949f293c2d485a716e944ae36a974e8a3b147426b4a4f949e1694528495392a6470287fc4452f113b562e0868f1da9438e1e083f305270f0410083c681e303c414950d7a8661aba863c57315394316b4f941ca13b068c2d985290996167a803c0f12c013aee2f5861912aa18123b0c6ef0e461d844644e739ce632642d38a9c9d6b131c3424ea189f21a0a74fd69b0b3519b633694a8938b3e64848837520a9126e18c8820892b271470b448b9d3e122c24d848f092a3a7274fc48b1d3e12442448eb49d3f3a8424b90c4892700dc226448b9d3e124c245848d1d75124e758849321ad3ebe34f97d31f5e3ed24e2ce35052e2712773cee7200d270634f89c089bb16ec26e50818b6a450283fc02508dd401e85195611d153e6e3408683013a184a74fd0c72182126474f4e6ba47a50842074e5b9cd63e6c72d829b203939ae8248e6b200d41d672d903d090240da796c06108993a661828f2c8cdb3a6414d866c9d3341d474c9080a0bf124424290969e5b040414d8ef9867e49dc03e4eeda2be32dc652857319151196232840c9d873b0c73f421781fe085a773cee71d1211f47424ee7890a5572739c5a90b4a2aaa62ec7ad055d3106b398700979b5a344cb86610e5917be2f78691110a157c30c48198b6a15649e088191ae646b2531cbcd14c6169452f4bcd8b52169c5e64a3f947e169451d46b98d72310216fc86510fe52e4b5f82de97ff1c448c0833104b6417a52acaad0b4e32e2472ca410b4e2c82321d4151dda3b9a016c02d0c8623945ff8167246a22bc3fe89972d1a08342e083fd2cbe3882472c02d1856190e016816711ca48d445288650c8639fa472c6e314aa2e34016816718ba0b342f685a30e221c04a1890ff114a228c218804f10fe47442d484351df229644728357229e39ca62ec6e323992956371816714aa50c4218884d13421494b46912b27012e360b38b7b8d12566a557ca770b4e308a52aca550e2200b45d28de915d129560b386892d1648ea321d7bf237117ee64e85a9155d00b60b38c5d005a048c0a18f2d28ee0d4c0b386e92ace04ec38088a50fb23d8c52a89b516f616d449993730ab22e3428884310b4e225c2fd86429e5b00b462e812302ce3d8c5c94c5d805a048c1a98c5d0dd2059c3809567114a1f64afa8f2d028a472a796c6e902ce1c0445287d902463c668df8a448d7f533c17f45478d7e151a62ec02d0dd2059c62e8701114a22bc3ec87fd1e32048a62ed3ef005a3172748d4cf1cc532262f69431191239fa743c5ef0d225b1a739cd2b05be4ee418796ae979739cc2bc8577179539ce5df8575177919b67438e910cda39ca61cc10300fd2a3628d888693c758cc5e7402d8dd200b40b38701115e1ff445190ef20fd0f660a983cd213a476c534415b87b2056c1bd492d8b6e265c26b968d09f24b4a28ed799095500b60168a8d02ce1ba438088a510ca147449691d3175d24b6871918c8a3b11d43748701114a1a24a18892d0a3a2ec45d785750a7e4efa28ec6e928621c0445288651cfe013c43f8d2b0bda1a2445187e306a609643209791112e278c77c811f0a3a456a496c8312a6e296c5d8892d175d18ce1e691da805b00b454686328c0717b430196a70e6918ce0b386e90b6a18cc09d8c970ab118ce3748701114a1f64a4286892862296c44484311342169c5d9402d805a2a340b386e918721bfc45291e5176a059c61c85bb1e5900b654686e902ce00b431986ff114a47965a09618805b4fac3f588b70a4a44ac01651db86c20afc1e3877b0849474ea5d8bac951b4fbc5465187804205ba546d18702ce1ba431986ff114a21fc4328a8d0bda52e473f843104aa19d41155187a30e5b1461c518782ce1ba437f88a510fe1f644328a8d0bda52e473f843104aa19d48c351d1973e386457151cf953e169c65351cd8e02229443f86890bda50c464490fea3972c548dfc25f2c7d46e655c8f63159946de5718f3d146946d68958184a35309dc5db41a5853606928c9c1610e35463637486ff114a219473f868911460d4c12f96271df22bca79bd2cb1e6e097459a5187976a59045ae4c8984aa10c433a442988de10a42a8422787a2089a1f6c3ed191145d608492448ad71bb42b5452da8e614b2487c3cd121d309e2118c269dbf037c76f4dd9812237624d1c5251345078637681e0920716a4481516d824a5e3a399c3050e65458e03491e8a2bb138c97648798d1221e21c8c68d072144d603594609c6f025c71b48dd80622372797c105271d003e0f4800e9b773cbc6dd50f78d1a5b6a76fc0e51dbd3b76b4b8edc8ceb3bcc33a962c9e5b1c1445287d910ca17b479694b8929f253c35d94989f63526c87b47b9811e1ee277cc5ed286214cc39a4ee99dd216a42d28a749dd330442d38a709cdb5bdc60949e398823cf454046b98b522a02321c89b2476219c35c860289f70ac4a7d4465831a07d4b9443b19936) (ReplayFast.packedGroup 6 0x49a20a5c161221d02be05790fd015e0044016864b05de5bb2057c13d27de04f4008802d134a02bc2f88fb50d3e5f4c0a5977d09860882057c13d002200b405786fd075e48d445185d114263754883414b879e16fc0a54a139aa63d8c54648d580ae11323a4c44d1e5a5b8205ac5bf016a57221f4c0f9267907662648748815f0f3c1f486d5015d05462df83cf23760fa20a5c151029617120dfd4cd179d068644d81bf2c19052e0d0814b03b11de64e386528baf5b9c6f489e2802304f4111813d002202e42df97b5069249e41de94b0850b097c0914011850a0044393813c8b8b292434082c9007505460a896e087d3132462b419d8bae48943bc40af8b7e1324a8e95770e062352008c13d0446442473a83d300220fa40ce80df015e0d3408b8e7b03023af20cec3e91cea0f9c19e8778802316fc1e9871b0d9a0044509834d033a442473a833d0ef21712142c2850279284601c95d891a348b446849e58d1a47324a9c3d11c791ad621886068c83098493a413d9e3200b4320869f235604f2320c13d0cb21934013864b1e3200b4334914912a62bac4f290fd155a19342a2864b14aa28443208f29065617f476586b493cb43f45f349538b6213240708d168c830f6cb3085fd222518d6261868287170f341618fbf07163ad404b80b71cd23b748038e36827b1904afa8ed51e32254c320802d06fe1b8c38088a3115e43bc09e915882870e2c8cf80b71cd104f678c86e30e0222943ec8a83245e566c38088af0ffa228c3f190ef114a20c43ec8143027a18d48b68c1313ca326caf393f12afa4f34a56869b0d32170c4824635984626d464a41438e0222949178a77154e2ab454b81430bd614543008634a2b33c643fe802d05860f345da8ba52bce4f34347832b24d93bbe0a28ea49507310c5fd89b515053b5678c89530c8249440164b5dabce3b54abe49539e3200b432085b712a52d1634f8fb50d66058417290f892a70f3416193d92e7a1b3487148878bd6221a176c2c321c5069ea4d85b7099238f48ac84db00ba02c417982ed0d66183c2ca81a7067919063208f190dc62d1438088a5005a3bbc78c8701115e1ff459e88a30fc643bc45287d9169a0d4c8df979116ba4fc4abe93cd295a579c0f984f5061204144a94eef8b763d8caa2962b1dde148c8ac978d24b6112c0d586128c831b8c5a28701114a1f643208b4d14a62cf44da8b76a45b0b2476e46418d1a3d8c3204b45968a206491649318a4624c48ac4b45a46a22bc3fe88a50fb23c640169265149e55144cb968d041a1704710868f0d660cac1fe8abb168a46fc59a522d8b6e3c64016922d24671a7c2f897d30d665cfca8e84c323b245c4b9d522da45a1abc3478fd51c4148b637e86669e333c6432591f52bfa3c649168f1902ce192c26485b10d6e0d34686522d82ce196432582ef245a28fc91951ef8b6e11149e0884d1b56179c6d991ef09b10b7e34782de8c8334ec3208ba4a4ff386451f52518b623bbc0704e3d8b6213248bd86cb0d9216649d6951d040638f419e4fcdac562222546cb91169a2e045468b889e3348d478c925107a23f34455527b87a23f361a48fcca49f0af40794f19a4f6493c0918f19246a22943ec8c2b136a46fcafe8b14a4f749449e3868f21ea0f5c11892789e33493c53d8123246a22943ec8f18922f1ffc8cd4819888a2062070c4c901c2243c36a8916a4ef0b0cbb1830b28260f9a93acb890b4e294a927d24f0d3e4f1c928524fa4a20f446a3834900ee493c93a814304aa3efa93acc1315d229dc0a290e6a49f48d44558875174a2b649278be6a4db35bc15a525180ee48d44529251111249b4a5e94b2a4db57f469d5251a46a22943ec868d24da49440a191bf290a28c40a295fd157d49469288a4aa4db1a3403b8b3ca41f526c2db8349241d49962db84c91d4e343408685e6a4b754749f392558d1e59fa527ca4f14c5494655c8b3321ce0514afe8b4882db1a7c0b64eaf886e3aba927d3c70d1e08f2926c5c3246206c4511469586c21a52925d0ef0fc60782923c35b233d14b636f8523103e14b28cfd763233e3efa8b6c14506da1804ac8473d86561cf2794d63b07b6444c10782111e52485418484f528fd2a362f58a8c9ab705149fe4a4f9ec6293a46bc5eb11ad08f6328823c8d2b17e434a4bcda9362f322fac29b1ab511662fa84589d6b17dc75a43558a4a0d526e3c06b22d907760ee8dc6a03f035c80f4f7d8b4e3df21b9c05906e54916083952ea2bb105c8ae4e0b88ea382a6adc4e51ab53b1e0be8ec69c6f043c71b524399d2370c1508d8ca47b0e9c1f2826e9f9b4f1c3478fcc85070e9c14150818dbe420291dd7390bb148dea439516a467193456d95e315d548b63268ac6a44706042ac481993422062008c22300214886b2b914a9f1709343404ed784be3e2a2cec099013a1672716d2c11c5924e676b89389b6f03f46db521dabee320a90ccea31cca395a1cdd3ed2342515cad6839a88b30d7422c4d359a6a176290bc14528ea564c37f41f5894e063c0fa8d609073051441c89b4a41f1acc2f38d7304660cf26dac0fd1b69481e38c82fea40b2f642bb8bc2843f087c117833ca407063c0c581f902dd48061459120a0770b1481d51ffa2e25b3a757c5791d5d204e0f98812a3ef5e14079439785820e5a5c9c6891725470e3478380847f)))) (q (q (ReplayFast.packedGroup 6 0xf543888ef3078e09540d194b3037d23ee9558c5f11f601c65f580cd019e0f540d193fb00e2076c09d83d7041a0fec3fb87d91c020db247dd2ab019a317c01380cf07aa30b40d193fb03b604ec1068beb290a1f643fb83fb07fa0f5c1958a1911f6543436c86cd0da60d8c26287d49337033c2fd8f928e47021caa745fb82a21c9a1d8c6f92c290e4636e80cf0b460e449de80cf23063e4a1c8c3cf019f168c1c8813d019e1b741d893d923d10ec61c8813d019e48bc516868f215a1c8c5a083db15662d742fd86910762197c358832b07f21fdc3ec96411a751c8e1c8813d019e168c98b872321ca0e4409e80cf145a1a3c8c2899b215a46fc32d87dd255221a42fd954b1f5e0ec2516c391027a033c2d18a2d2c262d02516c391215a579c55991e9079a0e4409e8a2d019d2ace46787fd072242b409990e4945b168c98b43918b460e4498b80cf1a76386487243919a762acc5978a2d07624394198825b0bd61944aa5839110da1f845cbc36d0ffa5aa48c08b6183ce2472516ca2d165f0f2c5a04a2d945a2ace1e691e8945b439437d8d3b0e2237a4067870d066218ac3d687f72e020fe413883d72c911c8e1e98d3a8cdf15cc99245cda75a53ec6d245a1998a16843918b2f156633145f785a919462d842d38cbf0e2228b4498866f19921734b64836c96c31c8c5598b2f0b52328c2d38cbf027624ca597c72315662e5c5978ca32ce22fba597cb2f18ee318c5cb8b6123025e9c6624b61972e55143fb4723a7de33122d0cc7718c61c8c1eb85a1079a0f6c618910906b6539454683c11aca5a32391d13319462cbc9f78ab30b421a3c5f7825f028a191c4638b610e4541e60b090788b430f342d086b29e8f0af417d4ebb8356453a63bc0771989151e41b854698eb0c0c9224c7381fe475a638d1cd29763caa61ac3db15c13066836908b05363ac2193c629064e5132602ca7d028a3062039c0731cb515f62af857c977f01044b6457d88f2260440888450af92d9e3cc8781024206541f2c5810ba10d369328b42818746849f682c7018619ec1f286b3069a39bc14143e58986030e1f2848707964fb4164835b2fa64a2c1f28b67074e030a5b3c3cb27da0d6c1638e6723420f9433f86a1073606a44ec840f13da3a9a1cdc3e5074e0e6a580c06309b12a2e1338d9115075f0412e95ff16852726753912122890cd627a830903d20cd48eb49a78b8609d239ec6ef06f259b48c7467190621f6479e82b38b5245b213acbbf0ce2269c63985eb0e7a31d434886891602097c328860510fa3b0c75d886310da0ac4bb5886f0f66203440a8e870c3648343a78c0504ea09cc9f682b3186a0cc46878987055d1cf63388c73151631dc3268f6316ce0b0c1e689a70e7a30d438088af0ffa22943ec886513922c0412f8d03237e486c2188c0506a23894b01919f280254c45414a8b96021b7439e8c3515162d9c1e690f918e12a2e3388c730ca217ac34684f31a1e18f40dd85a313762a2a39ecb010ce231cc328873d18ee00447b1980516cd1cf61e5867118e6272498b85a3048e18545b3424787960b0c1a48985056a091c1b092768ce33d1c39e868f0d3e31d48b98c770dc6059c92d90f50e020f5c452887f0ce20ac495bc35b1b9d3d1e39e868f16ce2efc1308f47180a45fc61a801104ae31da7a3cf4716013e5e0438f629e8f2d9c5df868d1bd2593463b473d9e8e1cf47cb4f479f2e17c4be9912d1e8d3e5e5808bbf18ea17b4344825f256a3e5c63b52b582ce56d27cbd64d24b645cc63b4d6f8b624c5a39ecb0118ee196495a8b670dc635bc95b86671f2e30d484382c3079a0f5c39e82b4a56f4ad41bf8b66a56b19647b18bbea0eb41d4bf0849708fa395a959c111222918c63188ab0a56339a41e452afaa9218b424d4eb9860a0a5475c473384721ccc14a97fa9f5f197c7d74c978dc6325a789d4b31e25496e008802c9e57496c79552ab810e16fa953c9db0d65489e325922685bf16dc35b86b30c960b7a951c26126b140b6719970721f53dfe17182669ccb189ca194e3389c64672718d1ed101615a4278902d1ce138be022807f2ea203fc7f1407380e638cc71782951cca158c7184e2f9cae158c7174e339d460a8414d939480e74a8c2b18f7f00e638ca842c497090a0a6c84251e586624792952c54f0d65124e0108492a547399480c529d8df21c2a937c0f724dd4a6623790a2984f309c2555297810e43d2948c67b0d554a3e3308644a51b27b417f528ba8ae5c6c1e051ef8b6257e22edc5b7278247bc6b991ab0bb538f69608e3c8fdf13dc3f7528788624bba942c33d0d5d432e39d851c87370e6c37d90caa4db051458b526596fa051452b41a18d1a068292dc25f04ba2cda916cb110b4a2c82912c25f2c1d47a65bb85a914a5477e22b95cd093e20d28e6c12304be048c1308ac8a357037c2618d0ca2b31bc432794bb12aa596284ec68d213945262898573293144261ad9762a13b0984b064f298a261bc444a46a98d521aca78cd4fb0aa13b562dd84d69d9702ac26f4ebda2be0cf416391e90cfd068613081a09d53130c8984e7bad4a310a71ed1df1a1938de2db851c83b342740ec4777a99e1ddc0454d17857e5f6a5f4c6cd1d512a3607680ef0d552a0e1e682c301c24d3a509d60f0245269604d8be88b7f02bc09e80b5829602e41ea950d016a) (q (ReplayFast.packedGroup 6 0x3a43a3420582fa3f7a032c4e501fa01920e4c4e909ce417476c905881d3200c0744065adea028a031c85b10561432024d6f52b05000e14c905080034154024905109ca018c786905700ca398c0868fdf021e411400088fb01be07249448003019e413496090bb01c5033e0348f2f019d072682a804920a2139482b80651cc61d3c41793508093012482780651cc6018c786810d1fbe043c822800111f6037c20f933508d61834250905b1cc227e43a687d310f644fc32e904d010e00443e2404980ca398c0318f0d021a41540879045000223ec21880491c5e1d3c41791751c6641748298427225a4cd431384b080c7018c82780d701be000406e81c91fbe2f7482280651cc6415c47d9055130e38743a2874f059a0b5416887ff105e40048219301278a4174334867b2da2414a031c0d701be000406e81c91fbe2f7482280651cc623ec70e82cd05aa0b44800904300c6497a0e4c0651cc600fc00088fb25121d1c3a78753105e23ec82a80f501b6391405185071ea2138c35e4065800223ec82a80f501b6042c0888f0d1fbe019482781c9035e06dc0d98f511f92166c21281dba0a61604271891721f507260858f0d20aa019482788fb01ea560c995875a80cb019425d905080cb415427281111fbe042c7869057000223ec14c8829104e482440e87531c8a3d44032800908ba04c62b180a582e63e32032c10b1e1a04447ef83bb01ea036c72280a313ba227a024c10b1cc6414447d80f5008a01fc3a7882f20aa139447d80a4801b4b348294001a0aa416427388fb000241440328f0d00923f7c08881151cc6411401f813120a600346db832d2b1104c60888e63007e0454822813120aa139c47d80f50a0e56244138e770ea6226416682d1044d029e0b88f8c8093023c037905511f64914098905509ce26bc7318113208a0c1c181904d2086266c413881d0ea60124829841b085a27ca024c0f501ba19ec0249001278a0b341de8a19014d04c682e8131208a044c73181151fbe23ec82a914b1052487c4c34131811e01bc82a88fb061245d492288291fbe487c08881da80cb0004828806f20b223ec82a810f021a41147ef806520a60254098905d06124912098d053021a3f7c08790450216398c037905520b223ec34781310392413a098c4e7008a38ccac488270262520c150881d060621f4b6841c9a0a602540868fdf021e4114037905511f6072463a904283930174087810b20aa07249308e631cee0814800406580ca07263a7882f0391019682a84e711f603d4032850c839323ec82a84e7014901960868fdf0216398c82a88fb01ea003c08790450606410c184905d0216398c0e490548003415482c84e70002260c8298a2d1e1a042c0878e63208a0c24181806520ba410c414921f039302c426887ab209e39dc0e44a2da0b2415427388fb145a1d543ad921f105e0194822811303b528b682c80011306414c21380d7135e398c0898111208a3f7c184830320ba410c33d914d009239142d890011ea25f541219136935f415427388fb01ea4d8c4d74a1983663f224d7c8fb130d260e82a84e711f6266c4148827243e20744c19045021e044c0ed8f0c930723ec82a830706120c0c826905d208626bc7868a19209e04dc4c184bb1cc5286687d858513e70ef47e4498393e6260a4d7c8fb0216398c4d789f920b526be82e90550c9604dc82781c92da20a8443e499b91f64154052c0f50a0d000682a905909ce0004786810b021e043482280651cc63f7c82a88fb01ea003e0348829104a487c007800300fd019647d96f320a9000682a905909ce23ec07a808f00023e3403581f323b90006047905520b2139c07a80df01ba035c0008fdf02224b1c73180691336357c0328fc9209a398c01f904511f603d44c387470ea60292006ce63007e01a4822808f20aa139c47d80f51b6e141c16888252086357c0328fc9077a4132000c08f20aa416427388fb01ba266c3ff800f00d200040068e63022641144d790531b6e12e416682d505a219a480093c5208526be0348e63011244b24cdc8fb20aa03d48cd48fba0aa037c23a9057091211f4827931f20a1227e7a886bd8b36414a2fdc1b723aa5d6a2cdc1af03663f2409489ae8a7355fc7e443419c3a012416682d12002089e3d5904283b7261c73140a5814a0b441de9042819f20949a840cd9a661c6a038c0cd06de01c416680cf0b460f3c2fd85bf03b5033606680cf00e20b342fd8e6c819b03341a080ce819b1af406641bf9c46552a066d22d0b3603341138e7b00e2033c0d78539037d1af68c480ce8b37033c0439189019914e612d8711066214e43808cf30d7a59d43ee87b10f8e5c0415782db05c23ee401f926e8a730cc412d8711114a22bc3e187d9172e0b821c8d4ab2a95089e0678227068301c416685fa844f033c1e985a30a72076e98b80cc80e30e440388539019901c606781a30b46033c4cd807107a6076c113859b113e0d0415e94b0913f0a2ca4b459b80e2033c2d1910b0b3514e63888a1880e30e444cd80710b7e30b462f80cd11f6033c1ea815103464fec5f58cc703b604ec44f820d290a09543ec950d0fee52d2038c391133614e40388c5e8a730e444cd88fb0a7128660df8de9245914e61ad8a190586033c1ea85a30a7209548c9950c8a731c44a598f13179e14e40914a19819e) (ReplayFast.packedGroup 6 0x20a490f80850d7a58d2052c1271f1a04a47e481eb012201ac017841f20ae00046cc81c508ea128c2508e6320b6415407b8987014a1d140d991ed1fbe357482c81fd09fa18dc079905d06024d4a0e2c1271f1a04a47e481eb0232415c3a6815f23f644e43cd874b0f9e3f7c0be8e63130e125c82a404b80963c3400181d71b3243e20cacd711cc5029e268800c8097000c343804b035e07147e480a7032a398c07b9356832b1dfca1540a5807e1264024404b840a4154001804b209e065482b81af041a17940ed905108fa139405281e50b1e158c002879683b7128c997419581f208947ef404b809603dc07c82051cc5012e82b81951f1a012c25d8fc90922261c3a5879d0f9e05c47ef404b832a3e340d781db20a211e402580490975076e0e28fdf013206547c6804b035e000405187570f3a08540f481e720b2413427e9131280d065602581af03c6158c2b0905120b206540e281da832b13f402581af1f9207ac09080a30ea21d5c3bf879d032a163c2c092d31fbd078e02581af26ee06bc89c879d0f7a163c7e481c51fbd076e7ef933b0b1d072e4f18bea82c719446264049930e03dc939400f824e592a001c00f20b201248279055044e000400181711f1a058c27484e509c6417482890530942128c04e828b20b60724730870f0d46059c5954163801e4164001905702c6158c82884fd25a1058e0018049209e01841c681cb20a2058c0f58fc9038a56a20e5c00f20b207f4024904f00c241541138001083e128425184fd20b6398c013810301e60c0471f8fc902520714ad2903b0075058e82b9055044e11d489e80050e8a058c61c8e6282c705f4001c049209e415c82a822708ea3f7c00184a302e641447c6856309ca079400288250531001640591ed08ba005c0af4003a0aa3f7c083800f20b201248279057044e11d47318003019e3c344c38005031a1d3c103882f0b360032067c1070002025c9eb84d120a6025427185071052209c90f881d25125eec00490010972484417594a9208a276c067904c8007398c82a8fdf044e11d40d780051e1a000c0c64005820e1972001c1af1cc6003c82c905720aa089c23a81cb1f92078cbd0879b0f321e7c90f8781105e4a2400281950b02450c001400fa0aa089c00781af02c63e340b98e630402076c7ef420182c6029a0edc47524425b7a0b1c00f035e41542739057044e11d40f985610402398c0b191ed03b6057c7ef800508fd080600781af20aa0124827822708ea128c828875b0409003e82a84e720ae089c0078fdf02e23e340ed850f02c711d40b141db8ac207cc8f688571aba172c7e485810809058e08184e72335003e82a8049209e089c0078f8d041a11d40c684a320a238c4938400fa0aa089c23a81731cc6452c0f48107105220ac007921f0f3a261c04297bb042e3c34197900124224112024d05720aa089c23a81db20b2139c2be8fdf00923e340b98e6300c75d443a7882f233901260f4810709ce158403185cb0b0201247e487731ab901260948049035a141c1008829226a41348fd83df02c501260d781cb00923c32031c10700c515f682a81db20b2139c82b81711f1a15842be81f31f9210142c085cb02fa2164731921f2ea115f60ed905920ae41540b88f8d1aba44e43a597510a1f05f473141db83b63f7c0be857d20a9076e218822703b63e341038173095613f42ec41dba0aa041c113847510f6143c7e48129040655fc0ed81ac8a1f4154083822708ea216c414850e90b721ec44c905520ae1f3c7868191020e550c42d8e6324125dbc82884fd01c641341fb904513fa4df41e24899a0aa089c0838475116521ee0f29055035e5e843cc87532b063c340e58b671f91216e82a8107044e11d498e975090075d443a7882f09ce46723d5cd2913991d6e0838e310f2e163a35ed81d1d1d197601f935a885b0d4c88c9484844f415c1c69575044e413c000842d20aa3b042bec5d10b02398cba887450ffe43ec82984f925a25a7c2ec442d885a4162233cec11cc510b637e9057044e413c000842d0afa45cc828846f08e21c2c01280ef0df2022ca0e442d82fa05c47318f8d0922158413a422780020184216905120ae119c82c855f044d119e1c690572aea10b4828905508fa09d409885631f1a05c494e90c4844f09d42428226885b0184975838d827614bc82a9057071a10b482884671f1a190c32e8e6302061af420f8153031a2f0c547820d0e9a15ec41f884523da1d2c3de89872f76459c0de474d8ac24cb482c46bd8cba398c82a838d085a4144827832daea21d3c4178e33065919761c680011d81190e0008489092e413c73180610115119e82b905508ce125c25dc1731cc5119e1c6842d20a212ec0a9912d08cd12ee99789a12285119e829905912a231e4ad6977e885b415c82a847d071a00046cc82750abe158c82c8f8d02aa05340a982072686273c2e885af0a460d6c3218c810bb213e4280905d0d22320c0708d0c871b415c82a838d088a413c2339051095604c42164467894a398cba8874f105e38cc82997990c4e4174274919c885b1114827838d08ea415c82a852f08ce41442528e632ea210b43a54467888a413c23a905720aa14bcc07442d908a15ea1c6c467088a268421685bb0fd61b441c684d6885b5e6445b43bb89ce25b2196d12d20a5089e0458e6281d3))) (q (ReplayFast.packedGroup 6 0x410c82b84d1209e14f404e84d32f8a131c02486d71cd25cd402880b700b641148008e77059e2afa024c0ed27ee38f200cc0171e1a0274000804920b213e410180f3003206bcabf8035004200dc09a80bb0f6e5d8c15e83cd06360ad200cd05520ae005c786804920b213e4268904f091200147a8853d009a080c000809d01e603a47c6811b261e1da43b887b510162024bb790511ab210f400c80eb8cd20c0416382b9208503a60249059002e3c34b049719002e3c3402490592c12071c7ef81cf025e13e4268904f0406000404e80f320aa415c02880e90f6e0b1c46889db1f3503a624480051ea214f40268413084e10f482880bf900a019641482988093415400b8f0d20ae012405f81c71fbe07a408382150f3e20bc032914a817f012400b8f0d20ae17040028f5109a2413cbe2853d2d1a2a5a024c0171e1a415408c805120ae139c04e80051ea200040d784d1209e013429e84890092141c4149209100a210c4c0843d0afe4144209813d09ee03ac75583a08093415482b80171e1a06bc259811909a2413c24480051ea2013439d84e7032202fc05e810702123f7c822817705ce48447c690432002158411d88130a423df200bc0051ea2005c0938fde802f00147a880491f9206d400b404981d2046482c85971cc6415c0249051090a13e407b9055002e06bcb04911f031e3e32024c0e902324164731800500923f2400b81af2c12062a024c0051ea206d4134804881d306340ca84f7013e415c0028f5120aa005c0da8fc902ee3e3407490590b2e446c88f40e981fa139c2b080e8832b00046b8418da0ae414482a847d20a2415c0028f5120aa005c07e81b51f9205dc7c6818f08c6063482c418f8ac613940008d99031a416414585dd0602004c0f8871b076641320c6c4e51c62466a098c0051ea2049e0db80168233415c0028f511cc601041dd905480cb11f41349050802f415407e80051ea2011c82b8065209e122429e95830c5e1d5400b824080cb415407e80051ea2011c08c806504d200040ca8049800a3d44023804880cb415c82a80051ea2011c828847d00c9046682984e31956028a074c08f000a3d44000811b03e647e4b9383010eea39bc3a98e451fbd033e082821280fb157c82b400f8002003c6b8800f083e41540028f511cc6010408180cf08d6138403e905b09324d9203ed055001e107c067912d20a611ac27e90592c9e41742708e63020600147a88041178e1c7c88e904d1052209c90f875300fa39dc0748f0d00ba1132074c0051ea236d472282cd26f63f7a067d0551cc6040c0028f510082000423a84a100fe416c3a2874b0e9e009c8f6879d105e033c28684e109d24c3407986a720b9033e82b80051ea2018c82c85e52ee607e47c64063800a3d4410381fd04063e347ef8fc90362163a025d751250638ca007c997209e41540258063001e3e34827905520ae12240028f510a7a44b4632856120b2177426b4063894a43f482d400f801e05dc82790550097398cba8832d0e9e12c44178e3320a61984bcc400f8d0e17947ef904f20aa415c24480051ea214f40c7800f1512129482d870f1476196454e400f800a3d440d88fc90b6e582426b40058006012c0028f8d024e415400781731cc60464074400f8b6a05c42f34005a0aa04c473180cf001e4144002904f1b32018c274863720b904c60678005006a003c828904f0262129482d91e30bfe4002098c00f20a2000c0be85e509fa4cfa067c005209e415c00080cf08ea124423340cf82b2012c00180cf0262398c0298a2b02ad04c603c818c819f0014827804b000600046cc80cf20b207f42ee905502fa398c08c80631e1a13a49eb905d05ea35940e88f1906e5033e0678fc920ae15846ae877d2272211c3a5857b0a5e143c025898701d3592c78640cf800a413c067905901d205f4731880320a903a606785e50005033e04c806b001e4144002904f0096000427e82032afe109407990530b020c0404a80cf1fbe079482a84e3020e5b52067c005209e05f482a902d1cc502960229288801f001482790570096000c23c800f0a5e16d42a8812d014a3e342b197ab107e202c8f68e312ed61ef482c853920a5029600780050a5e413c82b847902e23f7c0b98e63008a03fc074807e801f012c0528f0d019e003c7c640cf8096000c2db9057000a413c23c844f0ac609d482a84d709561eac7e4817d025255fc2f240a580060014219400997521f3a002d0550012414482b84e508fa033c4148825243e029482984d11e1a261c731817302fa3e347ef856303ca0012067c00920a2415c23e84e5019e5f2c73140cf8012414482b817d05323f7a052d05708fa012c904921f2ed6157c2b1813120b23e347318171130e3f7c0678f0c8013415c20f80091cc6128c0b98f8d0e9a41543218274801341540048f0d014a046682b8497130e1d3c417874b0f3a1d1c3a980f70096141c27384e909c6416482e90532afe02741a08fc9208a1f3c0e48fde8013415c025800127ae134482a905309c604647318103092e07144148827243e2074bdd807f010a4004004921105d612e473081370cd9046603080010946022a052c41f20ae000408c812702523e347e481eb014a3c3482a81b30e9a057c3be882f038a255c73141c5a0aa415c0818497014d06ce23a84a30942398c82d8103014e) (q (ReplayFast.packedGroup 6 0xf34b01404b81d6029c03f8c8d0dda19940328b7700960f5c35b918506561a3ca8840eb962231a432d806516ee097c03f80712c1e32741ad910924a24fdc1eb8c95032248c464640d1afd6402203fcc1301d65cac0328b7701a20f44053807f075a0004870954905ed03ae0328b77014e034432f91f481a3029c8b98c13162203443f287d9237e2f3a068cc4318262f3c5888c9b06a6578205fc0a707521be4a4e407f98265caca7e807f014f327c2df80a5814a327c043807115ba566a052cc9f014a310c0328b77010e279c161910907ae48d494b88af0d1e1ff434183f9065635a40588ea8814b019491e8b7680ff0eb400040658d1a01c43898b1104ba019460987e12c7e2f3a032c0650e1a2c445e7825b00e201f6346862080cb1a3464f808700e2566a028c1671de1013619883db2a21012e5e78b1100e218f48848adc805312848d9400f8372226a006c6211425002e27f84a8800b037418e94a28003002c731800108ea00147a8804120aa040c03f874f105e003c0064001a0aa003c8298001209e002c0258e62800300147a8800b1cc60104000841f08d64154270896d20ad002e000819520ae4154000800f20a600147a8904f009a105c244853d087a200440387ff108a5b44334800b094a416c0b3857e8017003c75f4001800a414482b80011cc612147a88041001e00a4829400180163f7c0bb90511f1a00042b1905680033e34007905320a20004028976a80c71404b8b405180a24152000c0051ea2046c0079053083613ac000880d1022207489c84b91ce21ef4bf990591f92413404c89db077a52a2014c4eb304a4152005c1311e1a018c00580691d21002e0059055020e003c82984ed03d2025496a81311e1a0194827806300164154083800f20a613b40f4807d005210ac82e8309061e41148218fa1035e387a014d05520a200a4028c47d20ad00a600790530836482482a8051005101f682a8107001e414c414911c80cb018c0988f0d20aa003c829804b1d21018e0059055020e003c82984ed000a3d4423a8063209e013420b8507105220149cf905680c7018c82881311e1a06cc82a406388ea003c829841b0016415408384ed0a0e20a402892090051014603e800b801e414c00584e320a9002e82c80bf014a4174032904d03ce41640079053012a00147a880010016398c02080ff2512029c3a5830d0f3a018c6b2400b814a4174032904d20b20834002800101a2002c028830d1aca081c0c4400ba0ae41640028f5100d6002c0378f8d20a2076c827853d01f9014682c80a520ba1404032904d03ce003c8298095000a3d4400087650fa604c4786809700a203ac0d781b101763f24166820301e60c7496c904481d7079c0079053012a21843cb97a120a9029605281311e19029e03480a6814b416405280bf81ee4152052c065209a0c540f3800f20a602540028f51014a398c034804101fe029e8f39288814b02948278065209a0c5482c81db20a201bc82a800f20a6025408397c7105e029a052c065209a0c540f39057001e414c04a80051ea214f40528e63017e01ac0058f8d1df63c3407580fd801e414c20b80051ea2013421e8801100e1ffc3b784b7029216040d781b12b5a3f2205fc00f20a6025482b8065209a079c18a80a51cc600147a880bf01d63c3407c97f90ebd03ae23a94ce817f415c032904d017e03460839054817f003c829809503ce0c5420b80051ea214f4026920b100a10f2052c069092203fc8f380a480cb415c0028f5120aa01945df8e6280cb04c4786905720aa041c82c80051ea203dc075905100ca413c05f8ddc80cb415c82a800120b204c4786809713b6417407b810701d6414400790530836019482d84a701a10196032940e81a304c40684065a4120192075c001012e276c82e8209001e414c27e80eb01e62f4c180831b208641148ba882d22ba2174827869d083e128c9a040f7a0ae11d4244847d209e4cbc82840eb801e0004892820917a652a2074d13f1e5e1f32068d4cf1e1901265f185d080331604266401788ee139473885690efa20549a3400f802e3c34075800f035e03dc00c8fc9009241640f780051ea2047482b930f0ed247b4bb98f8d20aa11a4068400f81fa005c78680f70092416400c8fc920ae00147a884d12f8a415482784890a7a03a42bd857f0ac21bf40078f8d0c6205dc0d88fde81d300147a8811d108220fc3b591ed261e5dcc0d880e881fb005c786804920b2415c0028f5120a2157c2689055209e2734bfa8ddc81ef012408c905881d33e34068c1771fbd012600b8f0d20ae00147a880d1009214f407540d1802e3c340028f51009a03aa024c0051ea200647e480171e1a03a47ef80d10f06487c3b6804901d71344827404980020a2c02480051ea200647e4811d002e3c3482b930f035e03ac731975120a903ae04e80510e760af42628e69228d03460248581000a3d4400c8fc9023a415c0cc80d103d63e340bb905512da398a024c0191f92005c7869057000a3d4400084d1209e013429e80e91fbe0a2c024914d20a241546ee88011012202c3a7976f2ea23e340bb8e6281d304740d8956f25c9012633480051ea2415c00b8f0d09a2413c29e804d00323f2408e8301058e410c02481490ed21ed407582b7046e08ec1669191200101260028f510032005c78681af058e) (ReplayFast.packedGroup 6 0x2b945718aeb107a19ba051c18513a61edc08c94c10f8a49ac1e492b1140e206c8964073813606340418185098a1edc07e85c12cc60f5c39190eb150500f60c9809b031a020c0c284c101fa04d40cc803d0e5a01ca01ec1930b6202ac07e809b031a04d40cc803d0106061426287b72cc60fbc26f84c122620464a6080a321fe206c0c585d88147026c0c680fd0106130426281850f6e36cc08c8193007a598c875835b0cce27dc359937b00e7265c2ec403d8156064c2d8809b031a020c0c284c50f6e0464a60871b098203f409a81990b02137c09092f107924ac41b1803d088e018402b80730e5a274c71a80f50272065c0518f4b1e86047471341979f863eec720811d89320a7c51c40a3823a065c3c2875701463c0477a8e1b053e349209ccf4f1fba3f14785896f259e3912039c02d0c9606a403983af02723ef478281b51e8901ce09b86ad0cbe1aac79c816f20ea09d403981aa835305bc0c3413994d62ad453e92a9148d048635985b1013606340418185098a1edc08c94c101fa04843e29428824316c405584df0326026c0c68083030a13143db8119298212cc07e813503320f249588363088e112c35785b109be1acc9c6832b0b8205bc09c85931f7a409c810900d205e3e0472a8121020613a447541398c96137c21883af0cbe511c83a898f0c1606cc4359513106e29bc5ce8903180502ae0c9809b031a020c0c284c50f6e046407e80ab027206a4359810f230e538a0d4c5b1023253049789723079102ae041809b031a061426287b70232130407e813503320d6cb3191312e2202ac08784590df636a435b861f0d6504e607e809b031a04d404181930b62061426287b7023253046d9819903520cac08795e913a6538c35681390672192c39d84d10b8212cc90183af230a197c89687a7131e06cca89800d14de16a460141b3ae963b0c61e41ab95c22fb457841a981fa026c0c681350e76020c26881930b62061426287b7023253046d984c103321acc97892b10156016407983390d4e061c11a8e3708de41d413a80731c063c820c9c5b1013606340418185098a1edc08c94c11b66130407e8135033203b42e78209040e07f48ec9663079200b436986d706c2208435b86b30d56197c1d78a8303261cec16e4193835228c47de9021201a40540c98f04835322fc72f8d3d05b9020e07e809b031a04d404181998b62456a0caca831b0105261f38d44810716c426d80fd0136063409a8d0d021e1acc35b81490c52020c2cc94fb203d020e2d884db09ae017404d80fd031a04d4686810f0d661adc0a486290b9a06ac32f86250cc2183409b810d01ea10c439d85c12722066438d819507ae06a45188a830106351c0ab4083810637f46e08db11aea34b46cf8893037219ac90a40838366287c6df8da71b2e336c27582970902020caa841b3836636546cd8cd7059e1204ac541b3852a08e4182827f0f4a1f4419f95871ad633646d68daf041e1ce20d4cd8b19aa35fc6c385f51af5066638b83b71cb9065638d86cd078106362d884c92256183c1c986850d063aec0d486d5067a166405589c88293136cb888d0c826b068c08c8ad682630d541af41198e2e1b341e3409b82920f2c1da87170232132409a8185026203f4260809b031a065418b8bdd23b228ac2ec4195899213046d986b313ee4afa0c6c14907960f3c08c84c9026a04c407e84c50982063407680db23b20b2c01180bb2b42008c2d8844d09bd06360a487170232132409a81851b6604c407e84c1031a0c5cac6418d81360b2ca2895db0b621acc5ee85e70bb105266a385b10232132407e81350e361b3486e82c5030a5ce4b8184c107862f4c98b85c1026213140a4818d0466265a0c7c5a9242d063636690dd004600d40ab83c307ae27540c584df0e76463433087231506346c6c28d8b19aa1234a6e418b889a19848ff85e682931b3491d41358b2e0612098c1190992026c0c290f101fa046426485b1098a06146d985c10262093c0119047098212cc357926b0d1e04d474f80e32e72081c3f687172fda514401686e10dee5be43f580712d6904d6128824f01fa411c15885d901fa1704b9c8209040e0f2cbf69651005a1b8437b96f90e42231c663887f0ce504c6165968f2b55046675385b101fa04643d48d0d023216c438d83b9275a148c29585290da20ed404d80df021e02ac35b86b30076133c164959e82330464753412f999a33542828ce882331b2c62b93ad035603f42d886dd0136343426b80dd01be043c05586b702325f4c164812f0075046635b86b30dbe0b2c01c959f089903f62d883cd023203f4381871b02c204c417f82f701623594359413181fa16c41e6871b023204c41758ea68263058436683cd291e0bec6e780b1254d04be42f8666824f0e5422f40fd82320f342d885970982049c38d83cd0d9a0584b9c94f5078e2f4c05880fc824f046426284c10b2e02741e6803500420d8c6dd9739078e2f4c50a80b12a620bfa08cc5b10b3a03840c285b1079a46ec2cc40fd879a0bec17f84df057e3baa07bd3eb0bb503ae09180bf82ce50c2059d72f23b23962053c6e51882186a029c70f0cca022c01080532e52062203fc0b305f501965e7804b80fe03ac05f8c431622012c3288c9b014e03ac03f80710cca01945bb89e70d6e0ccc8c28c9d0d1e1a941c08a150562))))) (q (q (q (ReplayFast.packedGroup 6 0x1c410781531265083e10796c500e1083e10780710b4648740a985590dc610c405f420f841e473c2bb8cf702ce38846b180710d220b6a107c07102ce0b2c6b191cf0dc615dc3808fc71156228c43a90ef041e0b6e3ae866114a90b2e16580710b46059c05c82db09be325c65742cb8e4e0b2a16dc5772d8a3f1a165c0710b46473c2bb8fc7088a0b1e3ae90ff0cc2432a162d6e317110afe06d8956857b1ebc86d425786a65b4c1ed9513052a1cf2127c787057a0d542dd8257075a355423795f9049d0af615f843105790afe3c38c070b761b7c2ac85510da21b648b9870b07c606043d342bd8f0e306c5fd85bb15d2301c32d86df133e45cc6148d550bd6340c378831f10c621b409d886f0f964f64994861d169a099c894827109f643da15dc71325de1f84c0d42b98246059c73f402f806a00bc8948492856f0d4c9409484855f17ac84e429f8bd646fc12f865129110a66328833104ba0e420dfc1bf2d510a2e2d4827f828a09a612f836d063e151c3ef425190ca097c15d424f84ce4092026c6ef0099033e0f380ce8293399c0a4407f87aa01fa120c68d254508ee2db91aa846739d48af42278186581a109c5a526f104ae0958efe84231a24301420f8dd617ba104c32923a108162ce8938840316a441c415b8dea056a0fccb0503f25bf405741f9960a07e45788a39015e245448c90eb15c230d4568820115fe05144da9597085a1f5c3ec820f042243bc3fb918f2bce0fe427a83132ce24702100cad103f22bc405790eb186a2b842da82012b2e521410687d70bc243bca364201815e43ac57081f915e230d451c813b12662c0c13a85a7249907e656880af232e2b841a986ef075a095c3878275160e192c582823103f2433c79588f70a2643b457f41f98d1a1a2455e920f161102be58580af16164aac5688b0b246a22940fc8a39160a0f3433897b715fd02be55e80af1f2e2b420fcd3ef160907be3448c888057010c0158eb883d706e435191d083c754c40d641cfaae630b20e4c57900c906d60e28beb036a03ac91e8010838b03ac0da83d115b207145e181c917ce1bac1c181ce83a309bc19280008393095c07541c5836a03ac1a495ca823b44c488440eb823a2f9c075837f036903ae0e48beb02ce03ac09181d1240a1a240e28f3a83a32f0c902958f00e2253c03241c9823a0742075c11d17ce5c140da811d17ce2f6437681230d1217b45f58167005a48d407592b5114a10c412a887f0cea299479e888900ca14b4b15411d823a194456c411d823a2fac2df811d17d648d445190ef0392048c442803d1aa5072608e8beb246a22bc3fe8bb503924a5cb2f83f883b70f5c95b411da1d604720e7c065086e01c45ec88bb23bd07260da83d7221104760e78065176a2e940e48bc3036a183456c85eb086e047413b812307160b0c12a8a1112ea53f43038e7910da418c3d98bf120cd073e0da83cd0705072633281b5176a45bcb2a8ad90da61b3c5d2811d02463bdc0dcc3cd05d906d60ed8be7039205b45f58b3d03c619945e18ad90bd6552c431886f036a06e433f868f039e2f620dcc16d17d6072436785f7234e06d40b68beb03c6076c5f38b3d15b2552c43687cb0f661a341338e5f0cca2f0c32581c9176a0cc416d82a9055e0ac473c81eb0d0506d60b68beb03c6076c5f38b3d15b2552c43687b304ce397c332864b039225f40da8bb503de06e41988677174a0aa41d58962836b076c0b68beb03c619944be82671cbe2f0c5f383ad036a40920f7c16d17d6078c0ed8be7167a2b64aa5886d0f961ecc34682671cbe19945e1864b03922ed419882db05520abc158868103d71ab4842901c83c707ac0ed8be703c62f0c327816d17d60724484807117b2435c22b90d3082a354a0f5c1db17ce078c5e1864f0bd62cf43468e5f2c19078e0b68beb14162b640ed8be7174a09dc72f82670ca203420edc1c902da2fac0ebc65f05dd07260b68beb039207468b98be683932b640e88bc30caa048c72f81c92c1d074656c812302da2fac72f86512c1e1e1c03841cf8de21954ae741b9967a2b641988b3d15b2397c2ab954a82db2cf4346816d03722f9a0b6cb3d12e625dc346816d174a04f400886e9035e2ed41ed958f00e21d0c5bc91af066a4aea0b6ce5f15b2021c59e868d0dfa1b8c91a93e5114a048c3e18fb502da0ac4b6c8bb483931c9c0e2c03d2c5506e672f922882db2fac0439235114a05b4be9959b00e21324ac78fcc82db021c4bc868d0d122cf4091816d07a2254c5e18d4717c248d4032873f1d5d06d622b8bd883670f341a18f468357051403241a9810e48d20ccc25f066218ac62e41978fb246fa0c9c437093d063601e91b483171e9c4d091ac8273030c0084135847a2554a93412796862df41a68ecc82430514766411d8d223a1cbc195e681fb269c63f40aba5361aca051c6910245026e6028baa81071774b46403d81fa099c04d818d010613140c287b71b66046401e80a306b6598c1ca83ef024e1b6c46086230d5d028e08c81851b66028cbf586b7093618e435740a3a55e4a92039d7bf159a098455c403d81fa026c0c6803d0b62020c0c284c50f6e0464a608073005a2a0c79b8135032636cc2e084c10332028c332865f0bb2400c05593730bce047408a96ce823b179c894817f0e161b3c46e40ab944644ecbdf91b715c2) (q (ReplayFast.packedGroup 6 0x2440478a2b123e07b448341bd84ca068c048808f05b207040de85a70b5204ec4948933123d0b663c7916504ca0cb44859641120d099612e8331065a068c048808f01260b643e48793067e083419a81ed04ca26745158994867f1f1c3fd9180866b0cc4047809305b21f1c3fd832d02662582196d0eb0435068e10d81a3065a43ac473432d8346238c18088e905c6238446f826586a6023c049833104b60992187c091012a023c187430d92e2169c47142e3861a024404a832d14060b8c3c5917706690b8e196830d0122280c04a82e3066b16344fa42e3865a0cd4048808f061a280c2d381c302760f3419f80650346023442788831a560b8c50d433f9406024404a808f276e214c3ca81ed03690cd60d188f5065b086c1e6891a85c744a4be2803503a20b8a192c08d01c10c361e68d6f0437288410d803d1419086e0d188fd0122023c2d3832d10a61e540e0820d14560c344f741a3812202548c483250b72068c3e09177007a28349db83cf234a27ba0d1d1890346257418089c3011e52bc49d41a3a3120f34192808f012602e40d18a0d066a213c4418d2b145e0b0c67e9070834702e404681a322c23ecc6ec8937043613049274335a3120cb604880950b1a27fa192d18914410c7604680f306de024404989371f9e27b4085810f070e0e14450430180ee0c02187d3b7109207b2186c1ed13150c060018a2085eb114c3ac42eda5563d8c0da42eb87d6422206cc06101b10b8e2fc839685b73e9417b427da4ce0bfa127c03b1cd25f8a122c68b04d5090e83b908f07ee3faa116c2972065088e68b87268423348c38d42098ab2015c7ba41d1848a090c8ed9150838b146c3b141a183424cb2001c3ad0005068627e93350cc622f20c9d2372c810176226805d05fd04b621b827e81e3223c8d9848a80a701c4b06400383261c2c368820900a607143878665000604b432596e5232e0684a4a824703a20844aa58b4d01e22daa108c25f10d621b441b87e12baa301c1278c1b2b9a01920e8c2470c962ba41a994bd158a0dac34695fa834307448cb96e50e161c3c325812d0006199402986d1041207140d08b1916524564362806483a3465cb72870b0e1e192c09680030cca014c3688209038a068412f80f11836093c615915900c903c612f835304ee084400094b701e2417a0d0c1f9244a302c13b81a103a22dba104c0030bd610c4096870f0c960c7cb72870f0cca08240fc91b31dcd08261e5827c83570f4420582e31a8903c62378471007203c2001c70b0da2014c00181c5032604b4b729197035630a41a9868d22f907162d1855100e106ae02996e5164e014cb7291971852014c0c9812d0e1e192cb72825f2baa1f744348e7f142e2e441238cc28007014c0c9812d0e1e192cb7291970862000c6148b9106a60984b1c400387a2014cb72870f232e1b74111827d1f1206ac8f7910f0ba20efc6b0953100062c9a0d5cf890e1e199438783d104fa465c24992028007000c81582971d19064e0e28053a32e08c4ade90c50bce465c029412d825a1c2cb7282db03562f444bf82eb0e1e192c367866515b62f1421b819314ce16a48aa9149106a048c43494a1167e433c1378349041207ec11691f683570b6c09696e5032601dc0d58aac85d704b409d96e505d60bb464742ebadca04b45ed814503262a8216dc70b02760baa13ed38d25661042096c70b02761b44994812d05b5088e19295490815014e2d6827d28b238b4029412d80ee07140a2812d03262a7a108c27704be0004a7e90288327465c108412d838a05140968513232e064c108c3d30446471423284110226014a0c9c763148104b6385813b0dc25b9438791970cca08445d08ba7159a2e7422b82ed173e04b42898573086e16a42a081931069084609d870b0da24ca410842ed8e160bae36893288423084416dc07700c9084638786650e161b84b729197028a1b744c48a3514f229cc53784570ae610dc0c98835219a454a096d1971312296205fc9db081d014605f816700a2566a07bc9a11259014607b8051025a16d436f86890d1a4f645c2420f845e28aa028c0bf00a215dc07b812d0b6a1b7c40c93d9131d04b607b81670dfa04b42ba86e7042200b416d8eed188e1c0445787fd179a265c650820d0bd623cc10742db825a02fc3448050842301dc07b412d81ee01dc01680f7017e059c5bd8c91024606a445293ef0ce22a8a07bc0f7161e1a242eb40f7842204b407b421181ee04ec05f8167243a481434493fc825b4fac22283550b7622dc6a3875d21fe1334330851d26fa574207bc0bf02ce092c90e871d08625f1205fc12d27de00f405f927f14c502fe09e803d025a0b6c3738577042203dc05f82dd886224b207bc8f915260d54894824b01ee0d741ec42118aee169c1088c7d06aa092c3f580f70db20f62108c5a702ce15dc10880f712d22f02108c6e7017e10c46d581670e022294432884d0a4a168c451821106a20f6216dc03d025a059c16d82dd0b4e1b8c1aa80bf086221346d586d917ae3d8c1ec8b7e85bb298470c8a3c85b72a8c2d38ca885971c44a59420f8dce06a471088ab0abe5972096c20f00e2168c0b382cb239e1b9c2bb81b519ee1fac222824b025a04ec38088a50fb20db426f83730c661902165c07102ce24cc4d0813b08620b2c90e925303690b2e9f58070841f) (ReplayFast.packedGroup 6 0xd4c0fc96750fba21a43e38090872b0d84769439382360b6202ec97500b90af619882bd02650e460f981c0871f27b426f435f87062b3a1a5c03d031a061425f97390ba50cce1a597f685c7533c41141438646574494840d185c60ccc2d081a9115e1ff445287d901a231345ed8143163637a412f868906ce32cc1a883cd007a0b0c8cf814b1c4a580ca464333a1d60b8e0a18cad0b7e16dca0485a08553579cabe84f507b60d4c3fe87e10e820fe41fd963f22ae04140f482e282872e0c5ed826101a231340a18b1b066243acb308c1c82872f6c5c185a10d1a0d7a068c077195902ee1e788d080f7098403e402d80ca2bcc016825f175d00b603d8c4901762fd40d488a510ca00b4622864d066617ac4d686071cfe10c4623911b270202c4261811c817701ec624802d188a3b5c5d7407b866600b462289ad15e619448758bf504ee2ebc12f807b186619948b786b72d1a03443698edf050d01ee579802d066643ac6228bf504ee2ebc12f86f30ca20b342f589a90176065c03d87ad0fca21c415491792d8e0c241f0869902850cce5ab8baf066631240168c4515e6552c43687e12c8e43ac5fa433396ae1a340168c451f1e2bca016d17318922ebc1c88333188e00b40b381a9114a21941c78e7e872345cc5d78c491866195c579825f07222d5c91a88a506fe219473f8c46872345cc6248c330cae3d8c5d7438f84be2bca1c6c65124490e0e8d48b9a81ab079c18380cf0f3a03521b9c495071e385c714848503f10d9691c81a886bf37a458d435d8e220ff41fc82e103ce0fa21a0c25f173903a612b927d0aca1d8a00ec01d01d1006e00e801a867f00743df4339803a31ca19ac01d23ad0cb600e8a9a864b00743dd431d803a458a187c01d24890c3600e8dc68603007445442e3803a392216cc01d12090b4600e951a8557007496a4265803a537a10dc01d0e6d07b600e91fc838300748fc41bd803a47720d1c01d0e5d05b600e876681ab007406a4151803a482a0a7c01d2381050e00e91f2814f029c6e940e38a02038a06bc0d712ad04e612f81f8826b17c44e041299f6a0fb2070c44b138d032e80380e280171ab400540c98d121a4409a40c78b86306a062c68d04c25224b1f40bd86da1c443ee8869011902ee13b8655032e097c31f40ad815a0b4c16a8da6815b35f41688d7e814f04fc691409584fa478a049d26d15bd0246346954b0b423ed434f82b128f5023ea2b8f8b051d0236328962480eb1a3c1cf405988aa116c13a401d817a007445281a902a100760a881a300b2007406386df017a24fc03a88d9027a1a34043959b007a0c3203ac16d0179016600e80c7015a0fd489980ea803b00740658266803b031c2dd80c901961b7c3ec801d0896577402c84c9220e212c3e18091012a023c049808c80b316ec3ec844b2bba212c3e18091012a023c04980c509ba016403a808d9116253447085a70b15007606380c9003a131c2218ed4803b02343ec80c7017a03842dd80cb10ca032404781390d82029c16480bb003a054421880870252001c1b28606825316ec04680c9014e0b2400e8091012a050c2688f3106ca3f0205dc08d01c2029c04680c9059229a2053c6c1011a06f40a780bb126e04a401d80a702a1053e064808d012202540498fd10d0a04a430940bb819202342618151014e00ec0a78129017646f41e480dd063906f636085bb017a02340de81c109a2007405385be83830254049901306ca3d6a0dec08f01263c0c1b28006814f02f404380c9011a00d434a85f908b2171413885450d1e029a09cc0bd018e22ac43a80c9011a04e436a8527138e171416486950d1e09c40a8808708b21514372914082a316fc05e41438772351a09cc0c70fb20da409d932881c31b641a883690276268c19c8e68819702b445787fd0fb2032404682c31d6a050c06483cd011a038405682c304aa0db41b3813b06a24fdcbb1829307ae0fec10693d103c5031e064808d0196038405e80c70b7e021c06588af0ffa27844b5884b0fb202f4048809502a209541b394b30d861c442c540c78196212c3c680c90122025404793b70272031c0f682c311de052e0a594b082a3032405e80ad248e16fa09cc3250191032e3e180ad011e032c4a494af123d032e3e180ad011e024c065888b295e241a065c93f012a024442593b7129a1e34064808f03da054447040c9817a059c06580c91a55032e50d8139114a032a09cc84b0b6e02f40b38091012a048c7b1803d12b228249ec93b70dbe27aa064c881114e0322056c0ad0272004405e41398272068e0d480bc827302b401e88a510fe212c05e8091012a0f2c695813914124edc6a389ea818f024404a896b276e25c2056c0bd0b7e25944db80c711d216e405e808d010e068c7b1894307aa44345f486c902c25e146b49763015a44c20d1c0bd137e34ac44088a70351032e05e81670193014438240c7817a2594063808701923d8c4a140c992ca00f44d8830f2bea26aa063c1af027a02f605e8301122202f41808965065a26441718943011e024cb2387dd0f8e222a05ec2e3034624fc0d182e3043602f406580c7019243ac4a0917306a624042a291bf04be194413b86f30bd61f743eb88690f6221d43f18d03055618741be847b101e159c3b141a3811e024c13281bd041a24bc0d187910f8e222c48341a38346))) (q (ReplayFast.packedGroup 6 0x40a0a4c04b0206069c02580050d921b1c36686dd02c2099c5418d8703f203bc0ed821d0c8a411c0a4421d8dba1684bf58d5683f3012c0d3871524821b744ec86af16561a9432885a0834f012c00286dd224e040c0b0972f26ba4a84b4985e30b41040e0b08102809707e42df80870096069c893928483f300140f5c113095d076e38b83a7032a0d1c76d82eb043a1032025c3a71bad001600281d90e2a0bbcbcc930d09ad00160d38715000a49040ed81eb0dba058454182670e2a1b7c0da804b198e0514b1b8d1b086257a426f41eb8dba2ac20edc1610e2a49043934005800a043c0ed84270319076e38a84da800b402c89386c90d8e03cc002926a83b303bc06f9284834f01440b38e0e81ef35dc6d08de11b1a03fc18880f6832b1b741338194832f1c543bb415b82c204e689386dd075e099c6c08f3700e659dc1ed8dc8824b045411a41038dba2a2a07bc239052e4dc49c240d984ce38146e98d8d1b4233a4708810309d20ffc039829700860c4c18e83e11bc102be2468dee81231b3438b93ed0e4e0a4c092407581ee01dc0cb809100ea02bc8758c08815f024461d80d918d6069c4e880af1522051409c8274815f069c07b95850b8202ba09cc3db06a6144c1b487d70fbe1f6492588370fee150c1fd85a902b503660d3807501ee024406c86d10dc21be49b98c0902760f6ca4287d70fb243bc3fb872507f61704106900e81b303dc2da80751376069c04889d7152207642d38c7b1266148c4d08355027610c406c8c870272568a0ecc07501ee1c2432585b5034e024436e807b27b22db20d3c091032e2f1207bc0f7032f45cc03a415b87b61f943fb88c722ae056c1fc957d2bce0c4c08285c9066903de0488c8081d3222438988c7055102be12b81f8812303dc048819701d2048a048c1a703f2194443880af0122583c7438340834f065c0748091224622220cbc1f9015e03a430681a706a6065c3f288712bc25d2c11e4197815e065c0d340af8dd603a4057809103f217ac32881eb03b2048c34493d3235e0ac40ed41d980ea07e491281d883d701d407480af0d2207661e6891b1905069e0748091071a302a092c03d269d03a605780e924ae091a074c07503f2194409280e904aa02bc16686dd27b20f34161910f007a16ec53f9531175a07440168eff04d60ad4338814500b60cac3d68cfb000d049605780f7024a0e2a074c1f907ea02bc12a81d9034e03a413a81eb00ea1b742e180eb29022f020f5c3db04ee0dbc1fa873d06a207aa074c2772cc245fc3b1825724fa03a4216832f066e1a6408f839083b30f3405741a7834e01d42f586eb015e1b74887807503b2246c54741d984aa54c403a86dd1236351c8bd8c7900ca0fd428a80eb028a0db43eb873506a24fdc88483f10359069e03a891b180d02be04881f90c2a2cdc04880af03f218544a286510c7a04845a38125a1d601d2090c25f0dd61d8c13b835307b6048493e966101d219e434d8699024a0b62090c3db06a61bac2f5943d22fe231c46488cf04c609642fe87d9112e1f9c43987fd0c32521408f93f107f610742b381e5003503f638987e11112231c3f286eb0bd638e4af3948507b64fc4abe92bb16f2047c34d86990aca0b62057c0af01ef000c03a40af81222d5430a81f8812302442d180750dba4f6498b83cf007a405a048c0910b4601d42f581f90ca202bcb099317175a0f3c2798d0f03762972057c1f900ea552c43687e12cea0d443e587fd0b46584c98b83cf015e03dc53f81bf05320f5c13883b081ef168c03a961317fe169c01e8c36815f2fcc5ff8a6e812307e42d1871100ea0a7c7649613175901d6048807501fa02bc07b925b03522294444898f0d124fbc2db8a930ce2501463640f7971a048a057c09100ea03f40b3871124b606a4452886510fe02bc15c81230dc603dc5de8f3d14ba07bc63840f78352229443294b9086203da057c0af012103f603a809124b606a445380fd11361a2464140fd83b2024203ac0910b7e024404380fd0242069c03a8a4d168a0e7c818910880eb024407e81210352069c45282a506fe44241eb8075252d0a9659b8671007a08ec5b28a2b04934b4cb4641a7834e2dac04881a906b60f3401e8275049231e20d3c091034e07665e180af9c3202ba0d3c1a7128e29344e585a712622da20d3d49b034e2d140ec82a48743087c5154397968a0766515821f073d048604880fd27de052c5b540fd8352229404382ed0d1a18acacd80fd0b7a076483040fd94ba5e0401e8bc081232f2401e8c7f190a02445b8868d04c203f454a85a72ce21c4c4488c6f0fc204ec1b386c1250e36aa07ec03d01fa0f3c1cb8c850b720f3c5e4809116e20984346803d18fe16944288891032204ec6334091990a0f34bdb809120f241c2048cc85152a3f546428091079a5edc6378bc90ce2231c0908c8b06fe44242d083d72329048601e8c7f0b4a14546428bc90d1204843d1910482970b0c0a5409181222f221cbcd4718dd024664281f904be0e5c606835301221bbc01e8c7f210231bc28a87630b420dfc64585ed0e6a218c7678e7e872f30341a98c3f07b607e412b825f0b821f6c7db8c84812330345b88091187e0f6c5e48353124e02ba048cb710122322c2f68bc904c230341a986ef007a31fcafe947718de2a5428a814525fd02465e48261181a) (q (ReplayFast.packedGroup 6 0x2e600980af800a1acc35b8e6519d2050403a40ad800a370466d84611b7d021631386668083004c00286b30d1e1adc32586dd00820954a3182672a62284419382cd0122021405680af01721a7c333847501b21b745ef86df192609540028eff154a05142778ccd1a42347421d81a481b3001435986a10d3e1b24b9f86c70d9a1c5c36e86cb04525c7c0cf8399067a050c9a540b98dba001438a86cd0e2e1b2c65b8ec310fa12cc15881190ef6166417d80b9035902be0ac868f21e61b1c36683d7074a16fa056c0050159021600286b70d660104508809104ce0b341938085015b381c6758dc51bee368c182848109ca0a6cbbb408580d607cc2b48084812313fc9904085800a37cc6de8ce31b36021427383050536053a020c013000a1acc34786b70e2e1b740208091009618a4a2b83a305ee02b45418e7d0ad236f41508ce2815b363c2b48d868123024470686dd0b8600f45924091800a1adc32586b30d1e056404886df0dc61bfc4558875015a2c4c2f58e7d0ad21862056c15901225a3400286b70c961b7c37186ff114a20c435987150e2e01c41768ac522a60bdc218814309ad024600286b30d1e1adc325869f0d4a1984353862900ea1b7436f8091162e24f4598914900e216a41148a4681231b1c366925b074a0f5c87940418dba004c00286b70c961b7c0208b1f15aa2c340c78a3d1ec654345604041802600149214013800a1acc35b87150dba1b7c2ef80412aea11d433091cb116202446c08d8f1afe012c0f985612526515c1c283a30336362c27381090026361a048c0410dbe1c542ef86dd000a1adcaba91cb0cc2072c32586b3142251f425597ef0862034409f89b8810b00140484041800a021402080919bca042466d40858e2a177c00286b30d6e1b7436f8d4b1c0e0214696813f0abe55d46f9866109fe11cc2828a111b1502160ba8dd080831c542ef80050d6e01046758091199e02b4415879d015e03640428ccc81b31b7436f813f0a7a157c67095750942338a042c00502ea05c47214041810a001435b849700ea010405688291056487c3ce97512f76261ca8280d901ce041c0bf81751a6d041e68c81791a29039e0f4821681b31c5438b86df1a8208446e58d811a0205c40fa80b904cd01066a780050d6e125c03a86610e2a177c06c8dd5000a37140ba83a71a624a4c0208e991b45036636e86df2021021600286dd07ea02146e28d4f1baa0ebc0bc83871af20fdc6f1408587ea1c542ef80050d6e192c07580ad105220ac90f879d015e125c36f806500e20214ba8950504d102be36f806501d6333c66e817902ea334c66681e9028a5e82056c4e70a15024636f8e5300c9013e2ba813e8097012c0278cd5053635ea027c2a101cd012e0028cdb1afe0a5c6cb4045800a02b467f8cf9059e33f2008c04519c2013c66a40058122004400286dd0dbe0584133804b19aa2a0c9dd8ce8809700140254091800a0244028d12d0e2a01443f840918022001403a80af1be612646fc81610d5a099c6fd8d87012213a40218db4815f001403a848113bd004616682670021011602280431b09004600280110097044c0cb4011859a0044048804b000a1b7435686670c9601d436486c71996339c66a8cef150613a466e80af0c92338c18c806f08fa4964a2583ff19a6337c0838731062a0aaa048c04b000a01d438a80911a1612043f88d068123001436e86ad0cce1c5406c8dd10122043c00280750d921b1c38b86df1be6192423d83191bd64964a258f4d07fe121c3a480391cd5036600280750902125c6fa80af800a1c54048d12d00a34fcc26b404b800a01d40258e091a22533c10c8ced27e602ba025c00500ea1b74025812902ce2a0c67c8d8b299e27ea008c2cd0022012c18b80050e2a1b7436f80512896179c03895751b1a0b5c79d8a8280a3065400280750dbe36046e98579302e2f2a025c0050d921b1c36e864b07da0bbcb4790470b21004638a8005013e012c3f8801100ea256c02884811b620b4c6c5405199b20b4c66a404b813e376a008cd8705a636b2002c53b000a01440258282800b001400880910cc20a42008c00500a204e409787152482058413386ad0dba056c06c88b11af600440e7412f80a21c54920816104ce056c0b48051000a0584133871524821294025864b0dba05ec0c0812f05e222c454187311aed05a6008819482b70e9c6e988b11b0104e63308004825f01441ff804b0d9a05ec0c0810311620bc47bf8d44820735346bb8e051b4237846fa8d2f06ea041c18884e5067d02461a2805180961c542f3800500a20c640b086610d5a04e469f828d28ae00d4048405182c2001402886dd224e012c32584750656099c09c834f2e5e49640898df102d61ab408183d7025e22c479b8e47150504be66a80691ace35ec6c78d8b1b260c4c18741038e2a1b1c3668717073a0e941e1816902ea077401e81ac80a3012c002864b08ea1c5436486c70d9a1b7436f831b2e6a0584133813906de0e7413683a50bce05d4038812f01ee22c402891ea8097040c025831b0632056c0a4c6c70d9a4a52053c177094a05f46a08dcd1ba6158c05341038806102436681031b0206ac1334103846210244588dd2809705848b84005800a07ac02580050d921b1c36e81a70292040c0b08267150607646c381db1ffe191410e41038096) (ReplayFast.packedGroup 6 0x9542f586b50aa9010e09e82ed17120b0c1ad83cd2c060f1c45c844521d21552020c065115a329a01fc005220500de1cd8003027a01dc65e40338bf200d41648361072a034cb08402b8bf200d401185c4802f1fcc42e816d04ca01b41bb4013820a00460f4814e800b00dc0088013007e05ec0c080050056129425396b9006601046a68e051bda383408d80168067004c008818102f6001401f802b094a5ae40c187150bc200cc36e979d196100ae01580050022004c38b818102f61c540668e0f1aa232d470940058022004c38b804504ce01541358181000a09f40bd810b28c6060c140803f0d8e1b344ed83a500850116022803f0066004436e86df0056013c02584a5094636446f7853d11da2f52025c045009e012c09f404f805600cc02289f1027600fc0098011000a1c5c36e8d8d1c1e12942538e051bea37b454182ff05ee042c0c1817b064635dc6a681e50236005c70689db020618a4224404b8276004c0088715030605ec67a82f08057192c015404580260114020c0410021011600980110e2a060468d91f1116100fe00880050e2e011435f803e808b6044008403f8022533c0088013030200fc03a80330e2a1c5c36e86df03be0114025804f1ace33e46c681b7218e04fa027c0330dba2a0a025c0051a36348416a8006808b01d436e86df16fa0d346978573170d00fe0098183002100ce0098011030600cc34785c1007e3882021c0110112004c0bd80050e2e1b74ad3853b017d00fe01f80330026004400287170dba009c043808913b6605201fc03f0066170434780751cfa15dc09f403f8026004438a86df007e01d40c08d2f0bce072201fc013008a00cc00880050e2e1b740bd8089007e009c04389db081e569a01fd2550067004c019803f008501060c08d2e807f00fc00887150e2e04ec0ef94cf08ea00fc09d81af00660014020804b1b8635dc7068e05021207a42739361042900fe0098045007e00cc36f868f000a0104021804b1b8635dc7068e050212139c03281b5028a23c406a90f280971b7c29e80648087011436f8d2f036a439cb7340418dbe010c0328041009e349a022c1810021010600880050081010e00880051bda010625386b6807f00cc36f80110e2a01d40e48e0d007e37b403281b500ae124c2268d61007234bc1028eee807f1b7c21b806480671c542f04013800a004c01986b70022129c6e58dd3094a37346e880051b721c5438b86dd0dbe029c6b68e4300ca14f410881731a82472c3498563065e312a019c0331bae00fc7328dcc807f374403a803f08ee372a01fc0110e2a1b7c02b844d0842533c26d403380ea00cc6e684831ba500ce03a80331b96123c6e9403380221b7ca1340139ba2001435b87150bce374c01980131b9900ce0088137094a372c00ac48900e9004e00880051ba21adc23e80a700e9004600a87150d96004400980050d6614042f38048802b1c5436580150022167c00980050d6614049694011802a0014359805100221b243638033251e050c01f84b30d1e1adc32587170d965e34255843109a2111c17d9269009601147628ac8807f004c00286b30a021744969980a802b004c00a8597040600140554015808200ac38a80630066010402880110d921b1c9478013000a1acc28092bf000a0144359868f015a192c019804b002211d400985c1007e36f46cd8d87060a010c71d82cd002900fe00286690026080c02086b31aca0c8c28080ad1bca1c54364803f13da179c01e819c807f00cc025805108ea004c057803f0836020201fc03f008633e2040c4eb01021d143ff92c10b0212f2057c0330096014423a80051b7e36746c48d09060a010c16a8e3a815b010400982030132004402884750d92338c67284eb083602b4334867f067a03d49b38ce6815b00cc00880510d921b1c9478013000a1acc28092be80c7498c26d40418026014400886c90d8e00cc94786cd0e2e1a1401b8063078100de00286b28067004402884750026170400287170d6e1acc3258661064e1a3c949945705ee005466a8d8b1afe361ca1f8d7d1b0201a4272830307120e1469c8d8303e206f200ac6dd0065004602880130b82001438b86dd002200ac32586610d661a3c00a832728ae335417b80339c422a0a00ac01119d2001438a87170dba1b7c00a8cd30bce00cc207872b202100ce00a87150bce001435980e30025005600286b3002a004c27e871503fa00cc194838e8067052400981fd0022001438a962f248234d2015c0050d6d0056028800509421ada008c051000a1adc25086611bca1acc01b801309fa11d436e86df01220e8cbcc80331422004402580810e9e20bc05791cb000a379402884750022012c040874f105e1acc38a85e7041a005401592cd1bd500ae0288475000a379402580810e9e20bc3a291e10d6e192c36e80ad259a367c6c58d4b060a069497a802b00820b3491f8a82802b35246ce929f002a377a057c05108ea38149668dfe806f004c27e805108ea001436e86df040e1adc3598091074628440198037009605bc1b780af01c6472c0a480f6815f602c00a814880a3014405780750172121424b8df2817302bc03a80050d6e1acc673847d0912338c09b8ce08083040477c40138082004c6a6800501b2379405c8475002638146e98e0d09ce05d4697850d2506541206cc01319d1)))) (q (q (ReplayFast.packedGroup 6 0x2ac20d4c08714ad069e0438ab4834b021c5dd41a3810e2eaa0cfc08717a906760438ca48337021c6004197810e2caa0cac08716f9063e0438b948317021c5b1417d810e2e620bbc08712bd05ce0438c2c82e3021c5a9416d810e2a1a0b4c087170d059e0438b1e82c7021c5a14161810e2b2a0adc08715bd04f60438aee825b021c58b4121810e3294b378ab481d7021c66340d58c9e01d2069c18d1a1903362918036812f041406a4095a99e445c04a406980d20ce2043c0d30dfa16fc0d488a51062021c03a83cd019a03a401e8096819b57d406940b18daa4dca055d49b072d0296513837f058604740668eb51cf204b204bc0371d5e0292043c08701a6056c07585bf012e00ce1e682c300660ad204bc0b1012e0b9c08e84c326bd021e09080d3015616fc0d488a50fb2021c1658367079a00f436180e9006e16fc1ad80d3079a06a421780eb012202ac2df81a9114a20c43ec80871d4a05a4b3c412181d6024405585bf0352229443288a7010e034c12f81610d1252e444d843100e228fc09e812082c32c543388a4482b7034c2df923d02b603ac04880ab0b7e06a4452884b010e1bf42db85b1006e0584200843109b212cc05286711d4a084a0b0c0910b7e1bf405285bf0352229407580ab04be19c4520415b8b7e021c0d488a50156137c218840104aa034c9568447087e3aac1288865297203ac04888af0ffa056c12a88af0ffa22943388a37233e29120adc02d233e2c52075c0b501a502ae07580d3015606d2075c0eb007e034a09ed11b05e60b7a09cc33d0c6904662cc803681a7056c021813d010e06a445288a3109643bc06981190b6e00f401b8a4f2a8a2dccb3496530b86161c34784b31a261aca08cc0d3008604e409e40d3808604640698669012200f41768075027a06a4451883b21de2294425808724ea00dc16291a31c420c545128b810a3615ac8cc82f521bd034ea4d9129059217e406980b88233010c01e8119027a06a445282ed24ea2e4c444415b8086056c09e81a9114a20c43ec808702c605a40b385b702c23c720b4c2b30b52356a0b1c04302b604f40b18167826e16941b241638b6e448c0b0c23b007a09242f3415b827a14bc09c415583f628a4946413985da01c40d488a510621f6404386fd036a029409c8a52829b15cc03a41498a9a3cb2071c6230c5a038a0a0c0750b6a4f045158d731d8e062a09fc7a7095601d2097c1a3101904b626186a10a0502065d88081189645cc0974081976204b46288bb1027e16fc04381a9114a0204625413f97620504540813f00ea31440168e0b0d72425209fc13f028331449558bb10dc63d8c91a8b59114a219443f81ef0296313a09fcc5125562ec4540813d035222943ec8831012200b435c81398566566a097caf504be03440b1812f18a2152c1a98bf703522294315803f16b104be0978137807a00da097c0d1026e00b409c813b26e61444097413982c6160406882dd137104de0688515025f1d8c8758bf6825b097c57a4005800a0b6a094c0050ca504860029480823300144c94109800a1f52083c0052221040e002977a81fb001449240f7800a207a074c00521f1039e002912e81c7001436d40d9800a1c6a048c005088a16ec7d6824b029a15440aa86d10daa1b640718e750ef243fc26b80910cf60b0439d95e923a61472048c0e321fe092c0aa83550b7611142a8814d13423eb47cd80d90e76309c04884b081c703642228fad0b760b1a06cc4450b76154436c8355049626841ec40cd944e4424161811d13b63a8205fc5b1006d02be082814e815b0014a6040ab800a0f4487c404d87b6013484f91e480a30d4c1ed87da808700148834037800a441c01b404187b61f5c3ec90ef0fee4fe4abe4037808200dc021805117ca43ac7f88ba280a3010401b80ab008602b4592892b21d62b9c8b98b2301fa168c0288a3e815b02ac021804104be02b455580bf0b42023443680af0fc201d41b681451032326205fc041015e2f3403a40af815a010c5078041015e02e62da8050815f196c0218aab1ce604b464c40ad84be00dc02090eb22e602b46128fd52da502b602090eb01560a7c32889990c7a168c774805180a244a201bc0ab008600dc5d98c5921d62fe48b98c55053e2bda055c68d015602b4875803716762d2c5ad894b22e62e2c0908ac2815b010c3468b8e815700fc02040a780f617ac27981bb1a1d018e21b80748087018c09e80a7015601042db8005035222947cb8671008502ae002813d014e01047cb910314a1029e0318a63008204f41b2868d007e2cea040c7d910ca191c1b3813b0d821ad46d540638082018ca4d912880c700c402085b500a300149ec8993009f265c10f802a809700149ec4043a7b22dd2020c1b5008243ac020804300961f5c3f087e3009e1c4c55788e506a6455c13b91731971013e02587d90fee1f5c3f190ef00861a243468c2306a60f6c377957d2bce4fc48ab83fb07f25e4427a81f30626041400b814f02421a72025c04b0d1a013c53a8b4b00a2097c5734051800a0db40a293d90b763042025c04300962abc027d1bf1641012e611804581fa03a2021c03718a5010601b8c53197a010465d81b50d1237a45904041836a2a9c65e8041008601d409e82ed0cae06a45c488a5115e21943fe82c306b60f341bf9603078e22e48cf8cb921d2) (q (ReplayFast.packedGroup 6 0x814b2396750796080c1a880c3044e03ac37d816080ef01dc02e409f80ba01dc0cb405d80ba049c0da405d82b6027c02e8194813f056c0cf809f017e04b20adc09f017e049c021803d037a144ca2d814d21fa2f3410e4127808600f404f80bf0576098402e8126825b010c130803d0575027e04f812d00ba062a096c043013e069416680bf007a07540fa8890813f010c02e812d033a04b402e803d086202fc03181a902c6056c88d8713013e1f2ca5741a983ea00f40d48205028a01ec5e68d42835302fc448419d836a06acb38818e825b0174032812d032a067c01e807b017e2274434808d03b62f340fc4173843e265a05fc68d0256063c346812b008606a40b486ed032a16dc07882050ce2231c05f868f0e4217042ef40bf82561a2407586af0c9602fa095c05b00b904861038ff88213393c72682131c9502a62e180d080bb02a4021805d01fa03ac34480e72bea06ac03281212cdd03f60b6804a80bb57d41e680e90376019402e810906b6373c1588043007a02a4075868901fa06441e680e907021a5c2f693dd096a0b3442885c70e3e072c0d59113257604140a782352cde039a084c0a901d61a24021803d079a039c074817281fb57d4021803d015203ac344805d29ee039c1e683c306a21c4c3f08369007a021c02281d4815301747568043079a0b0c8849763078a1b64369836302120e2c05481f703fe3ad407e95d68153421c3508ead067a28540548d6882130dfc0fc805d22121bacbb18363210e1a3c02180e7121e3ab41e6838b02761b4c1a886d904aa04ac084836b2f6e06743eb81dd242502a61618dcf06c60f341e2890f01b602a4bd8819d1cd105869ff81f8827b00f404381710d1a226c8b2813c817f07d41b687d722ee00f4346819502c209a421880bf0a2a099425985871faa063a132d381031d02fe05f81a709ad04f609e836c84930d4c3778678848f07dcbd84245807a06940d196dd024904f60b8825b027902760e18e8481371aec04d4037813a00da0d1c1a307b6069211dd7392af505ce0dd804502e503be07780df01ca1fba0d6cd0d004a108446940b98bd602e41574093812606b211cc17d023108d612f80e703e908c63288ae4845703340be8552845303540ed8aea84433a8c1038e5a824b06d40738163007a55143fb9755041a04920c2c1a703090876a3481f8843311d422e4075893a01d210bc45100e9085623b8074842711f403a4211890201d2103c48500e907be246807483d7124403a41e3890601d20edc65b00e9074621c8074839f11e403a41c7891e01d20e1c49700e906ce22b8074806f167c01b41a7899200da0cec4cb006d066e2d9803682fb16bc01b416d8b5a00da064c6510191057607c85fa8293108c0a44155852a5ff200dc06b003504c62dd8130827339d475e41379cea1712078c0e701e104968c0815a81e31a340b140a3814607e2073c3cd01d206d205cc71122d100f601e80370b4e073c07880b901cd0476075807503f20e7c935868f0d5a1e2416f887081e300f40f540e7807a076a05bd7e906d902b604083db15c902960788074812b039c122408583ea583203fc2610d12568cb0584310fba446c43487c7013e39fc91382e080bb57d405a805d00fe0f34a47803d2a6228440e8818d007602dc580407f80ba03ac2f68689079a016c01e8037007e01c403f83d705ee0bf4195809f00ca1454042809506a2444c88086ef033502561a183cd21c5021603883d706b60f1c389911303221e540b681d50385017603f83cd00b6523c02e833307160fc409c811c80bb0f34a47807f1d6a017402d80850db21b4c36b835b06c604ac340830b0f8a03f41948aa8810b0f3401e829303c60f1a041c3cd066602941c5407f858600fc075868900ba0ef47d9803d03b60ac403f864b23861aba03fc05b00fe0cac01f83d7032e444c31e81a480ff0b0c07583bd056200fc02e86890bda3ecc01e81db2c8a4f4a02ec1fb00ba016c01f80b50249019e35984ff027d017602e81fb00b60f34a4580671e7208d42f9810d02aa0bec6b48255056203ac2f6868900fe583491593d280ff57d40384067879a021419081b300ce01fc041408580ba0f34a45805b0442401c1ad83cd02960d2ca4b4083838e4dd202ec0830095016e02d8095069202147c4805b07a20d2402e802502ba1354056409587a2025417140858d661adc042813e80b704dc07582c3026e03ac1e880d924ae0d2417d82f700b6134ca988594826f0d24359817d0a0200f40ce9755026d067601e8231026f05f41a486b309fe06741eb86b70c9649ec347813703f2232c37581ef0e5106761e8927904de03640c184ab09aa111c0ae417d86921acc09b8669257e04dc1e883490d6619a4b8b898505f6016c5088edc826f19848fa412184be065a075c0eb2bea0482075c17d28ee069c075812321fa01ec2d38136824304dc075803f03be048c0ce85a5007e226c43387130fc205f4130981b02fa0674130960b0242182429e822a8137231c3924087810e026a049c0870125049e0438126840b021c1a64203810e30120fcc0870b4107d60438a8283df021cb8f41eb810e39ca0efc0872df1075604381d483bb021caef41db810e57020ecc0871319073e04388fe8397021c50e41c9810e32c20dec08717bd06ee0438c5e835b021c52341ab810e) (ReplayFast.packedGroup 6 0x5e6427e80490e3248ea013c00d1ee6009c00387092e0a1b4cb468d0523720224b9c89d280133dcc02c80d10006003400481350102038c1d58cd115c903462e080d12d1a2c62068cf7300b3003402c8f5f000e04d41d5970501a2552411882771ea9016614e82a705463d5471582811e9500261258007826a05c47b98f6f02e605dc7b582071c564acca67911502f63cfc00380db1e4a158c02c85bb0456154c2ea85272f6200247994059801a04d40b88f731ede05dc7b582071c5605cc0bd8f2525663cfc0f294cf000e0eac9c68f5f00de03047aa8305264e3d2c14a873300b21ee2060c057124203020bbc173236600340b8865f1ee505ce0068f6f1ece07ac0e78e2b1ed6533c8b9897d09b105c60b8864b02e6107cb2786ae82e73dac0f18f6e82e33d9c0e38f6e82c3000c032802d02c23fc400696fd02c505a60b1868d0d122d240a58c1682cf03c451d416381e229c20b0c00d075604d205dc0bb0445032e00180ca826f000c04040e3836a003409a83ab001a45cc07181371fe2000c5cd8ba70dd65a344cb85c1041a101a09bc00d2dfa04f41eb816102b62b3409b970502c62e9a09bc00d159a056c09b812302c62e9c37b87090c96018c38e41638c2a00fc5994137801a5bf4566815b009e2e9c30a81371665058600683db22e6038a09bca012d19038e006800301c65bf409e8bb70102053409b40e3801a000cb82835f2dfa04f452d808102c2038c8368f9102c6158483740e3aa92038a0b1c00d20da3e442b1906909fa06849868bb920ca14f47aa4161826a05e40ba80c3280e3f8c7aa81b11f9504f60788a5e826f04dc09e415b801a14bc03885a92dfa29620acc00d0a5e01c42d496fd146904f60d990c8826f000ca19933308e2436486a90071c2904d60069685001a45cc8538137027a04d4744413d801a04dc38780a308de037c79a4137a14e42841038e89299e003400190a703c642ac1038e89039e42649c6907b01f61c2c017911525661be406e80db01be3fb44cb87c5052217640b7909121523e644e2830709e215840f6413583d646cc84c4131842240da096c00d02fa03342a884412e0a0684bcc809282575a1400641298b6e446c26b94cf12fa04fa08ec5bb236610a203fc1b5001a16ecb4685c11f62265c1aa917301d6526c98b820f225201fc359868f02e61c8409182df118d01fea4d86ad00fe00ac06940f180ca041c0788b9f000603c4016811d009e2f44764803f1671047656980f1800600b4094811d025600fc55f80f12c8201142d180408257000c0168257237e170c0b6804082530034001802d020e2b8c8b98c15014e00fc5a441278b46012a053c651014d04961099218823b000c032802d020e3fc46074107a1d6003207bd5452d81000e001800c81e7018c13440f18d1a2afa075c6eb0dda0342074c1db2941038eae5800c81c342fc2c28fd281870a4414780ed006a05ba059c65f001902ae0a68b188147003432f84708137022492e950a81331abc25784ff0ad9021e0548b2704ae30a2042c08115f22fec0e28c5a80b740e48208213207d013e8b9800c80431994006401f8046007c0108130807b003438486f7014900de04c8036801b04ac02781c9031e010c042805b009e021c0ee803d01220034346889b22ca551441e826100f60aec1b381c72a45021e021805b2bea0214066804f007a16ec02d942f031d02160da804f809e016c1078a2b2d1a021403f80e8810b016c2dd8d73041e024402780ab2936003435486b301e61a9c0fc86eb023901fe1a182f32401013ea4d805b225200d4011804f0d1a0d540218087007a024403f81a5024a06f404286ed1136170499688672d6a026c34786d5026e041c051407f809e016c02185bb016603ac03f968d041e343409d8db326e502ce02d912900560e8402d404f80b6058c0bb91290166013c0ef40b3806a008c02d81690dda05dc043818b00860d5401e800d008a222445a889d02e220f4463917710d2026c36a80cd0b8658142c4954d07ae14442b881910d1e4ac40ac8137208e3e7204dc05b012216ec2a880f7086207e41f69526801b010c0064085810e3084122400d801a021c095803d0136077c042818b02d2444c376832b2c8a46ba042c12b001a026c0ef80eb0bda016c048803d113a220c05981970ade192c04240b383b6279204dc05b012200f407080c3013607e40d9954b02cd026e34697d3016612cc0d381dd2a8a026c88240e190ce00f425680c380b602440b481b303f2063c059c05b0b76021c919400d8186021c095805b012200f422780f100f6062c0b483db036605c40fc80b303be07d400640b38df60d6c0bb805b012216ec0438fb505921a7cbe981350be219f452480e30512038476580b30d6503c607881d9007a016c048844f010e068c0de81a5024a06cc37685c103f25ad434781072251030e095805b01220fb4325803d01861abc68f82ef0d1e12cca6580ea8187016c04881db032d02fe7348128813f069c049c0cd0471021eafe805a80ef0974977405d81da462a02dc04300ba016c03b809f018608141d38087012606d403880bf0415030e02e809f074e030c02e805b00ee01c405f96b10279027e04f80c380ee06d204fc077013e017402d80c304b6063a061c04300ba016c04f807700e202fc44d8889113a22448b288c71106))) (q (q (ReplayFast.packedGroup 6 0x11c01d8015005201cc7f8820a80774af4a3891b127620154003803a802b40a41098015204a46cc8114035879a08ec07e40258256013c02b813500d60094089895b0426005401a406b811601ac000408ba57a0154003826a80d71accb468501299e269490382f90bce087c95f4035811641fc84b4029838a0342000c057299e007402781d901a204d407d81c50426016488a8029256603740b581ff214a02ec1218291006a139c0f480010622069415540598426005406881c503b2425c051822300b1015e027806b03b1011e02380a4803b013c09581d901a20714012907d0d6639942a7813521461394023806f042a426c88a80572566001c0ff826b1fde424c678801c804b07640958135008e044c4ad808b2136009410a929880d7011c09a40658b82170c0b685e0808f01940238029013a428a032c065002a070c7414065a13607bc74540598426425c27f84fd2119011e10982111d1500e68969333023100d68478213212500c65568ff114f1008e01880230386084c74940319d2a42d410390b880473a5c10890b6800f08dc01c80350062008c06e80db01be03d405080190226042c027846d020e07fc1488097030205ec05588d501a639a40328007008e016403540ab8032008c0278113012e060408381ff0072042c05080db006a00c411585d52f62529435981432561025e02780190226037408382910216034436986cf012e16eca5286b3028602ac1294097814200d406d810702de025c0c440bb9fde084c7f54097806a036c0508039004600c4734806502ae07fc05d4059802a084c02c40658bce1c64b2d81e280b3079c1eb8035004603c40da80650176055c04b8059019e03047b240bb807200c401180ba80b301940f38097019e3d7402c8f52819f079c0ae81452fe63c5492480ce812f3b8448e8f2280d701ac7938ee51f4603847ca406b80d603948248f571e22025c83540e586ea039478f93891ed903961ba831103ce085427280e5064a0b4419f9327238e06cc79081551ec1011e0238ffb1fd23d047bd8fe509ca0c1c0f8811b06ea086a023c015042603c47f98fe71eee3f840b29327052a3f5a003c0190216028407a8237000e03fc7fe8f791fc63bf47fc80f11bce046c18880470382085c00d40ff8032042c08980ff1e1e3c5c771805986ea0fdc02c40ff96c2001a078c14d00c903968608f69217a420c7fb8f1b01c301bc04bc4e5036e025a069c0d3216e42e410a90b281a7034c85a81cf2161034e00a8213215d006606982c9004600c401a86130032037c01c804f08da0284342813f09a2045a069c019009e5b3a00cc0df0072013c236813f1242037c01c810f007a028406d80310b76179c35685d909b600ac00c8184817f04240e182111ff5028601c80df08d6044409f8921009e043408a80df01ba00d46a394a50d661aac33d81a701424ca436880d10396013c01a810d1a8e529406e80df022a1acc355867b034e028499485bb052253ec055c04b04cd028606d80dd02fe074c06897b10da60714740406780ce049472d409381e22a62042d03d040e40d2033cc192432081c05040619c9a04847fe4009826a00240bf8997009e00240338061026a06f40c0803d038e052401780e10b76054c22192ad010a021c0b5804b017e034a043c185012502160338431036a06f409a8009030200f432580ab039602144dc808681c3010c07f406780ce02ae00481bd01ca02ac07080ff97723cb2055c0e5037a4fbc03280ab27de04d40e58ae9036a52143ef883701ca019403881af001205fc0ba81bd03023ac47fe8fa90a92074428440e5837a04d4004818101ca002409a817f037a060401e864b00fe10c4aab85bb0bce012c562407f82a601fa070c135001206f40c0813f01c205fc9f781410bca2ee499640e1837a04d40048181027e072c0ba817f009e0474949816100c625f474e8ff51f3e419407080ff17724a7c23682232161019e0de800900ce04d40c080e5827e013c08e4067837a04d40048181027e013c23881350396013c9498181027e039427e84ff0446019c101805f045a07ac74a8eb70e3e3aca070c3cf01b2066c0e683e501c107ae0f59330845b3a74116906480bf0f3402f8a112a623bfc12781cd01b106f60de8049804201220dec009030204d2070c0e12185026e0de81dc8007000c04d408580060212056c0030159020e00180828463000c1c141d780060d7a006c1d70019089e00196768373000c0dc42238006401a10ec0031e71083e505800c8417000c79b4205800645c2101c0032e5d07fe00187c483f3233400641f7800658c20fac0032d75078e00189d483bf461400641dda2de00320ecc70f00190756001896683970eac00641c98e1200320e3c7070019071637c800c837b1bdc00641bb800629b20d8c00318b506ae0018a848353000c63041a5800626ca0d1c0031225068600189bc805b000c016419f8006296a0cec003146d065e00183f2832b000c5db419180062b3a0c7c00315f9062e0018bfc82f3000c5cd417780060d3a0b9c00315f105c60018afa81a31c2c006409980062cd2044c003157502060018b5e80b3000c5fd4049896212bc20f800d201622f2013d0052a92406a004c00d000e199400680270012001c09a916f1ede45cc36886d300923c940bd80988093158c2b08f6b1ee2) (ReplayFast.packedGroup 6 0x43bc3f1832b0612041427a820d03d21ac40a880170c9647ec34e800f2c1e0a548ab837706b2057a017c001032a46fc3f081270e2500ae34780010032007c0158195010246fc3ee88690362077c074806308620504016402b80021a3c1ed8027167e1a34099825d23ca1fdc3fa82b110ca43bc0158123009a17a4367860503ba076a015d7e703be076a013c3db00020d4c8df825f04ae1f5c028966109ea1f8c0f48309020a455c00b829d11861a7200fcadb02e22b1c3469641008a168c0208b2680330004347801901661aba00cc1df185208a45d38aeb04be062c01f86b30252099c5a782032606014c0cc4001a7c60084348800127c6041c00c864b0d321a6c306801f03ea2bb40918027182e018c01b89b8804f16ec091804b16a2029c0df806509e5007e9f1860d0002041c00c802700d61a3c04780690b760364015801f04ce02541749312803f16ec06c8079044204fc029802f00e60b943408f9b0daa007a015c90d005644a2034c001020e00640138079027e4c9c041807300a702140e18130804f18349f180c1023a1a4400081070c9600e457685eb00a6305a00cd3e300421834348800127c6041c00c864b023a009c01c8aed0bd6014e0918063063e00de0a2804314f5009e3258ae302d2058c5cf85eb27de097c0294019804e006412a810700021a44347803715d9009e00c8691004e0a1201bc0a300e5009e00c8255020e0004039868f014500669f180190042022c133813f2bea4c9a00cc10727c601ac00086910d321a6c0ee8019013a025c05094cf006e06cc0138fdb1f0e3c2407c81ec806f3d247eb8f831e0e046c07c81e50435009e30686170366084c01380091fb20e4c7c240198c1a00dc72b90e1051e0a440d9824d003203b41198c1e80cb0f74034403988e21e8407740379ca2185c72b401183664342000c68f03be0044000869102461a3c00dc1d506de064400d80050131006e46b8013836604da008c0011fe206d2007d57d00ca06d2000c6990d361bac1a985eb01560004325800f07b6029403682770021003e007876301560dbc348868f031e02240d18004801f00041a986910d1e1444057802d0b7604dc2a985510a3604ec2188037297e192c2f5836f1a06181c1058005031d000600786110026000438885a3003602ec28896670862549c43687e11066521200dc5a30e2217ac1a986eb110e47243eb8431290a04ec29f855900590006009800f0c2e18442f583530dd6183400d871f06ea000444b883d0ae204da000c0bb0a2204dc05f851b02fa00e47d380010455006e00983530dd6006c3f288c706f604dc03a85650e4901d6009801b118e1bac1a987e5026e17ac443888d0fae52141b3813b00ea180444d4075a31e07842e18895045600b200dc0130dd60d4c2f588970fb2521409d80bb026e146c1154013801e09dc03680ab0bd60d4c34c869b0dd60f6c008c01327e201d404f87f7112e159400d400f81560d4c34c869b019e0f6c8ab80a5085a09243f287e70ca21f643fc963f07f217f40078010819f0d4c37580c1019e00b409b80d180c603542f5814d0a263ca438891c8819f030406a85eb06a61bac3068137036618744388877112e1d04288851b06fa05f42ae803921a1030634781de817f04dc28d8513005a08ac0968001017e43442ae8fa6817f159c2ad8faa817700b4057c513026d02ae1a996410d1a09843ee87d722ca21a43f188870482281428884310c22455c44d85a30a6615440164005a10e4f3c1e682c30146088c36a86d70d9e0a1c00240a39f7e421c9e782c3044e1b5c3bd409f87f602ac1fc4075944602aca89401b86a604dc1ed86990d361bac051801b0ca218441bc89230025006e09b86eb07b6028c2f583530d221a6434d80a500da09dc13c801327e201d4b30951307f2098c2e081f30fee1f6444b8369023e006c58e85170a3e027c58640758d3204dc37583db01461a6c052806d04ee004c9f880ab144607cc0a7810106a60fec3fb87d906d217ac44b811f00a20c043fc881704c6185c13c868f003610640ef80748157079405740138e821f9c46787f90e4a0fec00983f8814b17ac1a983db0dd609241bc873d03d21f943f487e70fb221d43fc91bf0c3a0fe403780ae814717ac1a99641018a1f5c3089628800305d400040a182f6000204ec1810001025e0c1800080d7071c000406182fe000202cd0190426407202bc1fb032d015605f8060802317ac02a825904c6041402b826107b60d4c377801100da01bcbc882b70fca1fa444b8875067618743e985fd008a14d42c185aa80230414008805480af07a41a986ef09ea579c46388c90fb2225c3f3948527e20c343cd858e80ab17ac1ed83530dde5b4cabe873d22d65174511825904c2098c02a40478bd60f6c1a986ef04c6098412c82551462011ca89957d0e7a45aca2e8a2300ab231c13d81e5020a1f64a42830d2fad011e46d85eb07b61bbc02a83f907f6011c0f481050d121a44ace88c509da0c0c19a405586a61bbc3fb87f9112e1f9c9f885651479011e522832b1f7d00ee00085bb094e488a014c0010b76154c29385590456072ca0382471da20afc0c340258a622b3200ecba7028a29e2000c04f000100569f789970b6e5a340fe822f027234340d6818c800304ac09a8047002a000400e895b00b1005609a812b004a)) (q (ReplayFast.packedGroup 5 0x97c3b1823d002614dc05b400b800200442f58005002e00640058513026e45fc00a85fd0a6a0112005c201001606749f78172803317fc8bf90fd02e5005e2f580170862006c062801880370004379835310aa113c0fc40178bd6064c00c82010016005c0444019804200042898019017d004600280d500c6064c0088001002604dc00ccac122fe005405a8145008d004e128887104790046379800506a60342005c001111a3302002c1b5007e001c0028ad3036a2b54289800b029a018c55b868d28b616a49f78a32801b000413b83db2bce1d8446486c10c75001608380e7036a001c002800d132e08947f8815b027900360028997041a3fc407b8b32801700847d881b4800b002c0028bcd036900160c8800b000a02640ca85eb0ca2552c431886f01d6030430d820f0461002e0038191000a0264016868d00c6002c00681230bda010c0cf85a900ed002e0ca80070bd606440ed802d00c6001404c868d0416182c431886f0002004a002c00700320644002800d032a0004328800b0022041c0bc81d7047a006c43b86ad0a9e1ecc071904903860ab2008c191001a0654328801080275b1c08381788023001c016813700720042005c00503ba00840e286d30d9e3bdc0dc400582460014027819503ee001c0c881db005a018ca5c886310de17b437580130c3100160918019032207540838179009e001401081952fd6075c32880c920e6412c2188a8d0016285200cc019009e065200cc32b03220004328810702f208f44388043079a00ccbb48122802f02d40ce4011829a004200ac3db290a10b43eb87d921de1f8c3fb95e72afa4fc41fc83fb000213d418481f3020a0cb400b88790d3900260ed80f2800f0024003809d2651001e04880070079002600386d10391001e2dd80090076027400380d70ab1002603581dd0b76041c035864b009e012c08e8267002a006409d8061004e033404380cb02d6017402a8023001205dc72f805907ee00a40818066805304ec03f8089017205c2013c267009e041c32583e51cbe016c2e180a9026e031c58c82bd1701006600a958f0b76012c133804f023a041c115855900520f9472f805b0b8600640c383710186036c7a683731d3500660278107043a0a441028057020e019c0568022802b16ec0258997002a018405840078b7602741048559000e255a007c25f004e45fa002c00501664f8a002c01900021a3c015800f15b605c40028b2d0d12049c0224005926a0012007c02b0d1e000400c800f0d1200bc0d08005035100be00c868f000200ac0078689004e25fc0028122801f1bbc000868f005e0f6c013897b024e22d45bc87432576) (ReplayFast.packedGroup 4 0x16001c04d8001001a001c00281dd0da60084b4681df0a0200d40014005800a2c9c0838008801b01240034009801e30a2003c04f020e0024002800b001a097c0ed800f00224fbc0034011800a000403e960f169e052c617400d820e000457580b5003d001e00380708013002c027800d000e01c40008093000a041c0088009001e0072008c0070002024c0028a4315d6051400a400d809e002c0038fb10b6e192c000809300c6001406c810717da00c41458aea8017013c003802d0002010c0d5800d0b520084005400d80023ec40d8400b800e00b40318001000a05c40d581db04fd000600380010016010c0b3400b800e00040168651001a010c08381628003041c0028001028a051c008800b0086004c3468a4b007e29da009c0070376097c328808d0c4221b403887fd0f9600fc525833106b900060028011002e194412f86470bd626e4004836d086a10ec3eb87df106e231c43886eb00021c8430c80190026144c4f4401986ae146439a401784be02f2009c8c710e2000439086190c3613c40378273025e0862008c007000a0004375800b0bd61834083890d002208a4031801300f61c7455c8aed016a28d4012867110e2186c11f808305864c9c02f8f588027041c0ac4011820e00847d88ae880170014000800b0ca2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43322 : (runProg 6 (evenMask 217) (s43322,get4 s43322 0) p43322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h50 h63 h64 h76 h84 h90 h93 h102 h104 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7491 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R Z4616 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5441,Z1638,Z1638⟩,⟨(R u50 Z2579 50),Z6666,(R u50 Z2579 50),(R u50 Z2579 50)⟩⟩,⟨⟨Z164,Z3805,(R Z7696 u28 28),Z164⟩,⟨Z941,(R Z4982 u107 107),Z941,Z941⟩,⟨Z1825,(R Z5688 u48 48),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6839 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4123 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5129 u84 84) u107 107),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6946,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4297 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1369,(R (R Z5278 u48 48) u107 107),Z1369,Z1369⟩,⟨Z2295,(R Z6362 u28 28),Z2295,Z2295⟩,⟨Z3443,(R Z7205 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3668,(R Z7522 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R Z4667 u48 48),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1692 65),(R Z5479 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,(R Z6727 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z268,Z3854,(R (R Z7749 u28 28) u104 104),Z268⟩,⟨Z982,(R Z5024 u107 107),Z982,Z982⟩,⟨Z1847,Z5779,Z1847,Z1847⟩,⟨(R u120 Z2854 120),Z6861,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4152 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R Z5165 u48 48) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6126,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7039,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4351,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1391,(R (R Z5318 u90 90) u107 107),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R Z6434 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,(R Z7273 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7561 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z4914 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z5608 u107 107),Z1740,Z1740⟩,⟨Z2661,Z6765,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R (R Z7808 u104 104) u108 108),(R u7 Z304 7)⟩,⟨Z1056,(R (R Z5064 u84 84) u107 107),Z1056,Z1056⟩,⟨(R u102 Z1899 102),Z5833,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,Z4195,Z450,Z450⟩,⟨Z1210,(R Z5204 u90 90),Z1210,Z1210⟩,⟨(R Z2157 u58 58),(R Z6194 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3339,(R Z7078 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z676 u30 30),Z4462,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5355 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2401,(R Z6514 u104 104),Z2401,Z2401⟩,⟨Z3527,Z7314,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7602,(R u65 Z70 65)⟩,⟨(R u50 Z882 50),(R (R Z4943 u90 90) u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1790,Z5643,Z1790,Z1790⟩,⟨(R u120 Z2698 120),Z6807,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4055,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1102 u30 30),(R Z5090 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u12 12),(R Z4255 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5243,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2196,Z6262,Z2196,Z2196⟩,⟨Z3385,(R Z7124 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨(R u63 Z1572 63),(R (R Z5390 u48 48) u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6586 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3570,Z7416,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3641,Z7499,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4635,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5449,Z1649,Z1649⟩,⟨(R (R u50 Z2585 50) u58 58),(R Z6682 u104 104),(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩⟩,⟨⟨(R u76 Z185 76),Z3818,Z7716,(R u76 Z185 76)⟩,⟨Z961,Z4992,Z961,Z961⟩,⟨Z1829,Z5700,Z1829,Z1829⟩,⟨(R u62 (R u50 Z2777 50) 62),(R (R Z6843 u28 28) u104 104),(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4128 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5134 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6078,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6955 u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4306 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1375,(R Z5285 u48 48),Z1375,Z1375⟩,⟨(R Z2318 u61 61),Z6378,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3449,Z7213,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7527 u28 28) u108 108),(R u65 Z25 65)⟩,⟨Z799,Z4702,Z799,Z799⟩,⟨(R u65 Z1700 65),(R Z5489 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6741,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3861,(R (R Z7760 u28 28) u104 104),Z285⟩,⟨(R Z992 u28 28),Z5032,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5792 u107 107),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2863,Z6866,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z418 65),(R Z4159 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5174 u48 48) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7054,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u93 Z641 93),Z4429,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1427,(R Z5323 u90 90),Z1427,Z1427⟩,⟨(R u62 Z2367 62),(R Z6454 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,(R (R Z7283 u104 104) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7584 u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4921 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z5615,Z1753,Z1753⟩,⟨Z2665,(R Z6775 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R (R Z7823 u104 104) u108 108),(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R Z5069 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1905 102),Z5864,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4215,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 Z1223 120),Z5212,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2162 u58 58),Z6210,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4480 u107 107),Z682,Z682⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5361 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2418 63),(R Z6534 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3533,(R Z7322 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R Z7613 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4948 u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1803,(R Z5665 u48 48),Z1803,Z1803⟩,⟨Z2719,(R Z6813 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),Z4071,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1107,(R (R Z5095 u48 48) u84 84),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R Z6014 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4266 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5250,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6298,Z2207,Z2207⟩,⟨Z3412,(R Z7148 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),Z4571,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1582 93),(R (R Z5399 u48 48) u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,Z6606,Z2507,Z2507⟩,⟨Z3577,(R Z7440 u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z7505,(R u1 Z13 1)⟩,⟨Z772,(R Z4653 u48 48),Z772,Z772⟩,⟨(R Z1658 u128 128),Z5465,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2620,(R Z6698 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z968 u84 84),Z4997,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,(R Z5757 u107 107),Z1833,Z1833⟩,⟨(R u63 Z2836 63),(R Z6847 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4139 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5150 u48 48) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z6967 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4319,Z599,Z599⟩,⟨Z1381,(R Z5293 u48 48),Z1381,Z1381⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨Z3455,(R Z7222 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,Z7532,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R Z4904 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨Z2651,Z6751,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z289 102),Z3866,(R Z7771 u104 104),(R u102 Z289 102)⟩,⟨Z1023,(R Z5040 u48 48),Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5800 u48 48) u107 107),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z6874 u104 104) u108 108),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4170 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,(R Z5188 u84 84),Z1193,Z1193⟩,⟨Z2140,Z6158,Z2140,Z2140⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨Z653,Z4439,Z653,Z653⟩,⟨(R u93 Z1475 93),(R (R Z5343 u90 90) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6474 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3512,Z7294,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7590 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,(R Z5623 u107 107),Z1766,Z1766⟩,⟨(R u50 Z2670 50),Z6793,(R u50 Z2670 50),(R u50 Z2670 50)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R Z7828 u108 108),(R u7 Z315 7)⟩,⟨Z1079,(R (R Z5076 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u102 Z1957 102),Z5966,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4226 u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨(R Z2183 u108 108),Z6226,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z689,Z4493,Z689,Z689⟩,⟨(R u126 Z1541 126),(R Z5377 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6550 u28 28) u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3547,Z7337,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z7627 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z4956,Z917,Z917⟩,⟨(R Z1816 u107 107),(R (R Z5673 u48 48) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2741 u61 61),Z6818,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4093 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5115 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4283 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1353,Z5256,Z1353,Z1353⟩,⟨Z2215,Z6318,Z2215,Z2215⟩,⟨Z3420,(R Z7164 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z722 7),Z4584,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),(R Z5413 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2544 121),Z6630,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,(R Z7456 u104 104),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,Z7515,(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z4658 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1668 1),Z5471,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z974,Z5016,Z974,Z974⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨(R u63 Z2842 63),Z6853,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z387,(R Z4143 u84 84),Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z6110,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3209 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4340,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1387,Z5308,Z1387,Z1387⟩,⟨(R Z2342 u125 125),(R Z6410 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,(R (R Z7252 u28 28) u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,Z7549,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4909 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1727,(R Z5591 u48 48),Z1727,Z1727⟩,⟨Z2657,(R Z6760 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u102 Z293 102),Z3875,(R (R Z7787 u104 104) u108 108),(R u102 Z293 102)⟩,⟨(R Z1049 u29 29),(R Z5058 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1894 u38 38),(R Z5818 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6878 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),Z436,Z436⟩,⟨Z1203,(R Z5198 u90 90),Z1203,Z1203⟩,⟨Z2147,Z6178,Z2147,Z2147⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z665,Z4450,Z665,Z665⟩,⟨(R u93 Z1481 93),(R Z5348 u90 90),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2390 126),(R Z6494 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z7303 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R Z7594 u28 28),(R u65 Z66 65)⟩,⟨(R u50 Z873 50),(R Z4937 u90 90),(R u50 Z873 50),(R u50 Z873 50)⟩,⟨Z1779,Z5630,Z1779,Z1779⟩,⟨(R u50 Z2681 50),(R Z6801 u104 104),(R u50 Z2681 50),(R u50 Z2681 50)⟩⟩,⟨⟨(R u71 Z319 71),Z3955,(R (R Z7845 u104 104) u108 108),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5982,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2963 121),(R Z6897 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4239,Z493,Z493⟩,⟨(R u57 Z1251 57),(R Z5238 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2188 u108 108),Z6242,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩,⟨⟨Z701,Z4498,Z701,Z701⟩,⟨Z1559,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1559,Z1559⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6566 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3564,(R Z7406 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7691 u28 28),Z141⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨Z1820,(R Z5680 u48 48),Z1820,Z1820⟩,⟨Z2758,Z6832,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z4108,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R (R Z5120 u48 48) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z6936 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4288 u48 48) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6338,Z2256,Z2256⟩,⟨Z3427,(R Z7197 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R Z4602 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6646,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,(R Z7469 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7494,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R Z4623 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5444,Z1640,Z1640⟩,⟨(R (R u50 Z2581 50) u58 58),Z6670,(R (R u50 Z2581 50) u58 58),(R (R u50 Z2581 50) u58 58)⟩⟩,⟨⟨(R Z165 u12 12),Z3806,(R Z7708 u108 108),(R Z165 u12 12)⟩,⟨Z942,(R Z4984 u48 48),Z942,Z942⟩,⟨Z1826,(R Z5689 u48 48),Z1826,Z1826⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6840 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4124 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5130 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),Z6066,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6947,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4298 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1370,(R Z5280 u107 107),Z1370,Z1370⟩,⟨Z2296,Z6366,Z2296,Z2296⟩,⟨Z3445,Z7208,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7523 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z796 76),(R Z4668 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1694 65),(R Z5481 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6732,Z2643,Z2643⟩⟩,⟨⟨(R Z269 u38 38),Z3858,(R (R Z7750 u28 28) u108 108),(R Z269 u38 38)⟩,⟨Z983,(R Z5025 u107 107),Z983,Z983⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨(R u120 Z2855 120),Z6863,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4153 u84 84) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),(R Z5167 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6130 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7046,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4352,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1392,(R Z5319 u90 90),Z1392,Z1392⟩,⟨Z2348,Z6438,Z2348,Z2348⟩,⟨Z3500,(R Z7274 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R Z7568 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1743 102),(R Z5610 u48 48),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2662,Z6767,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R Z7809 u104 104),(R u7 Z305 7)⟩,⟨(R u93 Z1058 93),(R Z5065 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1900 102),(R Z5843 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z458,Z4203,Z458,Z458⟩,⟨(R u120 Z1212 120),(R Z5206 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u58 58),Z6198,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩,⟨⟨(R Z677 u30 30),Z4463,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5356 u48 48) u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u63 Z2413 63),(R Z6518 u108 108),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3528,(R Z7315 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,Z7605,(R u65 Z71 65)⟩,⟨(R u50 Z884 50),(R Z4944 u90 90),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨Z2700,(R Z6808 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5092 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6002,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6912 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4262 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5245,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2198,(R Z6274 u104 104),Z2198,Z2198⟩,⟨Z3386,(R Z7135 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4562 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),(R Z5393 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6590,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3572,(R Z7418 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7501,(R u1 Z9 1)⟩,⟨Z754,Z4642,Z754,Z754⟩,⟨(R Z1654 u128 128),Z5450,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u50 Z2586 50) u58 58),(R Z6686 u104 104),(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z3821,(R (R Z7723 u104 104) u108 108),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R Z4993 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1830,Z5703,Z1830,Z1830⟩,⟨(R u62 Z2781 62),(R (R Z6844 u28 28) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5136 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R Z6082 u104 104),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6957,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4307 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1376,Z5287,Z1376,Z1376⟩,⟨(R Z2320 u61 61),(R Z6382 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3451,Z7216,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7528 u28 28),(R u65 Z26 65)⟩,⟨Z800,Z4703,Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z5490 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z6743 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u102 Z286 102),Z3862,(R (R Z7761 u28 28) u104 104),(R u102 Z286 102)⟩,⟨(R Z994 u28 28),Z5034,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5794 u107 107),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2877 u127 127),Z6867,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4160 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R Z5176 u48 48) u84 84),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z644 93),Z4431,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1430 76),(R Z5325 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6462,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3506,(R Z7288 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7586,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z4922,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1756 102),(R (R Z5618 u48 48) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2666,Z6786,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z310 7),Z3884,(R Z7824 u104 104),(R u7 Z310 7)⟩,⟨Z1072,(R Z5071 u84 84),Z1072,Z1072⟩,⟨Z1914,Z5954,Z1914,Z1914⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4221,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1224 120),Z5214,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2167,(R Z6214 u104 104),Z2167,Z2167⟩,⟨Z3355,(R Z7090 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z683,Z4482,Z683,Z683⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5373 u90 90) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2423 u48 48),(R Z6538 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3534,(R Z7327 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R Z7614 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4950 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1813 u107 107),Z5667,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2729,(R Z6814 u108 108),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5097 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4275 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5251 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,Z6302,Z2210,Z2210⟩,⟨Z3413,(R Z7153 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),Z4575,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R (R Z5401 u48 48) u90 90),Z1584,Z1584⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z6610 u104 104),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3579,(R Z7446 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7506,(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z4654 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,(R Z5466 u48 48),Z1659,Z1659⟩,⟨Z2623,Z6702,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R (R Z7737 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4998,Z969,Z969⟩,⟨Z1834,(R Z5759 u107 107),Z1834,Z1834⟩,⟨Z2838,Z6849,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),(R Z4140 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6098,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z6982 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4322,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1384,(R Z5294 u48 48),Z1384,Z1384⟩,⟨Z2332,Z6398,Z2332,Z2332⟩,⟨Z3456,Z7224,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7541 u104 104),(R u65 Z30 65)⟩,⟨Z804,(R (R Z4905 u84 84) u90 90),Z804,Z804⟩,⟨(R u50 Z1715 50),Z5588,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨Z2652,Z6753,Z2652,Z2652⟩⟩,⟨⟨Z290,Z3868,(R Z7772 u108 108),Z290⟩,⟨(R Z1044 u29 29),Z5049,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1871,(R Z5807 u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6875 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1194,(R Z5193 u90 90),Z1194,Z1194⟩,⟨Z2141,Z6162,Z2141,Z2141⟩,⟨Z3322,(R Z7063 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z654,(R Z4441 u48 48),Z654,Z654⟩,⟨(R u93 Z1476 93),(R Z5344 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2384 126),(R Z6478 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7295,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7591 u28 28),(R u65 Z63 65)⟩,⟨Z859,(R Z4930 u48 48),Z859,Z859⟩,⟨Z1767,(R Z5625 u48 48),Z1767,Z1767⟩,⟨Z2675,Z6795,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),Z3915,Z7830,(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5078 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u102 Z1959 102),Z5970,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4227 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u108 108),Z6230,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨Z690,Z4494,Z690,Z690⟩,⟨(R u126 Z1542 126),(R Z5378 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R (R Z6554 u28 28) u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,(R Z7372 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,Z7632,(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4957 u107 107),Z921,Z921⟩,⟨(R Z1817 u107 107),(R Z5675 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2743 u61 61),(R Z6819 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4094 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,(R Z5117 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z6034,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z6928 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4285 u48 48) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1355,(R Z5268 u107 107),Z1355,Z1355⟩,⟨Z2244,Z6322,Z2244,Z2244⟩,⟨Z3422,(R Z7165 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4594 u48 48) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u127 127),Z5431,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6634 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7517 u104 104),(R u1 Z18 1)⟩,⟨Z788,(R Z4659 u48 48),Z788,Z788⟩,⟨(R u1 Z1672 1),(R (R Z5474 u48 48) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6717,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R (R Z7744 u28 28) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,Z5017,Z976,Z976⟩,⟨Z1838,(R Z5769 u48 48),Z1838,Z1838⟩,⟨(R u63 Z2843 63),Z6856,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4144 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7012 u108 108),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z626,(R Z4342 u48 48),Z626,Z626⟩,⟨Z1388,(R Z5314 u90 90),Z1388,Z1388⟩,⟨(R Z2344 u125 125),Z6422,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7550,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u50 Z1732 50),Z5593,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2658,Z6761,Z2658,Z2658⟩⟩,⟨⟨Z294,Z3876,(R Z7798 u104 104),Z294⟩,⟨Z1050,(R Z5060 u84 84),Z1050,Z1050⟩,⟨(R Z1895 u38 38),(R Z5819 u48 48),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2940 57),(R Z6879 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4183 u84 84),Z440,Z440⟩,⟨(R Z1205 u56 56),(R Z5200 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2149,Z6182,Z2149,Z2149⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z667,Z4451,Z667,Z667⟩,⟨(R u93 Z1484 93),(R Z5350 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6502,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3522,Z7307,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7595 u28 28),(R u65 Z67 65)⟩,⟨Z875,(R Z4939 u90 90),Z875,Z875⟩,⟨Z1782,(R Z5633 u48 48),Z1782,Z1782⟩,⟨(R u50 Z2682 50),(R Z6802 u108 108),(R u50 Z2682 50),(R u50 Z2682 50)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4049 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1098 u30 30),(R (R Z5083 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5986,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6898,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5239,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2191,Z6246,Z2191,Z2191⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨Z702,Z4506,Z702,Z702⟩,⟨(R u63 Z1560 63),(R (R Z5385 u90 90) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6570,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3566,(R Z7407 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z160,Z3799,(R (R Z7692 u28 28) u104 104),Z160⟩,⟨Z935,Z4962,Z935,Z935⟩,⟨Z1822,Z5682,Z1822,Z1822⟩,⟨Z2761,(R Z6834 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u118 118),(R Z5122 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z6050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6939,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4293 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1364 u28 28),Z5273,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6350,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3428,(R Z7198 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),(R Z4603 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5436 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u50 Z2567 50),Z6650,(R u50 Z2567 50),(R u50 Z2567 50)⟩,⟨Z3617,(R Z7470 u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7496 u104 104),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z4631,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R Z5445 u107 107),Z1643,Z1643⟩,⟨(R (R u50 Z2582 50) u58 58),(R (R Z6674 u104 104) u108 108),(R (R u50 Z2582 50) u58 58),(R (R u50 Z2582 50) u58 58)⟩⟩,⟨⟨(R Z166 u12 12),Z3808,(R Z7713 u104 104),(R Z166 u12 12)⟩,⟨Z943,Z4986,Z943,Z943⟩,⟨Z1827,(R Z5691 u48 48),Z1827,Z1827⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6841 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4126 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5131 u48 48) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),Z6070,(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6949 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4299 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,(R Z5281 u107 107),Z1372,Z1372⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3446,(R Z7210 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),Z4695,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1695 65),Z5483,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6733,Z2644,Z2644⟩⟩,⟨⟨(R Z270 u38 38),Z3859,(R Z7751 u28 28),(R Z270 u38 38)⟩,⟨Z986,(R Z5027 u107 107),Z986,Z986⟩,⟨Z1854,Z5784,Z1854,Z1854⟩,⟨(R u120 Z2857 120),(R Z6864 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4154 u84 84) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z5170 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6134,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7048 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z637 93),Z4364,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1393,(R (R Z5320 u48 48) u90 90),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6446,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,Z7275,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R Z7578 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4917 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1749 102),Z5612,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2663,Z6772,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R Z7810 u104 104),(R u7 Z306 7)⟩,⟨(R u93 Z1060 93),(R (R Z5066 u48 48) u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1902 102),(R Z5845 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6887,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,Z4205,Z459,Z459⟩,⟨(R u120 Z1217 120),Z5209,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2160 u58 58),Z6202,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3351,(R Z7085 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4464,Z679,Z679⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5358 u90 90),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u63 Z2415 63),Z6522,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3530,Z7318,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3776,(R Z7607 u104 104),Z87⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4945 u48 48) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,(R Z5663 u107 107),Z1794,Z1794⟩,⟨(R u120 Z2709 120),Z6811,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4061,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R (R Z5093 u84 84) u107 107),Z1104,Z1104⟩,⟨(R u7 Z1984 7),Z6006,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6913 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4263 u90 90),Z519,Z519⟩,⟨Z1296,Z5248,Z1296,Z1296⟩,⟨Z2202,(R Z6278 u108 108),Z2202,Z2202⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z4563 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1580 93),(R Z5395 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6594,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3574,(R Z7419 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R Z7502 u28 28),(R u1 Z11 1)⟩,⟨Z758,Z4643,Z758,Z758⟩,⟨(R Z1655 u128 128),Z5452,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2613,(R Z6690 u108 108),Z2613,Z2613⟩⟩,⟨⟨Z194,Z3823,(R Z7733 u28 28),Z194⟩,⟨(R Z966 u84 84),Z4994,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,(R (R Z5754 u48 48) u107 107),Z1831,Z1831⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z6845 u28 28),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4132 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6086 u108 108),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3121 u108 108),(R Z6961 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4308 u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1377,Z5288,Z1377,Z1377⟩,⟨(R Z2321 u61 61),(R Z6386 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,(R Z7217 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R Z7529 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z4704,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),(R Z5492 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6744 u108 108),Z2648,Z2648⟩⟩,⟨⟨Z287,Z3863,(R (R Z7763 u28 28) u108 108),Z287⟩,⟨(R Z995 u28 28),(R Z5037 u48 48),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1867 u104 104),(R (R Z5797 u48 48) u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2911 120),Z6868,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4162 u48 48) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1183,(R Z5183 u84 84),Z1183,Z1183⟩,⟨(R Z2131 u107 107),(R Z6150 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z647,Z4432,Z647,Z647⟩,⟨(R u76 Z1439 76),(R Z5340 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z6466,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3509,Z7290,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u114 114),(R Z5620 u107 107),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u50 Z2668 50),(R Z6788 u104 104),(R u50 Z2668 50),(R u50 Z2668 50)⟩⟩,⟨⟨(R u7 Z312 7),Z3885,(R Z7825 u104 104),(R u7 Z312 7)⟩,⟨Z1076,(R (R Z5073 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1923,Z5958,Z1923,Z1923⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4223,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1228 120),(R Z5215 u48 48),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,(R Z6218 u108 108),Z2171,Z2171⟩,⟨Z3357,(R Z7091 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z685,(R Z4486 u48 48),Z685,Z685⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5374 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2429,(R Z6542 u28 28),Z2429,Z2429⟩,⟨Z3545,Z7332,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R (R Z7623 u104 104) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z4953,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨Z2735,Z6816,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4088 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,(R Z5098 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6022,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6922 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z531,(R (R Z4278 u90 90) u107 107),Z531,Z531⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5253,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z6310 u28 28),Z2212,Z2212⟩,⟨Z3415,(R Z7154 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,(R Z5408 u90 90),Z1585,Z1585⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z6614 u108 108),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,⟨Z3609,(R (R Z7448 u28 28) u104 104),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z4655 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1663 1),Z5468,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z6713,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R Z7738 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z971,Z5000,Z971,Z971⟩,⟨Z1835,(R Z5761 u48 48),Z1835,Z1835⟩,⟨(R u63 Z2839 63),(R Z6851 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4141 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5153 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z6985,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,Z4331,Z621,Z621⟩,⟨Z1385,(R Z5296 u48 48),Z1385,Z1385⟩,⟨Z2334,Z6402,Z2334,Z2334⟩,⟨Z3458,(R Z7244 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7547 u104 104),(R u65 Z31 65)⟩,⟨Z808,(R Z4906 u84 84),Z808,Z808⟩,⟨(R u50 Z1720 50),(R Z5589 u107 107),(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2655,Z6757,Z2655,Z2655⟩⟩,⟨⟨(R u102 Z291 102),Z3873,(R Z7777 u104 104),(R u102 Z291 102)⟩,⟨Z1046,Z5052,Z1046,Z1046⟩,⟨Z1885,(R Z5809 u107 107),Z1885,Z1885⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6876 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R Z5195 u90 90),Z1196,Z1196⟩,⟨Z2143,Z6166,Z2143,Z2143⟩,⟨Z3323,(R Z7064 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4442 u48 48),Z657,Z657⟩,⟨(R u93 Z1478 93),(R (R Z5345 u48 48) u90 90),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u126 Z2386 126),Z6486,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7297 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R (R Z7592 u28 28) u104 104),(R u65 Z64 65)⟩,⟨Z864,Z4933,Z864,Z864⟩,⟨Z1771,Z5627,Z1771,Z1771⟩,⟨Z2676,(R Z6796 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z317 7),Z3927,(R (R Z7843 u104 104) u108 108),(R u7 Z317 7)⟩,⟨Z1088,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1088,Z1088⟩,⟨(R u102 Z1968 102),Z5974,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4235,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),Z5235,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2186 u108 108),Z6234,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,(R Z7102 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z692,Z4495,Z692,Z692⟩,⟨(R u126 Z1546 126),(R Z5380 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6558 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3551,(R Z7401 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R Z7633 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z4958,Z924,Z924⟩,⟨Z1818,(R Z5676 u107 107),Z1818,Z1818⟩,⟨(R Z2744 u61 61),Z6822,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z334,(R Z4095 u48 48),Z334,Z334⟩,⟨Z1119,(R (R Z5118 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1997 7),Z6038,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6932,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4286 u48 48) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨Z2245,(R Z6330 u104 104),Z2245,Z2245⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4595 u48 48) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6638 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7463 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7518 u108 108),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),(R Z4665 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1674 1),(R Z5476 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2637,Z6724,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R Z7745 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z977,Z5019,Z977,Z977⟩,⟨Z1841,(R Z5770 u48 48),Z1841,Z1841⟩,⟨(R Z2848 u56 56),(R Z6858 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),Z6118,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 Z3228 63),(R Z7017 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4343 u48 48),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1389,(R Z5315 u90 90),Z1389,Z1389⟩,⟨(R Z2345 u125 125),Z6426,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,Z7262,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R (R Z7557 u104 104) u108 108),Z35⟩,⟨(R u1 Z819 1),(R (R Z4912 u84 84) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1734 u38 38),Z5594,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2659,Z6762,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),Z3877,(R Z7799 u108 108),(R u7 Z302 7)⟩,⟨(R u93 Z1051 93),(R Z5061 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1897,(R Z5821 u48 48),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6880 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R Z4184 u84 84),Z446,Z446⟩,⟨(R Z1206 u56 56),(R (R Z5201 u48 48) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨Z3333,Z7075,Z3333,Z3333⟩⟩,⟨⟨(R Z673 u30 30),Z4452,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1487 93),(R Z5353 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,(R Z7310 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R u50 Z877 50),(R Z4940 u90 90),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1787,(R Z5634 u48 48),Z1787,Z1787⟩,⟨(R Z2691 u56 56),Z6804,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4050 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1100 u30 30),(R (R Z5084 u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5990 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6899,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4247,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5240 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2193,(R Z6254 u28 28),Z2193,Z2193⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨Z703,(R Z4554 u107 107),Z703,Z703⟩,⟨(R u63 Z1563 63),(R (R Z5386 u90 90) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2484,Z6574,Z2484,Z2484⟩,⟨Z3568,Z7409,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,(R (R Z7693 u28 28) u108 108),(R Z162 u12 12)⟩,⟨Z938,Z4964,Z938,Z938⟩,⟨Z1823,Z5683,Z1823,Z1823⟩,⟨Z2764,(R Z6835 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z338 7),Z4115,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R Z5123 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),Z6054,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6941 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z583 76),(R Z4295 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),Z5275,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6354,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3430,Z7202,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),(R Z4614 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u50 Z2573 50),(R Z6654 u104 104),(R u50 Z2573 50),(R u50 Z2573 50)⟩,⟨Z3619,(R (R Z7479 u104 104) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7497 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4632,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R Z5447 u48 48),Z1646,Z1646⟩,⟨(R (R u50 Z2584 50) u58 58),(R Z6678 u104 104),(R (R u50 Z2584 50) u58 58),(R (R u50 Z2584 50) u58 58)⟩⟩,⟨⟨(R u76 Z182 76),Z3809,(R Z7714 u108 108),(R u76 Z182 76)⟩,⟨Z958,Z4989,Z958,Z958⟩,⟨Z1828,Z5698,Z1828,Z1828⟩,⟨(R Z2771 u125 125),(R Z6842 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4127 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5133 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6074,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3106,Z6952,Z3106,Z3106⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4300 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1373,(R Z5283 u107 107),Z1373,Z1373⟩,⟨(R Z2316 u61 61),Z6374,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3447,(R Z7211 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7526 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z798,Z4696,Z798,Z798⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6734,Z2645,Z2645⟩⟩,⟨⟨(R Z271 u38 38),Z3860,(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z271 u38 38)⟩,⟨Z989,(R Z5029 u48 48),Z989,Z989⟩,⟨Z1860,(R (R Z5789 u48 48) u107 107),Z1860,Z1860⟩,⟨(R u120 Z2858 120),(R Z6865 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4156 u84 84) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5173 u48 48) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7049 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z638,Z4422,Z638,Z638⟩,⟨(R u76 Z1426 76),(R Z5322 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2358 62),Z6450,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3503,Z7276,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7581,(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),Z5613,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2664,(R Z6774 u104 104),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R Z7813 u108 108),(R u7 Z308 7)⟩,⟨(R u93 Z1064 93),(R Z5068 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1903 102),(R Z5848 u48 48),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),Z6888,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z460,Z4208,Z460,Z460⟩,⟨Z1222,Z5210,Z1222,Z1222⟩,⟨(R Z2161 u58 58),Z6206,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4478 u107 107),Z680,Z680⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5359 u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u63 Z2417 63),Z6526,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3531,Z7320,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3778,(R Z7608 u108 108),Z88⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4947 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1797,Z5664,Z1797,Z1797⟩,⟨(R (R Z2716 u84 84) u114 114),Z6812,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4063,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5094 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z6010 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4264 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6294,Z2204,Z2204⟩,⟨Z3390,(R Z7147 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R Z4564 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1581 93),(R (R Z5398 u48 48) u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6602,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3575,Z7437,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7503,(R u1 Z12 1)⟩,⟨Z761,Z4644,Z761,Z761⟩,⟨(R Z1656 u128 128),(R Z5464 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2619,(R Z6694 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R Z7734 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z967 u84 84),(R Z4995 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1832,(R Z5756 u107 107),Z1832,Z1832⟩,⟨Z2825,(R Z6846 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4138 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5149 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6090,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z6966 u104 104),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4318,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1378,Z5290,Z1378,Z1378⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨Z3454,Z7218,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7530 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z4715,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),Z5499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6750,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z288 102),Z3864,Z7769,(R u102 Z288 102)⟩,⟨(R Z996 u28 28),(R Z5038 u48 48),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5798 u48 48) u107 107),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6870 u108 108),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4163 u48 48) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1187,(R Z5185 u84 84),Z1187,Z1187⟩,⟨Z2136,(R Z6154 u108 108),Z2136,Z2136⟩,⟨Z3319,Z7061,Z3319,Z3319⟩⟩,⟨⟨Z652,(R Z4434 u107 107),Z652,Z652⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6470,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3510,Z7293,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z7589 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5621 u107 107),Z1765,Z1765⟩,⟨(R u50 Z2669 50),(R Z6789 u108 108),(R u50 Z2669 50),(R u50 Z2669 50)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R Z7827 u108 108),(R u7 Z314 7)⟩,⟨Z1077,(R (R Z5075 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u102 Z1955 102),Z5962,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,(R Z4225 u48 48),Z473,Z473⟩,⟨(R Z1229 u84 84),Z5217,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩,⟨⟨Z686,(R Z4488 u48 48),Z686,Z686⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5375 u48 48) u90 90),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2431,(R Z6546 u28 28),Z2431,Z2431⟩,⟨Z3546,(R Z7333 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R Z7624 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4954,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1815 u107 107),Z5670,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2740 u61 61),Z6817,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,(R Z5100 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z6026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6925,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4280 u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨Z2213,Z6314,Z2213,Z2213⟩,⟨Z3417,(R (R Z7163 u104 104) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),Z4583,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),(R Z5410 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2518 57),Z6622,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z7449 u28 28) u108 108),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,Z7513,(R u1 Z16 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z4656 u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),Z5469,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6715,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R Z7741 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,(R Z5014 u48 48),Z973,Z973⟩,⟨Z1836,Z5764,Z1836,Z1836⟩,⟨(R u63 Z2840 63),(R Z6852 u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4142 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z6106,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3206 126),(R Z6987 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z624 u29 29),(R Z4334 u107 107),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1386,Z5305,Z1386,Z1386⟩,⟨Z2336,Z6406,Z2336,Z2336⟩,⟨Z3469,Z7246,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7548 u108 108),(R u65 Z32 65)⟩,⟨Z811,(R Z4908 u84 84),Z811,Z811⟩,⟨(R u50 Z1726 50),Z5590,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2656,(R Z6759 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u102 Z292 102),Z3874,(R Z7778 u108 108),(R u102 Z292 102)⟩,⟨(R Z1047 u29 29),(R (R Z5057 u84 84) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1893 u38 38),(R Z5812 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6877 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1199,(R Z5196 u90 90),Z1199,Z1199⟩,⟨Z2145,Z6174,Z2145,Z2145⟩,⟨Z3324,Z7068,Z3324,Z3324⟩⟩,⟨⟨Z663,(R Z4443 u48 48),Z663,Z663⟩,⟨(R u93 Z1479 93),(R Z5347 u90 90),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6490,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3519,Z7300,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R (R Z7593 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u50 Z868 50),Z4935,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1773,Z5628,Z1773,Z1773⟩,⟨(R u50 Z2680 50),Z6799,(R u50 Z2680 50),(R u50 Z2680 50)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3947 u48 48),(R (R Z7844 u104 104) u108 108),(R u71 Z318 71)⟩,⟨Z1095,(R (R Z5080 u84 84) u90 90),Z1095,Z1095⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5978,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R Z6896 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4236,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1245 57),Z5237,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z6238,Z2187,Z2187⟩,⟨Z3376,(R Z7103 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z695,Z4496,Z695,Z695⟩,⟨Z1553,(R (R Z5382 u90 90) u107 107),Z1553,Z1553⟩,⟨(R Z2451 u127 127),(R Z6562 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3563,Z7404,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R Z7690 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,(R Z4959 u48 48),Z926,Z926⟩,⟨Z1819,(R Z5678 u107 107),Z1819,Z1819⟩,⟨Z2757,(R Z6829 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z4103,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u118 118),(R Z5119 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z6042,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z6933,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4287 u48 48) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1362 u28 28),(R Z5270 u48 48),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2250,(R Z6334 u108 108),Z2250,Z2250⟩,⟨Z3425,Z7195,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4596 u48 48) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5434 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6642,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,(R Z7464 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7520,(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R Z4666 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1689 65),(R Z5477 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,(R Z6726 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z247,Z3841,(R Z7747 u28 28),Z247⟩,⟨Z980,(R (R Z5022 u48 48) u107 107),Z980,Z980⟩,⟨Z1842,(R Z5772 u48 48),Z1842,Z1842⟩,⟨(R u120 Z2852 120),(R Z6859 u108 108),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4151 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6122,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 Z3231 63),(R Z7018 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z629,(R Z4344 u48 48),Z629,Z629⟩,⟨Z1390,(R Z5317 u90 90),Z1390,Z1390⟩,⟨(R Z2346 u125 125),(R Z6430 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3475,(R Z7267 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7558 u104 104),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4913 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z5596,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2660,Z6764,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z303 7),Z3878,(R Z7803 u104 104),(R u7 Z303 7)⟩,⟨(R u93 Z1054 93),(R Z5063 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1898 102),Z5830,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z447,(R Z4191 u90 90),Z447,Z447⟩,⟨(R Z1207 u56 56),(R Z5203 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,Z6190,Z2154,Z2154⟩,⟨Z3337,(R Z7077 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z675 u30 30),Z4455,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1490 93),(R (R Z5354 u90 90) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6510,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3525,Z7313,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7598,(R u65 Z69 65)⟩,⟨(R u50 Z879 50),(R Z4942 u90 90),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨Z1788,(R Z5636 u48 48),Z1788,Z1788⟩,⟨(R u120 Z2697 120),Z6806,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4051 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1101 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5994,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6900,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4248,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),Z5242,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6258,Z2194,Z2194⟩,⟨Z3384,(R Z7123 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z704,(R Z4556 u107 107),Z704,Z704⟩,⟨(R u63 Z1571 63),(R (R Z5388 u90 90) u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6578,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3569,(R Z7413 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3803,(R Z7695 u28 28),(R Z163 u12 12)⟩,⟨Z940,Z4979,Z940,Z940⟩,⟨Z1824,Z5685,Z1824,Z1824⟩,⟨(R (R Z2766 u118 118) u125 125),Z6837,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u118 118),(R Z5128 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6942 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4296 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1366 u28 28),(R Z5277 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6358,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),(R Z4615 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5439,Z1637,Z1637⟩,⟨(R u50 Z2576 50),(R Z6658 u108 108),(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43322 ok43322)
