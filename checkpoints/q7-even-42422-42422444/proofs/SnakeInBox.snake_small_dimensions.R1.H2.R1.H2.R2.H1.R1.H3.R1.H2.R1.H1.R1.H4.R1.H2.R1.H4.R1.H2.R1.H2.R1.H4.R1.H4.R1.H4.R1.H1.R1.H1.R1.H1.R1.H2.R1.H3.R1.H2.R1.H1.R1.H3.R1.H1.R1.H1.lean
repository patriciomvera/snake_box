import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105974) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 828759099197227040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 123151745187851) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 1117009263874179112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608357357961290) (lf 134700107169812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 104465953390654) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 1144016568389681204) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709958095008) (lf 84667764260872) (lf 123709958095008) (lf 123709958095008)) (lf 3473719)) (node (node (lf 14966841503) (lf 11543248940) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1144030862041055286) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 855785093665898508) (lf 15168258218) (lf 15168258218)) (lf 3457381))) (node (node (node (lf 1335429) (lf 14630871130) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 136354743648356) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 9371900864724097204300) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 6494001601647080685604) (lf 1007675) (lf 1007675))) (node (node (lf 647185) (lf 125353386082358) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 954857684640104492) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 1103490771363348516) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 104459510874174) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 900803493190074392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 981896874993221684) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 91265370996744) (lf 15504007331) (lf 15504007331)) (lf 3178821)) (node (node (lf 2617548835) (lf 15301640244) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1116994970222854202) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718439) (lf 7305631310497920057364) (lf 17114718439) (lf 17114718439)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 102258474024971) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 102258474123304) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974708232082422267924) (lf 8486529214475047567450) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902398014) (lf 90165859713060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 1433759) (lf 1433759)) (node (lf 1515672) (lf 1144008871808335916) (lf 1515672) (lf 1515672)) (node (lf 69825498701855) (lf 134701986218032) (lf 69825498701855) (lf 69825498701855)) (lf 3309861)) (node (node (lf 101165808427156) (lf 954846689523925016) (lf 101165808427156) (lf 101165808427156)) (node (lf 15235375299) (lf 1117015860944044084) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 999903577189629960) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 1007715) (lf 882786896194338836) (lf 1007715) (lf 1007715)) (lf 3416479))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 900822184887795752) (lf 3154468903) (lf 3154468903)) (node (lf 135254830104774) (lf 134703462531080) (lf 135254830104774) (lf 135254830104774)) (node (lf 3195139) (lf 891803991053746214) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1026943869403299936) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 102258474139700) (lf 103916399648923) (lf 103916399648923)) (node (lf 9371954918371161129118) (lf 134706147213392) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391789)) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 119852807749686) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 6051198665889813790732) (lf 16711999717) (lf 16711999717)) (lf 3440987)) (node (node (lf 125355869642884) (lf 16643981376) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 1026940568519524416) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 104459510726678) (lf 1728691) (lf 1728691)) (lf 83571943735320)))) (node (node (node (node (lf 548869) (lf 524295) (lf 548869) (lf 548869)) (node (lf 1333091880732508168) (lf 136353669906516) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 9150566955237920948296) (lf 14966972615) (lf 14966972615)) (node (lf 2089207) (lf 891813892027105312) (lf 2089207) (lf 2089207))) (node (node (lf 81000834017446539126980612) (lf 125353654517812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1117012562409111592) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825607806998102042) (lf 134703328296982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 107764488208452) (lf 3326221) (lf 3326221))) (node (node (lf 117108257235091) (lf 126454038577176) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216672815) (lf 119852807749684) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589652128) (lf 87966836064264) (lf 140752589652128) (lf 140752589652128)) (lf 3391803)) (node (node (lf 53330676293649) (lf 123156845821996) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 1035951066443415606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315497005) (lf 101164465717260) (lf 7315497005) (lf 7315497005)) (lf 3408231))) (node (node (node (lf 1597575) (lf 15301640199) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 139654620758136) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 9371927886321861476428) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 828759099465662500) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81605370723245044590002182) (lf 918836583665713163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 1116987273641361452) (lf 12550824083) (lf 12550824083)) (node (lf 6241820749) (lf 1103512761596231716) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 891820484265033796) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346069) (lf 1026904284635496472) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520133) (lf 101166881308680) (lf 59930162520133) (lf 59930162520133)) (lf 3162439)) (node (node (lf 11208532131) (lf 12482723894) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 8265042167208377647162) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 828753600833699860) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 116557292929064) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 119852807651368) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 9372063002007264231514) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310257855) (lf 855785095410728998) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187857) (lf 1117002668079775816) (lf 1187857) (lf 1187857)) (node (lf 16644513944) (lf 8412616112101741101100) (lf 16644513944) (lf 16644513944)) (node (lf 15101321435) (lf 16443179088) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 1269787) (lf 8265042148516679974936) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 1117019159478976564) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 909835981346619400) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260753)) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 954873077803057216) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 909808493958610964) (lf 811059) (lf 811059)) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 9060139060) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 1144016568389681192) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 891806190613872682) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 1144037459715145824) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 119852807667764) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 101165002031112) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 6375612447) (lf 524328) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 139646432968758) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999689) (lf 828743704692031500) (lf 16711999689) (lf 16711999689)) (lf 3244383)) (node (node (lf 56628540137507) (lf 119860189937736) (lf 56628540137507) (lf 56628540137507)) (node (lf 120960038027404) (lf 1144037459110920256) (lf 120960038027404) (lf 120960038027404)) (node (lf 958565) (lf 122052099571734) (lf 958565) (lf 958565)) (lf 981868290710913048)))) (node (node (node (node (lf 548875) (lf 13422362635) (lf 548875) (lf 548875)) (node (lf 10994466657705893576714) (lf 126458467762266) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750395977) (lf 9150593976835685220424) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161204) (lf 855771895499833376) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112711552868493) (lf 102258474139659) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 1117018059967332392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 1103492969715548186) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 111063023091786) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 954846689523728408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650796044462) (lf 136347495432244) (lf 139650796044462) (lf 139650796044462)) (node (lf 6913024035) (lf 891802890870751240) (lf 6913024035) (lf 6913024035)) (lf 3350935)) (node (node (lf 123705863954585) (lf 442420) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777987) (lf 1117019159478976566) (lf 15503777987) (lf 15503777987)) (node (lf 69826438291503) (lf 76971720179724) (lf 69826438291503) (lf 69826438291503)) (lf 3244397))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 94562295316520) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 9372062994310682837068) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 101166076264484) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 1026922976333217803) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703188) (lf 981879282806997036) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305045) (lf 101166210834470) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 122052099637328) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 837753097467379736) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426148) (lf 107764488110088) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293511)) (node (node (lf 11476983971) (lf 14227767350) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 855785094202769428) (lf 1958065) (lf 1958065)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 125351036780551) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 139646432870440) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1098999269653250196) (lf 134703328747588) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153061708849987774) (lf 101166210482214) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 5435957261) (lf 1117004867103031372) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909034) (lf 8265096202707324796972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114603743) (lf 1103490773510832196) (lf 17114603743) (lf 17114603743)) (lf 3457321)) (node (node (lf 85232590957989897410068490) (lf 9150503878454858579992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 954865381221548086) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 111056580591624) (lf 15504007335) (lf 15504007335)) (lf 3490133)) (node (node (lf 88253503491431971867082756) (lf 139650460008506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928820162629) (lf 1144024264971190336) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007267) (lf 87966299193366) (lf 2007267) (lf 2007267)) (lf 3441023))) (node (node (node (lf 1138699) (lf 109960223064116) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 139646432968744) (lf 12819243183) (lf 12819243183)) (node (lf 53332287234073) (lf 134699570298892) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 855780691592855600) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 1144050653854679160) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844155546) (lf 136347495350324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 81369229328392) (lf 53332287299617) (lf 53332287299617)) (lf 3391797)) (node (node (lf 4228112407) (lf 14630469672) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1117002666804314166) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040009) (lf 7453151215494289850380) (lf 2040009) (lf 2040009)) (lf 3408225)) (node (node (lf 88859811120685952352403462) (lf 136352864600136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 7822338331533634011208) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 855768597501820954) (lf 2007269) (lf 2007269)) (lf 1143997877296545816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 126458870415456) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292496) (lf 9150620998433449492552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249018041) (lf 882793493264105504) (lf 17249018041) (lf 17249018041))) (node (node (lf 918828891648401546) (lf 116557292929078) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 94561624293420) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 1103473179177041956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 7305793463174249873470) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 1116976278524985368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019321196232862) (lf 1008916274136809524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369789635) (lf 855775192826560520) (lf 15369789635) (lf 15369789635)) (lf 3506497)) (node (node (lf 123156108132504) (lf 13690830900) (lf 123156108132504) (lf 123156108132504)) (node (lf 48933166964805) (lf 954865381221597242) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958119) (lf 7010456383720266088468) (lf 1958119) (lf 1958119)) (lf 3309935))) (node (node (node (lf 1089541) (lf 3489988619) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 1026915279751708712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076821) (lf 9150611997831264501844) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089087) (lf 882795692287361060) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 918844280247222279) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 9371783753541599313964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 134701315194918) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 10330573015638421438472) (lf 837753097870065688) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 882809985133166600) (lf 15369789637) (lf 15369789637)) (lf 3195211)) (node (node (lf 15235113123) (lf 15435874358) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 8265123232001670463546) (lf 13893214411) (lf 13893214411)) (node (lf 1007735) (lf 101165002588180) (lf 1007735) (lf 1007735)) (lf 3187075))) (node (node (node (lf 73735) (lf 136348502523944) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 123151745204264) (lf 3288719403) (lf 3288719403)) (node (lf 14899888326) (lf 134701314785288) (lf 14899888326) (lf 14899888326)) (node (lf 2105593) (lf 855775194034716710) (lf 2105593) (lf 2105593))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 105016045559987) (lf 9150566939844758159404) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587355) (lf 134703462613062) (lf 17114587355) (lf 17114587355)) (lf 3244331)) (node (node (lf 981871590588432522) (lf 8412724187497681911832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 1116994970222805046) (lf 117111478853827) (lf 117111478853827)) (node (lf 15503777959) (lf 1071978764487606280) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 94569074278532) (lf 14630469696) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947140) (lf 1008922871206674496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023635) (lf 101166210138134) (lf 2023635) (lf 2023635)) (lf 9060024331))) (node (node (node (lf 614411) (lf 119855827861556) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1026932871938015272) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987383320) (lf 1103472078591655956) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211529) (lf 96762929479728) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 12685099180) (lf 1008908577555300404) (lf 12685099180) (lf 12685099180)) (node (lf 12986944727638820388896) (lf 5368889352) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522869)) (node (node (lf 12819112095) (lf 16643981352) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 1144026463994478646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040681643) (lf 8781316788803793485836) (lf 16040681643) (lf 16040681643)) (lf 3309923)) (node (node (lf 126455515504774) (lf 123158993305676) (lf 126455515504774) (lf 126455515504774)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7305649331493499338784) (lf 8121147495) (lf 8121147495)) (lf 11543085067))))) (node (node (node (node (node (lf 90117) (lf 442379) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 9371900862525073948744) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7305703374689027883040) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 125351036878855) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1144030862041055272) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 134700107235348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 1071961177267748926) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956087) (lf 109955995140148) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564941984) (lf 84668301131784) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506487)) (node (node (lf 1318945) (lf 109962706092076) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 1008926169741606966) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857051963562) (lf 882806691430170636) (lf 130857051963562) (lf 130857051963562)) (lf 3506533))) (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 139653278580836) (lf 12550758563) (lf 12550758563)) (node (lf 1745107) (lf 8412697194487219961932) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 828753601907441700) (lf 1007725) (lf 1007725))) (node (node (lf 647175) (lf 125351036895243) (lf 647175) (lf 647175)) (node (lf 3691405347) (lf 981879282806980652) (lf 3691405347) (lf 3691405347)) (node (lf 6241869901) (lf 1103492970386636836) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 999903577189777470) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 954846689523826712) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 1008918473160097844) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 999890383049900040) (lf 1859779) (lf 1859779)) (lf 3195205)) (node (node (lf 2885984291) (lf 15435874356) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 7527172404258653405242) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718415) (lf 720657309608706068) (lf 17114718415) (lf 17114718415)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 9328656424) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 4295393320) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726246480931749908) (lf 9150612001129799385178) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544365527102) (lf 828755801064947750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695903) (lf 1026930675532202056) (lf 1695903) (lf 1695903)) (node (lf 2031801) (lf 7527172396562072010796) (lf 2031801) (lf 2031801)) (node (lf 69825364451407) (lf 134701986283568) (lf 69825364451407) (lf 69825364451407)) (lf 3162407)) (node (node (lf 12349284500) (lf 1116976278525181976) (lf 12349284500) (lf 12349284500)) (node (lf 1613893) (lf 1144037459110920244) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 891820483057057800) (lf 61029808365607) (lf 61029808365607)) (lf 3178833)) (node (node (lf 29140078370853) (lf 112162668904506) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698504387) (lf 9150620990736868098106) (lf 14698504387) (lf 14698504387)) (node (lf 1007699) (lf 882786896731209748) (lf 1007699) (lf 1007699)) (lf 3441021))) (node (node (node (lf 1630343) (lf 981879282806915079) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 954865381221548072) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 16442327048) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 891803991590617126) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 1035951068658057312) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 4295409716) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 666609712007053320) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 2214846491) (lf 426024) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 123151745286198) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023753) (lf 6124985642184786214924) (lf 15504023753) (lf 15504023753)) (lf 3490139)) (node (node (lf 1368103) (lf 17046683712) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1035947767908483136) (lf 121509793800333) (lf 121509793800333)) (node (lf 1108019663920054450) (lf 108857020432406) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 83571943833624)))) (node (node (node (node (lf 286727) (lf 1105984) (lf 286727) (lf 286727)) (node (lf 1333091880732491784) (lf 139652204838996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 9371927884122838220872) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 909828290536620064) (lf 2023655) (lf 2023655))) (node (node (lf 9887797121270128132100) (lf 126452897726516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605713) (lf 1144034160575987752) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610379350219) (lf 134703730999318) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 107764488273988) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235077) (lf 136349643374616) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866543) (lf 123151745286196) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 747687700647411720) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 10625612834976808763408) (lf 125355869110316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490512067) (lf 1117015860944044086) (lf 13490512067) (lf 13490512067)) (node (lf 1639370194458083372) (lf 855760900920426508) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3424615))) (node (node (node (lf 1204363) (lf 15301640203) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 94561490010152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 8412724216084984234060) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 792723699739787300) (lf 2105589) (lf 2105589))) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 102266595197074) (lf 1144008871808237612) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101305051) (lf 1103478676869480486) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 107758045757508) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 1035911484024455192) (lf 18143619768329) (lf 18143619768329)) (node (lf 5570617411) (lf 981901273039798324) (lf 5570617411) (lf 5570617411)) (node (lf 59930162520101) (lf 891809487940616200) (lf 59930162520101) (lf 59930162520101)) (lf 3211591)) (node (node (lf 11476967587) (lf 524342) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095304) (lf 8412616119798322495546) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911023) (lf 7305658332095684329492) (lf 16040911023) (lf 16040911023)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 123151745187880) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364884) (lf 9150612004428334268512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773386943) (lf 882806693175001126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 1144024265575612488) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 9150485875051465343020) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 16443179096) (lf 123710025195727) (lf 123710025195727)) (lf 3309863)) (node (node (lf 50031738740763) (lf 8412616101106624823320) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 1144050653250650164) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238163494748198) (lf 108857020432392) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342673)) (node (node (lf 55528088969221) (lf 125356808634426) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388921869) (lf 1008916274136809536) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 81369766690836) (lf 679987) (lf 679987)) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 3624304651) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 116553870213160) (lf 7449600047) (lf 7449600047)) (node (lf 48933972287513) (lf 1103473177566429196) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 93464394596394) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 123151745204276) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 855765297221763080) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 2080595991) (lf 13422362664) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 954873077803057206) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040037) (lf 7010429357724455305228) (lf 2040037) (lf 2040037)) (lf 3277151)) (node (node (lf 56628540203047) (lf 123158724870216) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 1144039658134208576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958549) (lf 828750302701420570) (lf 958549) (lf 958549)) (lf 1026904286984699928)))) (node (node (node (node (lf 286739) (lf 13422911560) (lf 286739) (lf 286739)) (node (lf 10994520702001000833034) (lf 136354072559706) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 53331750363153) (lf 9371954905720602493000) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988264583256) (lf 855771896036704288) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552835717) (lf 109960223064118) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 1144039658134208552) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 101165808132128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 111063023157322) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 1008889885857480728) (lf 116558232961156) (lf 116558232961156)) (node (lf 139650796044446) (lf 139646432968756) (lf 139650796044446) (lf 139650796044446)) (node (lf 13060754226330580041762) (lf 90165322481672) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3375425)) (node (node (lf 123705863905425) (lf 12482723892) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 1144050653250650166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648378493358686254) (lf 101165002047508) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3162479))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 918828887084204072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 9150566961834990714964) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 101166076330020) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 1116994970222804999) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 1026915279751790636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305037) (lf 1103489671985922086) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 130849266401360) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233365) (lf 83567179120664) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624713411) (lf 1144030862041055284) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 108863999754248) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342663)) (node (node (lf 12013854883) (lf 14630469686) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8265096210403906191418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 882806691967041556) (lf 17248936113) (lf 17248936113)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 125353386082344) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 102258474139688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14967005383) (lf 134700106678280) (lf 14967005383) (lf 14967005383)) (node (lf 17249067257) (lf 101166210547750) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214731785) (lf 1008922873824018516) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909018) (lf 9150539918246993887276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321375) (lf 1103492972534120516) (lf 15101321375) (lf 15101321375)) (lf 3522857)) (node (node (lf 120409073901723) (lf 8265096191712208519192) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 981886979388424246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 5906235400) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 88255274378863047984037892) (lf 13422362688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 981896874993221696) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 87966836064278) (lf 2007251) (lf 2007251)) (lf 3473791))) (node (node (node (lf 106507) (lf 112159246352436) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1144024264971190312) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 134699570364428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 855780692129726512) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 10200875032) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 139646432886836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738600517712) (lf 81369766199304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 6375596055) (lf 15033172008) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1144024264971190326) (lf 125908377182341) (lf 125908377182341)) (node (lf 136354878750920) (lf 666609716033650700) (lf 136354878750920) (lf 136354878750920)) (lf 3440993)) (node (node (lf 95668720124038) (lf 139651399532616) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436465223) (lf 8043699260418551283784) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 891797394520850458) (lf 2007253) (lf 2007253)) (lf 327687)))) (node (node (node (node (lf 1106053) (lf 14228217940) (lf 1106053) (lf 1106053)) (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 9371981927318366765128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 891800692518862880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 918828891447050372) (lf 116553870131211) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 94562295382060) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 1103478676735262756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 882809986475393086) (lf 3227925) (lf 3227925))) (node (node (lf 10256524826167014998022) (lf 7379472332187444281368) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 1117002666804314164) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 882796790993436680) (lf 15369789603) (lf 15369789603)) (lf 3522881)) (node (node (lf 123156108132496) (lf 14227767348) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 1008908577555349562) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089199) (lf 693635712381304852) (lf 2089199) (lf 2089199)) (lf 3342703))) (node (node (node (lf 872488965) (lf 9328558120) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 1116987273641295912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 882795692824231972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 954873081225707592) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 918828887084367916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 1103492970789290026) (lf 53332690034767) (lf 53332690034767)) (lf 3326241)) (node (node (lf 101715631349909) (lf 7379535382582227583000) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 891817184522125320) (lf 15369789605) (lf 15369789605)) (lf 3244363)) (node (node (lf 8338730055520019054755) (lf 16643981366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 9371927876426256826426) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 855765298430066708) (lf 974947) (lf 974947)) (lf 3219847))) (node (node (node (lf 188423) (lf 94561624227851) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 125351036895272) (lf 3288719399) (lf 3288719399)) (node (lf 16510599378) (lf 134701985955848) (lf 16510599378) (lf 16510599378)) (node (lf 17249018081) (lf 855775194571587622) (lf 17249018081) (lf 17249018081))) (node (node (lf 5436088337) (lf 1117009265149542484) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070879) (lf 134703462678598) (lf 14967070879) (lf 14967070879)) (lf 3260715)) (node (node (lf 981886983952621706) (lf 8486511163792654336024) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125907571876035) (lf 1144016568389681206) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 666609712141336588) (lf 131407143297191) (lf 131407143297191)) (lf 3342681)) (node (node (lf 125355869642914) (lf 15033172032) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344827939107644646129676) (lf 1035944469373550656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 855775192826560534) (lf 2023603) (lf 2023603)) (lf 9060139019))) (node (node (node (lf 1155211) (lf 119852807651339) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 1117004865827602472) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1103473178103300116) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 10201071640) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 1026922976333217844) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 5905760264) (lf 123710025212065) (lf 123710025212065)) (lf 3359031)) (node (node (lf 14966595743) (lf 17046683688) (lf 14966595743) (lf 14966595743)) (node (lf 8412670170696942895236) (lf 1008922871206674486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973761226) (lf 828750301761896460) (lf 15973761226) (lf 15973761226)) (lf 3375461)) (node (node (lf 1035923583015338118) (lf 125358016593996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 828753601639006240) (lf 8121147447) (lf 8121147447)) (lf 1105972))))) (node (node (node (node (node (lf 155653) (lf 1138742) (lf 155653) (lf 155653)) (node (lf 1333091880732508196) (lf 125358553464916) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 855785095008075808) (lf 2040055) (lf 2040055))) (node (node (lf 9887652990688889487364) (lf 125353386082356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 1026940568519524392) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357895706) (lf 134701180551190) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 891820490707484740) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956079) (lf 112155286831156) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564941984) (lf 101165807435784) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522871)) (node (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 1026940568519524406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 909828289194442764) (lf 7315693645) (lf 7315693645)) (lf 3539301))) (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 136354877866086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 8486484170782192386124) (lf 14698586323) (lf 14698586323)) (node (lf 958573) (lf 7231871364596804927524) (lf 958573) (lf 958573))) (node (node (lf 385055) (lf 126452897726518) (lf 385055) (lf 385055)) (node (lf 3691405331) (lf 1026915279751774252) (lf 3691405331) (lf 3691405331)) (node (lf 6510321749) (lf 134701180911652) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 999903577189843006) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 981868287690702872) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 1026932871938015284) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 792726996127137800) (lf 1859747) (lf 1859747)) (lf 3227973)) (node (node (lf 6644080675) (lf 16643981364) (lf 6644080675) (lf 6644080675)) (node (lf 44535120437257) (lf 7822320309438543102010) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 720657310145576980) (lf 17114718383) (lf 17114718383)) (lf 3473779))) (node (node (node (lf 2483134469) (lf 109960223064104) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 112155286732840) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 9371972930014716657754) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358887615) (lf 828759099599880230) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 1695919) (lf 1695919)) (node (lf 16644513944) (lf 7822320301741961707564) (lf 16644513944) (lf 16644513944)) (node (lf 12913153249393756454942) (lf 134702926594110) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211559)) (node (node (lf 12349341849) (lf 1143997876692058136) (lf 12349341849) (lf 12349341849)) (node (lf 42336097181763) (lf 1117018059967332404) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 107757508788232) (lf 61029808136231) (lf 61029808136231)) (lf 3211601)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 9371981919621785370682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007667) (lf 891794095449096212) (lf 1007667) (lf 1007667)) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 981879282806915083) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468971) (lf 981886979388424232) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 16442392584) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 91265371340838) (lf 3252619) (lf 3252619))) (node (node (lf 96767761850508) (lf 1117015861950873696) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015911276715) (lf 112155286749236) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690051161) (lf 891789696731021320) (lf 53332690051161) (lf 53332690051161)) (lf 3522861)) (node (node (lf 2214846487) (lf 442408) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 125351036977206) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040039) (lf 6272559594774731063308) (lf 2040039) (lf 2040039)) (lf 3539291)) (node (node (lf 56628003282983) (lf 112163608428616) (lf 56628003282983) (lf 56628003282983)) (node (lf 120960038027460) (lf 1117012562409111616) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 108857557303318) (lf 2007157) (lf 2007157)) (lf 918817895927611416)))) (node (node (node (node (lf 155659) (lf 524299) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8412724213885960978504) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 101165807829024) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743109) (lf 136348502523956) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416572945) (lf 1117015860944044072) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610379350171) (lf 16442392598) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 108863999836230) (lf 3211535) (lf 3211535))) (node (node (lf 83572884127876) (lf 139648178307096) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866527) (lf 125351036977204) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913040483) (lf 101166075904008) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 10625756950164884619280) (lf 136350985551916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893181639) (lf 1144037459110920246) (lf 13893181639) (lf 13893181639)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999)) (lf 3457383))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 94561624227880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 9150593979034708475980) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 792723700276658212) (lf 2105565) (lf 2105565))) (node (node (lf 1187975) (lf 1008908577555300359) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 837764092583657516) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853205) (lf 101166210785318) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 108857557385286) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 1116976278525083672) (lf 48930482233367) (lf 48930482233367)) (node (lf 6644392003) (lf 1008922871206674484) (lf 6644392003) (lf 6644392003)) (node (lf 59930162274341) (lf 96762929217544) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 12013838499) (lf 13422362678) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 9150485882748046737466) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 828755799856988180) (lf 17114718415) (lf 17114718415)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 119852807553035) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 125351036878888) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 9150621011627589025888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061708850118878) (lf 891813892429758502) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214731789) (lf 1026932871938015243) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 8043699245025388494892) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202833862875) (lf 134706147819630) (lf 140202833862875) (lf 140202833862875)) (lf 3408169)) (node (node (lf 10404224882845061103626) (lf 8486403077401597247512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55530505183301) (lf 102258876825654) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012120989734) (lf 108857557303304) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375445)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710789) (lf 1026930672914726976) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 101165807435798) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 102258474123275) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 123151745286184) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 134702523580428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 855785096081817648) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 1144039658134208523) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844221098) (lf 125351036895284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 882786895388639240) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 4228112411) (lf 13690830888) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1008916274136809526) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876169) (lf 7231790286609372577804) (lf 1876169) (lf 1876169)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 125357748158536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960037978252) (lf 1117019159478976576) (lf 120960037978252) (lf 120960037978252)) (node (lf 958517) (lf 828753601236353050) (lf 958517) (lf 958517)) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 139652607492186) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 101553310987325458780586000) (lf 8486529204579442917448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307144792) (lf 8191210140623480274976) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 774698310208405636) (lf 112159246352438) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 1117019159478976552) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867210) (lf 1103489671583268896) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 12348751952) (lf 3326223) (lf 3326223))) (node (node (lf 116558434312324) (lf 1026904284635398168) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019321196232862) (lf 918844280247222324) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504023779) (lf 90165859352584) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 88521290481808) (lf 524340) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 900822184887844922) (lf 1646665) (lf 1646665)) (node (lf 1648386740299874350) (lf 855765297221779476) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3244399))) (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 954857684640038952) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 9371927890719907987540) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 855774094523088932) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 116557292929088) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 1144008871808253996) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1103492970520854566) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 48929945329673) (lf 1116976278525100056) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161584323) (lf 1008926169741606964) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 12348686344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457353)) (node (node (lf 15235080355) (lf 15033172022) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 9150539925943575281722) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105521) (lf 891813891221798932) (lf 2105521) (lf 2105521)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 126452897726504) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 4295409704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16577716423) (lf 16441851912) (lf 16577716423) (lf 16577716423)) (node (lf 2105599) (lf 999900283486847014) (lf 2105599) (lf 2105599))) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957843482) (lf 8412697176895033917484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862863) (lf 134703328395332) (lf 140202833862863) (lf 140202833862863)) (lf 3162411)) (node (node (lf 120409073868947) (lf 8486457120597125791768) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 1008908577555300406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 122052099637256) (lf 16040911015) (lf 16040911015)) (lf 3178841)) (node (node (lf 125905692565667) (lf 13690830912) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140365) (lf 1117004865827602496) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007219) (lf 999887084514967574) (lf 2007219) (lf 2007219)) (lf 3506559))) (node (node (node (lf 221195) (lf 116557292929076) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 954875276826345512) (lf 11745452199) (lf 11745452199)) (node (lf 66526426767385) (lf 1103512759985618956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3383707) (lf 891809488611885104) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 10200973336) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 102258876825652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 12348211208) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473717)) (node (node (lf 6375858207) (lf 15301640232) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 954875276826345526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040878283) (lf 666609716570521612) (lf 16040878283) (lf 16040878283)) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 116561923440716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 8412634141893413404744) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 84668301574170) (lf 2023543) (lf 2023543)) (lf 1105960)))) (node (node (node (node (lf 1138821) (lf 14630469639) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 139653010145376) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632368042000) (lf 9372062992111659581512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1040507) (lf 891800693055733792) (lf 1040507) (lf 1040507))) (node (node (lf 139271) (lf 119856096297014) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 900814488306352172) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 134702523777060) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 891817185193279550) (lf 3162391) (lf 3162391))) (node (node (lf 10256632912558071889926) (lf 7822194189957278826520) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926223028272) (lf 1144024264971190324) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 891803990382395400) (lf 1892579) (lf 1892579)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 14630469684) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852103) (lf 1026922976333267002) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958095) (lf 6051252713483388846100) (lf 1958095) (lf 1958095)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 9060139048) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 1144008871808172072) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 9150593986731289870426) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902529118) (lf 891802891542118436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 981894678989979720) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 981879282807078956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1103489672657010736) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 101165808427156) (lf 7822257240352062128152) (lf 101165808427156) (lf 101165808427156)) (node (lf 15235342531) (lf 1144034160575987764) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 104458973855752) (lf 15369543845) (lf 15369543845)) (lf 3293515)) (node (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 9150593969139103825978) (lf 13758980291) (lf 13758980291)) (node (lf 974931) (lf 855765298966937620) (lf 974931) (lf 974931)) (lf 3375485))) (node (node (node (lf 319495) (lf 837764092583575563) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 139646432886824) (lf 4228259887) (lf 4228259887)) (node (lf 16510501062) (lf 16443179016) (lf 16510501062) (lf 16510501062)) (node (lf 2105569) (lf 7305793449980110340134) (lf 2105569) (lf 2105569))) (node (node (lf 5436219409) (lf 1144030862645379156) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 9150611975841031946284) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587343) (lf 134703731114058) (lf 17114587343) (lf 17114587343)) (lf 3309867)) (node (node (lf 981886983751221386) (lf 9150593950447406153752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747289283) (lf 109955995140150) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 15301640256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 1117009263874179136) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 104465953177622) (lf 1859795) (lf 1859795)) (lf 126452897726475))) (node (node (node (lf 1269899) (lf 123151745187847) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1144026463994478632) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905947) (lf 1103478675661520916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681))) (node (node (lf 945853788618653843) (lf 109961363914776) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 35738356244535) (lf 1035930175722176564) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490593) (lf 122052099096584) (lf 141302345490593) (lf 141302345490593)) (lf 3408183)) (node (node (lf 12819095707) (lf 11543150636) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1035944469373550646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15973761194) (lf 7305631306099873546252) (lf 15973761194) (lf 15973761194)) (lf 3391845)) (node (node (lf 26940786663461) (lf 136353133035596) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7305658338692754096160) (lf 8523800679) (lf 8523800679)) (lf 425995))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 286725) (lf 286725)) (node (lf 1333088032240467976) (lf 126458065109076) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714443) (lf 8412697192288196706376) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 882806692772347936) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887797105876965343236) (lf 125351036878859) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622121) (lf 1035947767908483112) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584816600607743361050) (lf 134701985955862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 909834889216999492) (lf 3244301) (lf 3244301))) (node (node (lf 10182981044251920580612) (lf 125354526933016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 116553870213172) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589668512) (lf 891800691847462920) (lf 140752589668512) (lf 140752589668512)) (lf 3359035)) (node (node (lf 53330676293657) (lf 119858310889516) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 1035947767908483126) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693613) (lf 101164465651724) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 1335431) (lf 15033171979) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 9150566957436944203852) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 747687704002871332) (lf 893021) (lf 893021))) (node (node (lf 647199) (lf 136348502523958) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 1035922479140732972) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 134701180977188) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 891820483728162884) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 1008889885857579032) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 1035940071326974004) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 891806189405683720) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 2886000675) (lf 17046683700) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 8043681238323460374586) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114718439) (lf 828752501322055700) (lf 17114718439) (lf 17114718439)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 112155286634507) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 116553870114856) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 9371981937213971415130) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310388959) (lf 792724799788285990) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644513944) (lf 8265042159511796252716) (lf 16644513944) (lf 16644513944)) (node (lf 12913288357932668928030) (lf 134703463465030) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227943)) (node (node (lf 101165808427156) (lf 7822320290746845429784) (lf 101165808427156) (lf 101165808427156)) (node (lf 46734143692867) (lf 1144039658134208564) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 107758045659144) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369)) (node (node (lf 29139809902597) (lf 119859250413626) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 9372062984415078187066) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 891794095985967124) (lf 811091) (lf 811091)) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 1026915279751708683) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 1116994970222805032) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 1103463281961631756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 101166478983210) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1117015862219309152) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 116553870131252) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051105) (lf 76971719622664) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342661) (lf 136347495432246) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892553) (lf 6493920523659648335884) (lf 1892553) (lf 1892553)) (lf 3162463)) (node (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713499443340) (lf 1117015860944044096) (lf 112713499443340) (lf 112713499443340)) (node (lf 991349) (lf 5906235414) (lf 991349) (lf 991349)) (lf 954846692946640920)))) (node (node (node (node (lf 286731) (lf 13422878792) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 125358956118106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 8486511190180933402696) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264583256) (lf 101165807894560) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112709673787525) (lf 136348770959412) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 1144037459110920232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066955) (lf 1103472078994309146) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 108863999901766) (lf 3244303) (lf 3244303))) (node (node (lf 116558434312338) (lf 900803493189976088) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015844126878) (lf 126450682822708) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913024067) (lf 882795691481792520) (lf 6913024067) (lf 6913024067)) (lf 3522875)) (node (node (lf 87046201075363972919787536) (lf 139649520484396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503794375) (lf 1144039658134208566) (lf 15503794375) (lf 15503794375)) (node (lf 69826438291535) (lf 891789697939456012) (lf 69826438291535) (lf 69826438291535)) (lf 3539303))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 837764092583575592) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 9150611993433217990732) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 855785095276511268) (lf 2105533) (lf 2105533))) (node (node (lf 1302673) (lf 1008908577555300363) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 94562295398444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 134702523793446) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 999907975236354118) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 1143997876691959832) (lf 48929945346057) (lf 48929945346057)) (node (lf 97322144410151951708749891) (lf 1035944469373550644) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604257418382426180) (lf 104465953177608) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260743)) (node (node (lf 15235063971) (lf 13690830902) (lf 15235063971) (lf 15235063971)) (node (lf 13490503876) (lf 9371846811632964010042) (lf 13490503876) (lf 13490503876)) (node (lf 2105583) (lf 828759098391920660) (lf 2105583) (lf 2105583)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 136347495333928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002017000365523092) (lf 9372063005305799114848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708850118846) (lf 909828290939273254) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3288473613) (lf 1117004866834595916) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 1103492972131467326) (lf 15101321423) (lf 15101321423)) (lf 3424553)) (node (node (lf 10404368998033136959498) (lf 9371846792941266337816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 900822184887795766) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 999907975236206600) (lf 15504007367) (lf 15504007367)) (lf 3391829)) (node (node (lf 55528894275589) (lf 136351925076026) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 1117002666804314176) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 891800691847462934) (lf 2023669) (lf 2023669)) (lf 3408255))) (node (node (node (lf 79791760605869320014209030) (lf 9328656436) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702695) (lf 125351036977192) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 1103490769752735756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 101166881636400) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 126450682740788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555800609) (lf 891794094777597960) (lf 53332555800609) (lf 53332555800609)) (lf 3375413)) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1026930672914726966) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711983305) (lf 7305577262904345001996) (lf 16711983305) (lf 16711983305)) (lf 3342687)) (node (node (lf 88859811084653856798556166) (lf 126457259802696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1144050653250650176) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 101165405241370) (lf 2040053) (lf 2040053)) (lf 1116976279532273688)))) (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 125359358771296) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396576851988690042896) (lf 9150611991234194735176) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130745) (lf 7305793446681575456800) (lf 16712130745) (lf 16712130745))) (node (node (lf 918813498284261508) (lf 112155286749195) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457409680) (lf 1144050653250650152) (lf 97318457409680) (lf 97318457409680)) (node (lf 999920078253867162) (lf 1103490771094913056) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 130854232637520) (lf 3178773) (lf 3178773))) (node (node (lf 30238650343447) (lf 1035911484024356888) (lf 30238650343447) (lf 30238650343447)) (node (lf 139650795946142) (lf 954873077803057204) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876195) (lf 101166210138120) (lf 1876195) (lf 1876195)) (lf 3440961)) (node (node (lf 1008894837821472912) (lf 13422362676) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453701) (lf 918836583665762362) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538181550126) (lf 81369766215700) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 17046683659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 981879282806915112) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972369429) (lf 9371954912317672259668) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753864720572) (lf 7305793448880598712356) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1433739) (lf 125353654517824) (lf 1433739) (lf 1433739)) (node (lf 11437260579116744491030) (lf 837764092986343468) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008927827197329612) (lf 134701315129382) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3244321)) (node (node (lf 48930482233353) (lf 1143997876691976216) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 1026940568519524404) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382180388) (lf 12348751880) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3162443)) (node (node (lf 12013887651) (lf 15301640246) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 9371900854828492554298) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181819056) (lf 101165002522644) (lf 17181819056) (lf 17181819056)) (lf 3539321))) (node (node (node (lf 1105927) (lf 126453166161960) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 119852807667752) (lf 1433647) (lf 1433647)) (node (lf 135254830104774) (lf 134701180551176) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249067233) (lf 1071957877524906022) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 5435957257) (lf 5435957257)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 134703328460868) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 837756402512576650) (lf 9371900836136794882072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342723) (lf 1026922976333217846) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577781959) (lf 130849266401288) (lf 16577781959) (lf 16577781959)) (lf 3227993)) (node (node (lf 125905692565637) (lf 14227767360) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162573) (lf 1144026463994478656) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023651) (lf 792723697592205334) (lf 2023651) (lf 2023651)) (lf 3539327))) (node (node (node (lf 352267) (lf 116553870114827) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 981896874993221672) (lf 12819226795) (lf 12819226795)) (node (lf 12691792317210304249880) (lf 134700106694676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 891809489148756016) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 10200989720) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 900822184887795764) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738332016672) (lf 108856348950536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506485)) (node (node (lf 10805829787) (lf 15435874344) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 1117004865827602486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040878251) (lf 8191020978444014092300) (lf 16040878251) (lf 16040878251)) (lf 3514795)) (node (node (lf 126455045701766) (lf 119860458373196) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449747535) (lf 9150503904843137646664) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079)) (lf 327691)))) (node (node (node (node (lf 1204357) (lf 14630469643) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 126459138850916) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 87966836457504) (lf 1007707) (lf 1007707))) (node (node (lf 253969) (lf 123154362794038) (lf 253969) (lf 253969)) (node (lf 3557187603) (lf 918828887084269612) (lf 3557187603) (lf 3557187603)) (node (lf 6510321755) (lf 1103489671851704356) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 891817185730150462) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856673923078) (lf 837753097467363352) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 175926223028256) (lf 954875276826345524) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 91264834125832) (lf 15504007363) (lf 15504007363)) (lf 3457347)) (node (node (lf 123156108083344) (lf 15033172020) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535120453641) (lf 1035930175722225722) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958063) (lf 828750302298767380) (lf 1958063) (lf 1958063)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 3624206347) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 3624304680) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 9371954915616207143002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529086) (lf 891802892078989348) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 1008916276754251848) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503480342) (lf 1026915279751872556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 1103492971191943216) (lf 69825498701903) (lf 69825498701903)) (lf 3227941)) (node (node (lf 10738671764) (lf 9371783742546483036184) (lf 10738671764) (lf 10738671764)) (node (lf 14161633475) (lf 1035951066443415604) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 104459510726664) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391821)) (node (node (lf 29139809902627) (lf 12482773050) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698520779) (lf 9371954898024021098554) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 7453367392674450538516) (lf 974899) (lf 974899)) (lf 3391869))) (node (node (node (lf 581639) (lf 900814492534374444) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 102258876825640) (lf 7449485359) (lf 7449485359)) (node (lf 16510599366) (lf 134703328296968) (lf 16510599366) (lf 16510599366)) (node (lf 3187075) (lf 882796791798988838) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 1026940568519524363) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 9371972904725949218860) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114587295) (lf 16442392656) (lf 17114587295) (lf 17114587295)) (lf 3326251)) (node (node (lf 8043618172539877081226) (lf 9372062965723380514840) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 116553870213174) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 5903624713299868942348) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 125355399856260) (lf 15435874368) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1144030862041055296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 12348751894) (lf 1859763) (lf 1859763)) (lf 10201653272))) (node (node (node (lf 1400971) (lf 123154362794036) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1008922871206674472) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1103489670777962516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 104465953325118) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 1116994970222805044) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589668572) (lf 891797393312530440) (lf 140752589668572) (lf 140752589668572)) (lf 3424567)) (node (node (lf 14966579355) (lf 11543167020) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 1117009263874179126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15973564586) (lf 828753600296828940) (lf 15973564586) (lf 15973564586)) (lf 3424613)) (node (node (lf 22542605918217) (lf 139651667968076) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 8486457146985404858440) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 747685504442744864) (lf 8523800631) (lf 8523800631)) (lf 442375))))))
set_option maxRecDepth 524288 in
private def p28979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1122227c5f3089d186e2f7861a9d7f01f475f415980fa05620abc07d02ad057603e815c83f701840fd418b831601a27f5c523006d1b8e37a879d0dc53dfe06a8f7e9fd307f41474fad82da017415a8fac9fcf138436dc42b09351ac636d86b08d571ee43554fe58ae20b0a7f1c17b09fd3f86030855503e91a461c7845c815302a434887970ed613127efc69101513f764d48303137d1cb603b86648d1f02a434787a90e5a3f1a7edc7290ced19ae02c80790cd63f227ecc72b0e731eec39c4fd780fe09b40634fd5852a031a7e9c06104de031a7e8c3a508293e1e7c3818e9f9b05b403a8fcc9f9f037c28446cb856a1b2a7e6c0ef056a1992349c03b0111165e05486930eda1e642cb4fc987e201641948fc89f9701647e4c39f07093f167e280a89f8f01641cf83869e9f3d3c0544fc58d1e19ec03646958d2a02a208dc0590256046a76cc4ed1db13f0e33d87468d171a2c0544fc1844e0a3a0f0c1e103dd1e863e087a10b99294e17f8a529f7f0bfc4de4fbd80b207fc01f80689f7719ec3754f758256034c100825b0d953d5e276841a8d9701647ba876d0d9607b400980071ead3dd602c867f0d4a3dd27afc0a91ebe063a7dcc227052d3ede35086ae9ec700640548f630cc11b763b686dc8e4b1ea43924fb583560942399c7110e651a3634680a89db302a420d8ed90d153ece7cf832083173e1c0c54fb180b2032c042806b1f5f19ec3434fad81de04627a1c0611e85083e03b820e9f2f179c7cb4fab85120c827d4c2ff06393e9e20784f29f4b1f3c384c7c10e113e8e35086b68db71e5c36d4fa18e961c443444f9f8f5e1c5a7cec6111f3718a43d687c10f7d3e6637a86d18f3a1b42309c5e7084211b425086128ce319c43a84f4384de3d0a782cf0509e93e5e2fb86109f2b1f3c3afc7c10ebd3e4e25c845a8f5f1ec43d74f918d2602a23a7c7c10e9d3e3e2f6829d05613e3614e82ae9f170a8418382d29e8f037c7a347cb8f9a1f2c79846998d321eec33c4f398bce0a7479c4f89881a13827c1c5ed053a3e0a36bc21101523d8c36b46d58f721b52363c7a90d8d3e1e35b867b8f5219ea7bfc05d04023dfa7c2c05b0235199602d86649f070abc78c82d28e0f1f3438346e98bda0abc79786108d0b1ba43424f818dae1ba6374828e9eff00f40344f778f761a12767cf4b051d19d62e686291d9e1e7a320c6750c813dbe2f386751e611b0e3dd86d68cdb01747bb466b8e6602a433686948cbf1b0c365865f0cd619dc3988f6e9efb1a3c0544f6f9ede01b27bdc7a90e593de6376828e9eef069c0f74f7580d2001408c46e98f761ba27b9cf7301513dc67b880a88d431ea43504f738d421ea43474f718d223bcc08c466581521a3c33286a102411bb633586ec9edf00241c24f4780f63d1a34ec7b90d393d6e02d8f5a9edb016c01f80d302563d2603480a91e9219da0f9c06103e53dae3cb86b09ea73d4c3614f6982d604627b3c7b90d851ab63dd86ac8e531ee43944f6581521a3c332872d07053d8e3dd868c9ec31acc0c64f4f9e9e1a4a7afcf490d653d7605782969eb703bc7acc0a90d1e1994350811a8d471a8c3cb86c89eaf04640348f558d3a3d4e3dc86769ea31eec34c4f4f83da3d3633586ca83c31b2c054866b0d25076e0ed802103c1056e03e815a9e9702a43738f498f721a2a7a3c04b01293d16030827b1e8706a40f94f418bee18fc79fcec30c1d3cf6011803503b119d63e586750f7b1ef4314415f80fa057a762c38108b90c4e2fb8ec486230c4c06083109e7719542d0864e8e0b17cc1b184b5089119ce33987049e730b4c38386750f56184278ccf190e0d3cde0d981b50bc5184e21f87510c2619c633887b49e6b0d0c1f64f338bf2183a798c5f71e393c4678887069e5f1eb4378c7c10de119be3d7866f0e2e0c72796c28306391c663ba86710e320c7a795cee9006d3ca60d5804d03b93c9e2ff86409e4b061c18f4f23863e0aec790c7130df71f3437d4f1f89e61d3c3e087709e3b187432046f38de60c7c33787169e371f2c78cc7cd0ddd3c5e1588eeb8c523bac37947a38f46173278ac6030c9d3c4e3b187770e191d763e6875c9e231f343d54f0f81c60a5a786c66f0dfe0aea785c7b10de53c2613b82249e0f12bc1df83e49e0b1ebc3d887729e0717fc18182b89e03007c01983769daf0ce476b4eff821a00c40ef4efd851e1b0c3dc86e69df70bdc1794ef9815e02cc270860908b93bc6778845c9def018c30583929deb0024002800107e60e741c1811b0e5e3bce3cb86a28aaf0e4c2a785570bc53bc60bd860909c13bbe2f485371ddb18a43bf8eeb8f621f0a774c1ad035e178a22cc60b08b2018c20183929dcf10340634ee589660fa2771c5d70bba116a3b3c7b90ecd3b8625983ec833f02b405d819a8333067c05781989dbf17bc301861a9dbb03040cd4edb882a1ca476cc7b90e853b5e04084030789117e22f85d908b13b56314831d0f7e1f0438a4ed38bf611cc3094ed1890218a43ae8ecf8f9a1ef2766c1b104493b2e2f386110a621eb43bec7c10ef908d630f84a30b1208d431486e30f3a1f12764c5d31d8f12cc31b4ec58c2218fc761c7ab1d831f343e54ebf81f6056275ec5e708de185275dc5e70bf6184a75cc427085200da75bc62105420bf416841fb836209d40fd4eb583ce0812307c5e70c1d) (ReplayFast.packedGroup 6 0x7c08750b5868610f2859c277062d42c6212844886ff0ce41c9437586ea008c1bf50af8cb218da856c04f07be0ccc1bb50ab853642a637c82aea14f1d443d250a5895a109422545c78e9e1df429785c708790f6e254835107b5428e212844e85ab0bfc16a50a18846113284fc4b90c79427614d83030575426e211844aa1330db429f5097877e415a84ac21f1df5424e28b857aa1230bec177508f895e0efc24a508d85320ac2242c4bd0909422e3a887b50c1d42262fb860ea10f1eb430747738ee21dcc3a787af087e16f430750858856125a7eac2931fa9420e17b8636a0e7128483950818b4a031a83fcf9f063d41f610f857ca0f7087c17650798b36193a16bc29d05ad41de7cd860ea0eb1d843d7860ea0e71084243507180ba1cc47bd8f4d1efa003c0f7506f80f6037c063506d803e0762835c63507c941a6257849aa0cf013c04b4fdb80a2077a1c2c3851fb601b2832c5f103bd418e28e857aa0c301041cd838520bf3f6c035505d804a056282dc4d70a0f10ac24a449189223afa280c5070c5a140282cc171056a046282bc42b0956132424a505581e605dc0ab505381a2011c1e980889ef33de43524f8184523e027f5c5251fd541460718194a09f03040ca504d849618da825c4d109fd0cee19e833b0bc5412636182149f5b0ad47d686a303d9411e2118448a08b06847de8f5303d9410e1d68392a0830fd4345503f8c12195c2688650a07b3ebc043503b875201ac81cc6810e96106a81bc5b50c6d40d6790831ca06716b432650318b3615fa803c261034e01dc02e9006a05f0604187502d896a18da773c1811dcd199e0c686b90ccd1c162118704a0570c941c150298b3a031a35ac18d010e3ddc35a5027866a0dea773c27f1dcd409628b8580a0471a6c3435021853a0b4280fcf8d1e320b4280ec3d3010d406e25a844aa03319dc34e8ff0a02f00d40ef5015855e1bc438a831ca0273ba40ef50119f0a3bcc333500f806a0de2805c68b0d2a19dc399900aa01b0ea4037500b80da00241c14fa39f463e127b0c68b1ec13dd606c8f74a00f3e4436e90069e733e147db814e8d2f3ce434b4ff79fee0c3a804c02703b1401e7d88214a00b0b2c0a650038cf601b2800c40b1fff0cc41c94f5781aa0ea47ab4ffd8cd21bba7fdc12303293fe6188830f0c123fde13f864c9feb089c04a4ff38c1219327f8c16b01de3e127f7c1d9035e16027f6c74308293f4602680df049a02527e6c64b04fe0c5a7bac2591ee914d677685349f9714f41bd4fb185960c3a7c5c33106f53e0e3508f849f0309640d18f759f0208427b7c6290e360c7a7b6c4b303350cd619b83350bc53da60b7868a9eaf0fdc20b464584fe191418b4edf8ca63b7a7a0c6570c1213443264f398d3a3e12793c2b91dff1bec37747cd8f4a1dd427946c98d923bcc09047c982563da23e3c6a102411f16077812083c301740f046418c3a19023e1c5fb1e71155e03185568cd70fe4335465f80be197a3e0c1651ed9116622c845a8f7f035c7e847bb87ea3d5a3dcc2671f991ec630e8f6e8f5301cc7d843138c3a0c4a3d3c0511dfd046e0b2811a8f4705947ba479f87e63f2a349c0730d251e763108f828f3718847c547998c3a3d023c9c61d1e4d01b602c806c80d30164034406b80b201aa037c05900dd122630f8488890b187c24244818c3e1202299c5e90a6514d62f48534829b01d40a641ed80ba07b2044c0730111022e039808a842301dc108414f80ea053a0a8c07502a10e1602f8384810b01cc04243b580f20ed21c1c05f07050e2602f8388870f017c1c341f180ba07c20f7c05d03dd048602d8120823b016c08e411f80b6047a08cc05b02310ece03c83b2810f01cc04342b18bda0ac2159c5ed056511062f58440888717ac221443f8bd610fa157c5ed055d085603b82148c23179c308463d8c3a18f2168c62105a1121e30f84868907187c24142d78c420b5a16ac62105a90b4e31082d28c2b179c30a443d8bd610f231fc61d0c7d190e30e8642842701dc10945378bd214da297c5e90a5d14c62f485308f1b1ec43d1478b8f621e2a37fc7b10dfd1b3e3d886ce8eff1ec43bf47778f821e7a39fc7c10e7d1b863e086e08cc71ea433147578f521d5a35fc7a90d7d1a6e3d4869a8d171ee434547378f721e4a38ec7b90e6d1c6e38e871a8e1f1c7438746f98e3a1be2372c71d0dc91b4e38e86d28d531c7435447758eee1dd23b1c7770ec51d463bb87508e831ddc3a0432f8f3a0cba3c3c79d0f191cd63ce87348f031e743c046698f9a19a23b7c7cd0f0d1c46388879a8edb1c443b7475b8e221d6a3a5c7110e951c9e38887268a271db428947978eda1e62360c76d0d811dae3cb876a8eb31e5c3ac46b98f2e1ae2330c7bb0cc11c8e3dd87228d7b1eec35e46298f9218a23d2c7c70c511e7e3df86288f231f1431447798f8618a22e6c7a70b991c7e3d285cc8cd31e7c2e6458b8f22162a289c7790a250cbe38f832e803319a400c46678cce0062331c6630031198633080188317034c02c818a9ed303bc02d8f689f1b17b47c64f0980fe3c221e2c0810789026e03d809a83ef01840fb41f580c207d20fcc06103f1089603f82249d9b01fc766444b8be6112a1c9c0630725025e03d8096812b01ec04a409980f6026229fc5f10a7d11462f98450889b17cc22644498be6)) (q (ReplayFast.packedGroup 6 0x37940958e1c909322ec42a8605238621a4424856b10a646f4031802900360e541a7837b1a8e0e7c75448e19f7a19dc0f5868a90d3018c030801b004e2384434839f1cc615ac0ff81df1c7d21a6030801b004e34842b581df1a2a159443448e18ad6018400d802703be23ac713857110e2072446048bb9176469a45fc19f028922ee2b888ba917b0a6c80a48bb917621542f780bd017602b403180290036009c2b581df117a0e741d483a31a66353c6a18d110c2e18648dc837b06f207f425a8d2b052e16c431b8f1505ee0c3a45ec89303ce159446248bb90aa018c03080290036226445d843511c222f472682c10ae222fc2788dfd027636ac21d8e5d1c4b15ac1bd48bd8ae20fcc06b85eb086a22640318893237e181422e842b083e15ac43880610052006c01381df11820dec45e81c91c4a238e192906091c3215444c80610036009c2b8856b10e2077c46081c91a1522ee2b888551132471445d489980c601841ce83a91a392156031806121d6181442a91a71132238468f8e61074215c48e188ba91c31814031845d0c0a46e48d388990ad615947fe889f11c2238a7fec6052372469c2b88565113215ac2318893118a238626c841f0036009c0ef85710bd610d4030802900360dec45e846310fe23840e4834f1c4922f63008871118222f414d81c90a1a187c7fe82aea34f181442791a7237b15c442251a788c6470c424489991d622642b291bd08c6470c46b48998a82079c8de846323862262475c5650ae2469a434c869039222840f388ea90d321a40f3888a90ab215487551cd83fa07fc69651cba2aa0aba42ac0611cca006c013856b03be159442a8e4103fe354a42ac83d1d6621528e4c0631aae15146a651c79f760a3a759c0bb00c6379c75682b50a8a3a847e68eb2a37302fc05d8063237213828e2c6052387018c8e0c42308b946fe8df846b08ce22fa8dfc8d308e222ea8dec89f03ce238a8ddc72306a546e6215845ca36f34dc0968cf4a36b049467a51b3a36604ac0988d92a367367c0938dcc8d931b240f84d41817602b40cb4cfd99fa0ad46a051b186061e4c18e91af8e361f5a8d6c23d052d45ee8bd87dea35744fc7c751a9840207fc71451a79126079c46251a584021f828d1c01b004e077a8d0c67d0e5e0e7c1c1800900d5467e12d81e08cbf197c0f74f2382d605b4791519d834209a40f7519b882a400e80187468e4b1c9439d519988160e4a8cbc559222140ce32a9032a32b0f7c8c9c3330789464679b81f28e7b0ed42c987970e791f160b587c49f23016c0b98f90a31f037c04a518d89263b5a8c5c26103e146260b88120876f12bc1db905a9e7305ac07781251e71461e10886df0e22164a8a7d14f0b2546160c39183a0fe18528c0c5750bc545fe268865709fd3c4e28e85bf0b7a418c2be83b1041a120478982d0a2fb26844838103140945ee3fd8103102d00b603081f5005a031a8bcc7ad0efa14ba8bbc5a10c0e19328b9c58522e5450e2de85bf228545d6215849506fe11828b9c34d0a5d1d060bc90e087b314342c2852f07b21d043c151718a2e08642be516f893e12f4240516d8b0e0714144823aa2d70c0c18f5169809e026a775c5ed1dd53cee3038f3a9ec70ca47b15167896645222e6c5cd22cb1d4421e5163810201fc81251618b1a18fa8afc2b122bb1be43db860ea2b701ec00e807f005a077c129515980f601fc12851578a6245563c086f4a2a70a6c15846918c161a428a8c4b12135453e3cb8f90a29b0a0c2db4eeb9dd63e328a5c7ad0de23e328a4c08100f60fa28a3c467228b108421f513d810201f4256913ca28710fc8a0c2b1227f1be43a9513d884a126a89dc03b00d144e632c861aa26f1e443c0852ea26b007401681dea2670aec89586108a27020403f90308033144c00c512d8bf644b2898c7090df944be28585809e1b3c343e8512d8576183c895c6730f6d44a62688502a24f020403e86daa24b17ec891c2b122331be488c5121807601ac7d786928c37181430d511f8f1a1f42853d0a7087944762cd85b6a2371df43bb85c10a6144663db8610a22f09bc8885115836e06e42f1511380ee09647c85111835207d2821c3312085443e1fd83290a8a0e22886c545070d07460ff81a103a1442e097811ea21313a4263510782fa0ba40ab51058bfa18fa881c0e3220305e406350ff81c643f60bd80c69d173a2c1d28e94a1f709b411e90f98356089287bc7cb0f5543d62168455067a178a879d0e1018e01f417950f187960f246b6505fa0be0e0a877cd75025e356a876c2c10c3543ae031845ea1d3102c32642bf81be35ca15bc2b70b7e0afa873c03b0796021a342c051022105360b580ef029901160228684a1cb09c418750e38042007c15550e180fe09dc0634699874e10ec34c806a82bf03e4173815f09b20c4286fc0e901de357234cc699020d437638a831ea1b719e486ccf7701093d6602d8f58a1af015429e81dea1ab03a4869c16b1f061abc0a650d18cae1932867c4d1062143360488250a19709640d1822904211a161e5822f0d0a02221bfc40306fd3dce0b28f73023d43260be82e9218f09dc1874f0985d23c223b9c4a50ee613ca862cf0b0e2d430e1838ebb1d863c72860c1e71c9142fe2868530a17b1dbc3bd50bb8eea1f5285cc4b10c6d42de2588448822b03cc0ab410f822a) (ReplayFast.packedGroup 6 0x3396031801b004e419465047db8116103c09887da8d2f006c804408b881e018c6a6806319ee0e5405d80ad0052006c0948697086a10ec6a18377237e3db40318c61011618dc0cf84fd89fa43aa045c06319ee03a40308d1d017600948de8f850d3e1b0c0458cff02ae469c16582e31a76349c13381a70429022e0318cf701d23e1434f8f770052006c1bb83c700c2347405680750116339485680951a92352c123824b07e234ac69280dd1eb5022e02190d501160b2c11382f88d2f018c67b812901fe472434b8ce5015a006c04b8d4f102d46fe0318cf702521f6e07f87de8d2f018c67b80e90fb633fc0b58697237d472603190a508be12e4264884911a7234c23788d8a37f010c08351a7817600948d351bd80c633dc05d802502e205ac69d8cff234f0b740ab4e638052006c2588e629b57010c0668daaa34717742274d2584b6098469247a3856a1e8a230c60b08c1413605e80ad052e16d482644198d2a1d2c20c46718ce218528cfc6f9056545762f091458bb61182207c40f1cd312e48754e19817a02ec32b83169a470354100825b19a31a2c7ac8677000a01a242cc3a91d19215666c83a519a1103e1ca8859081e3864691839f07360e8442a8e691d55215670c8d2307420e7c42c840f0cba215474a510f834e07827ecc587039a0acc7a7d1550a6d3a3e6798cd69a4721642078e190cba0e54031802711323a3c1d383a91d4e3a346f18e691e9e04bc2848e3d0276348a747c063072a3a3c75683a51fb23aa2336c2610cd941860ff9044a0bb083475b4e19881e21641ca80631c3241846a68d4b074641746a150619c320e548308d53072e41746a350619c320e541ce83991a8a417632e8fd8a04743dc7cb4fd99cd22156284813b10a939a6014801b088e398e25983769c33018c6998d37073a34d26f9c0ad0036025a6e3c1fd233d371621190b69a8344648a94cf38052006c2f985f106f533c6250914499df45747c748e99c2e0e7c70c484f83fe38c2324c84f1c81103e42c840f0c91227e25a904690ff16fc158440f881e2124472901510fe23a47cb889f0f5a1bc48a9489980c6018473188991cc121e671f83a91c79216642c806319de37141d48dc68fbf04fc3ef484f83fe213a42cc85907420e7c6e5485990b233ca43ac60f0cd21eaa42cc39d19e11cbe3978f7b1de63df40068f84881f138c20747738bba175c22e440f8ee6103c4248df31aa51dce6a0840f004e39a41d088590ee618543d687b50f6e1bc43ba871b09ee13cc24e849f1fb206f47a782b310f242c443a4fd980c23c240c54f738a1a14ba0c5c0d300c2379c7328eb11c8204ac0b2803f034201a40c586771ece3dcc18e8fcb84ce1b2a7b9c0611cca379c12d87a31d6607ba42cce6907420e6c6a0840f109201840138eab10b23d3e29e8fda90b32164784ce4103fe3992734c8491be6103c0318eac9c3b182c8e14df388de20ba6d0c6f10565350620780631a8237126a7c4b52135350620783a11b95341e1cd8e8891df00a400d8fca8c93009400d8112881f018c324840f1a660ea474748539fea0a3a3eec53d2345103e3ee83a9081e048c6a08852919f17c431b47e980c6373c0938da0881f1f74467840f0827067c09f440f874a0ea4324840f0822104c42480630fde1f9430a87ad0f661eac3da877d0f0e3b043ba87e909ea341c3f588ef1d51341e6a787ed1a0e16342d087f11ab317dc31e4d4f8bf214342a585331a4707fc3f04d0780c60184305851d0ab91fa6313849d094a127c3f387e90846113c1b687eb0a5e142c28687ed0b3233f61df857a919f1f741d283a90c92103c209839510921f7c0318029003604ec7548e1d11de0dec467837891df018c6f2816500c2398c01385270a7a38fc0ff803f1f7a068433b86790d3a1af408d811f03a6003407782b5044e1f046f98e9f04c23c2473448cfa3860db4434c60b0ae51f7632484111092018c3ee846f08c611c427888cf11b21fbc68384b50276426a3eec64900c63532324c411081e0e741cf86490b5e19543ee886911de018469048ef885611ec67e84931aae23bc6a84cfd817a02ec0318d5908c21514305831719fa2292477c329221e3f641d948d785fe3cc2434c413081e0e741cf86490caa02ec05e806119f6348468187b91ee51f7605f80bb09c201846918d590a8a018c3ee8cfd10d2118430588a490d3018c03085d90bba15744524649872e0e7c1ce86491a8d2156012801b021920f60b58f5a8fb702ec82e46498052006c1ca87db06f614f42af839f073a103c209884900c2215467d8d211a2a19243ee8d3f056a229441e91c903fa16c469647dd817a02ec18b464980c2348467d86390c923d3c32591c911ae1f7447788690c2a05943da87751a9d3d3e0308d21034233ec02b8d3f0c9e05c415a82670b6234b40fe87d91e9d1f6e1cf839d081e104c42a8d37202a1f6a434c0611a42015c6ab91c904d2165a324c0611a4233ec32386070c9247244348d3ea02b18248e147db80c2348467d80bf017a02ec012801b09c242940868123027634243ed8f73862e34fa3edc057056a099c3ed8f729ffb1eb4757c6f1055d3a160e48f8c9b57021c81181069aab23ac6994d4f894a13d21c2c017000e0e12475c39f074a3a1245dc6770e520e0a434c2b5114921560318d55073e3aba429c063073e))) (q (q (ReplayFast.packedGroup 6 0x454a81bc61d206d462e3d6861490ff1ddc3bc87ad1e1621fc30851858dde0aba8bcc103121936866d087aca28f17742eb8456a25310848b7510d885e178a884c10311f5440e2ee80fca1ef12f48114e8b9d1634da857c5ef215d436e01181de8a0b197428250d3a1ee183a861d07f1d7541961b881d70a7d41363d78f96a097179c2f58b30a08b05dc06350378eee1eb47cb487180ae21c280ec46308ca27c280ac46308ca305a407c057101d40260c388f49feb03cc08947c385fa1f0a7e6c17703353d6e7ad870a9f5b10fc2e582b09f4718742fb90769f373e6c30a4f838bee17ec5794f7f8586332a7b6c46308ca2c6a7adc7af211124b6232846712593d4606b919a8e7b0fec39e4f3f88e6461278ac5ff21851f0e31087c29a03035c6804ed381ae46821ecc34d07b13b3606e82909d670fd4884415f8302057a335c0d70cd53ac6071819a9d1f12848a341d1807e074273bc3ff221939d6068901c9cc709c488146578cae44a2712c0ef21a5121624f84848f77036c3dd47a980761ea2189c5e7062506ce0d981f699f3015467c43b387e20eca46ec17f11b913de0bf84f6817f454405f4e1b86061e4a70cc1811f991a4e06586929c2f179c76948558aa22152701c65b0c3537f632a9176892305fc2484df98ca63c526f9c2751d990e162a2838485af01d403b82d69bcb103413c80c69bc7176c1764dcf839a08e26e3c1a903e5363e26484fe9b1b07142c390be9afb09bc0fc4d57838a161c10390bf0efa1b326a8c031003e077a6a4c1a903ed197e0088382870b0e1432f4d2d834e462a695c6090856136422b4d2789b24212684c6570ca1340e028811291cb00ec4724d01875213c420d4cfb8342099c0f64cf9847a33ce29e81ab03b9339e2128496822b05fc08a4c978bc60cd4477c521006d1f6e2fb87da87670c9c1e483b291d3154c8cc48e58196436c03448dd880a124c27048d38a460ef42bd48b5916a234c4be81c91315234e0e181c5134122d64b08975039a258a44cc023021921e610f824e90ab175c2e885dd1e6e09bc0fa41519f6e0542429c04f01291fd67bd83828fc3161429747df8bf214348bc86108ceb0a6c33a408b8a1a18443d6877d0f42188c29740578116015c3ef83a1073e379a3efccfb073a33e23eec4a1084210f23edcf3f0c7919260d08dc689fb03fc8a844f789260562209c16509f9103e0ec853e860b1954326418b831a05940748fa280af103c074808b01fe0e54030805707420e6c1cf81271d1e062c7328eab1cc60c1409f84131cf203547bf820104b619dc34e8f670fba390482281a103de0d147598eb0882702f403090371e1e092478487f4860b0e540c5808b00ae0e7c1d0839b1d56398c0308e8f081e049c05e865d0a120c1473c90370fc23c3c1248f08860b018473281272349062e734818b00ae103c09380ff1092104c3f7418b881e015c045839f07360e8407f839500c63aac22f84b9017e23bc18286150f6a1edc3ba871b031502fe031845f017e02ec3ef430580c239944778648831701847328e4103fe062c27b40578116103c07f8057073a0e646a28305072a02fc05d80630052006c22f87db06ee1f7e852901509c10c16045805707320e746a2840f01fe0e54182882f0052006c8a88e24860b0e54045805707320e746a280611a3e103c09480ff0176018c01284692392117c8a884d109721f9c47788dd027e344c8118f97030622d40ac81a1060a1edc6808fad0e3607f419047db80c6117c6a784b91092234c231846911c9015e3ed840f01fe015c3ef44fd81b23d6202bc7db0116103c1ca8d53072e0fcc6a38853033e398c42a887900ae05c427e8d3e80af03a402b8f7100e601e46738d5107be37ca43ccc6501a20374673904d1a5913f61ca808b1aa60e5c6a3819f1cc605ac68191a709f9215605d8d53011602f40308d21056a34fc18b819f072a0e5c6a38e631c32412a429c0611a42096c1348d2d0b62355a3f4c6550c6d1f6e2078123024a342405d80ad032913f663284fd0c6d1af60b2869781d23e12330c16903190d160b98f8481170d14045840f00c6198434b8e77075239d234bc697081e022c06a87db024e1af444c820104b63dfc33f86ed10a51af63ed812701aa00f41ca8063113208047bf86791eee1af43ee88790fd236341d48d8e8fd30684014801b010e08bc1e381d30a4e0de23edc0631bca0ea46f146978116018c34b4661872a018c3308cf310a9198607f86610b620e5405f80630052006c34b837706f2429429c83c50af51a5e34b83a9074e3a9a34bcea9074a3ab2330c063017a198481b8f0f0492226443c81ff0fe9198605d80ad1ed90d16045840f00c61f6c4748e03068a37cc0318c97209a0f8c693434580c6373c07480611bfa03fc3f4803d072a015c014801b1afa01cc0658d2b0d0e02140438227078e1a5c6fc8fbd034219e43308f51068a041c70b843506ed34ae0318d7d0196373c07480611bfa03fc3f4803d072a19ec34d8fbd020e37e421a88ef1a4f385c1d28e1a91d3103c3ed88e90115214e056801b10a523a60318dcf01d203fc3f480611bfa3dfc33c86bd1ea23ddc01e8107086a386c03080631bfa080406a8395015a00a400d83a511d223bc1bb837b1bf20f1c29381a1010e074c7fa8d7c9a4b12bc1f44cff85fe408a67bc0e91f05) (ReplayFast.packedGroup 6 0x2b2e5658adb08c62b4a5decbbd1a512fee181830714bd2fb613e81f4929325244a3847317f52526236846512912f0e31e86430bfa2f0c17f8bec986f01746914b6797420c1c5b34bbd840607f468b4b538c7e2d4c31e4a5994ae12f452c4bb5977a2ed42318bac982712e46144bdd9876304c61b4b53a39e0bfc5aa84bd16a52f665ec8b7e979711945a84bc997922f3c5ee846317cd2f265e4846908ca2f2a61dcc1d1876118c6274c1388d211946094b918bfa2e42982d1cf260a18fa985ce811cde0c6c707530985fe0b4249fc2fd127d34a672291a91a510cd6155833497332e641838b5ea60f0c0c982c2ff16b14c0e37f87d0a60303d407b85e29e333e3417f8f18a5ff0a7414d8b54a5fb452c7cb52d1a5a2473a97dc2a125f3079c78152f7951a079c62652e395c60c1c57a4c21a5c63084614d04d1ab130866148c20a5eb12e427f4b17924611d458b491ba5ea11a4236891aa5eb2b1423a891ca5e70ab42214f4f9e9e0aba952c1cd2549217e02b885ea5e302c40578316a5df49fc30752ed84e20c5a975c3030639193e1a8864ea5d313446fe52cba59608ea973d1af0c7d4b9639c8744a5c74b8c25084a3183d4b8e61984a9184d193e1a78bf68b4b0d44971430b8616169432752e3869e2fca950c29b089603fc78b48efa54214c228fc60b0bc6147c47752e1884242463d687ab0ebe3b048488482a1a717dc86952df82460b1a96ec29b0bfe1e327cdc465094a17a47cd52db8caa193a96cc4dd0c994b5e06e825f1d9d21d62fd8874a5ab44fc2215243839a490a946c1c92519490e9218aaaa5a7386c968cf1b24394b3e2f686410b7e3c5a966c5fd0c814b2e3728784a593118c1a787dca58f431415852c583ce15221c6c4dd071a117a961d157055d4ab630192ac8c370b0430d52c188b6117420484e0a28310b48f34fa38bce3e8a747c10322823a3a95fc3430fb942ce17990b305dd4af614491b0a577040c74752b985363c5a924c46d24914ade25c8650a11717ec84587dca56b008401a83769edb16f48534c37986e11bc6014bd99716118c5b84bc997922f62598c28906392c6658c8b1b1682118c5984b1996323db42378b1696332c642348b2c979311bc5e44b7b96f611a45b652b3a55e0bb23d1cddf1ca634dc7378e0f0f463a02958c4a7093e2c82752c2ef05e201fc9574ea380fa01fc1784e158846479a708ce111d4613c470a4e1189d613a47084e139c263a842768ea4a55f0a9c15480369e2f17b478b52ad8ca643b2955c5f722bd4aa60e182aea54f070c90e51ff8bf647fa926c61f2499325e01b82a7192d48ae329922aa54b3e5c951cecb0f5a172475752a18b7e472a94fc0ff213542c625690b0987b30f4251849f185930f661e84a7184d4a7625e8e1aa53714842f15299896a112294bc1cd039228ea94aca1b093e284a591cb2309462cd2949c5e71f354a464cf849f13394a3e20884f29f3b179c7ce528d839a28da945c9d9093e276a944c5e720ed4a1e2ef82eca50b12b42128449214a4a0e199928180a60de293fc5f70bf2289a93ec9fd094e286a324c0d90c9149ee181927909de139418f91af0f2549e61818ebb23b61eac2738ec10f2549de50b84a713f549d607f90a4a4e7276c938c4a713a949be50e84a713fd49b64cf84a7133149ae02a8051089d42467988149212142ae2f690aaa4d30c0c76a4c21986a128c610526781860562931d263140119be3378610a4cb17e47ce5263893e280a930c3031179497e2c38776a4bb45943c1525b8c6a05641795259839a0724518525783e6157292ac463069e10f2614c4a1095230a2929c77f0e2d494602a837aa49f128450a524d8842429a43ac29b10e9492e25084a5141949260818faca41311949045247896613fa922c159062e0bc2921c1c91479490625289b4a47f161c0e6850d245948f628685f91d9519a614d86010cd148ee2fc8aeea473119459f523785f63cb291ac61d0bee47fa919c46513d5429e2f590a6a463040c47e4ffd9ffa3aea354c4a5133d04e63a986a9027148be305838f08ad48b68ab921ca457180c32652298bf21842913c283244b16342db522385363c0a910c46523fd487e0e6921d85360aba90dd19f0c510d0601a8023068148663bc877f0fc142ae8558628881f0a5c902434186820ccc20752178a7e15b41bb521580ae224a909c9f913ea129c50149f9895212944fc5211809a025a903c29b240d483e1818f6ea41b0a0c127520b86a21f828a1c4651f5b450c7d6519b8606466a904c5eb1f35481e0de82aea40b101c2db5203839242fa1ecc41107b148062c287dea3ff17b483b4de39bc619428fecefb23f70bb40be8158a3f33bb42984ffd85363ff28fbc27f0b6d47d60498250a3e70b5c40351f18c16178a8f7c23f0b6d47b625a836d089147ae0618316a3d316f478e51e58102479422451e78c12178a8f2c333006e03cc22551e381e604328f0c5e70bd22d128efd0550a05477602b88caa3b70c0c86151d984ee475e0be8314a3ab03fc15846138bee184a8e9c5ef0cb618da7d9cfb30c1d184e0818612a3a30b2464e51cf8bfe0c0c31f51c98bf618428dfcfd50b6d46f6305855c9e333c648104f1185fe3e5c78890209e5f3e3c7978f96a09b41343e851a59e3618fa7d6c60f0f5a1bc43a78faca3433ff430a519b8de6)) (q (ReplayFast.packedGroup 6 0xbec882493b8be624440e4893b12aa17e49f085cb0dd124ee2f989110ba2159c4a3846f12a64f944ab92fd254a24f499a891c923711a421b843b27d217442f9895b1292243c9f092fd254a253449d891b266b087c99a495ba7d24fac21b843b27c2159c4ad53eb887210dc9f485d50c664f949f384b9099223cc486890325fa3e5c84888f8a7d317c42f9917ca7cf18c431584fe929317cc4a493e5129d421e2c39086a7cb18c48bf53e38702115a9f0c50d0bf2184404587ad055a1df429953df830243829eec3a7075233529edc09104a91c8639487209db73b6c9b7469782e21a5a9ecc50d226d4f5e06b905ea7ab06442698502a673174499c507f8bf641fa819c4dd20652ed65d48bb4a7a717c42f98f8a92b71194236895aa7a3282408189a49d9b037476652fd83924bf2962c60125893e667cc8204a79f03cc27b53cd85fa3adc18e920d841a483280fc29d203d4f2e83493c9822a1252843c1cd11dd171e2e39086a78f344c1d08e3ca01f008480753b3a766426a9e2c1c911dd4d462069350a787182426f8650a7830c1c2fd936122563e5a997c17f265d4efe215833ea6c3079c9b04fdf84b23f7a952c5f70b0e4a929dec5f3095a18da9ddc4bd1ab14ee62f689a4a76f12ac0ac4725864e0ed43928354a117119484553b5a2a212c49d9c05308914ec618382a105a14ebe10f82f105da177c07c84f70b014eb628e93349dfb08bc0678efc8dd71bac14753ab81e603dc24b53a98b32418a1c2c3ff07094e9e065806ca74b18040f39356a2d746bc8b54a3b9522293c0e68a3a9567070c0e28b4495332a6457681c315652a660e481c515314e5e01f9396a36f00fc0354ddfa36e04dc0958ddea74700ec04253a19dd23f6a110c5ab044215f29cfd11504494e76202849323254e6e20291929fc306c47f0539988f605627afc25d1ebd15462a885e2a72f080c03453958cfa1d6423b5393807601aa393c01f0e4d4e4615082d2a59f05fc0ab4f4b8c3a4b3a766c25f1e963b32393c03306f10cd601a803306691a2639386889c273844709538f836209d40f941e18022005c0f0538d8846116a9c5c855222e14fa15ec05b00ba0af29c4c3bf20d14e1e25584cd092d4e1613e81f8a54712b469348efa54616ec47752a3a54618429c1c0d5238e01b243ac5ed10e94e061f88416a23f447c78e537f8c12193426c937d880a0f129bdc5e10bb6116a9bcd2050b3a15ea9bbc42f08b94dd602a931c96db17fc5b64f0d8bfe3c343c94fc580b23f129b9cf3703ed4dc62ac9042a68b00f407580d3029e4d14035536f87f20ca41c141b9844a06e42bd4699807a1a62090c17302414db628b857c887f10fc38a536b8b3615f2673c4ad19cd4ade17d92b6a6d3035403653678cfa01aa417c51d20f92006252914288e70a7495540bf8c0a067c4128801105e11cc232802500364d7408680bf0fcd4d7616181449e373c6c7c74e699c3646bc987480190024d7241ac2fd26c52006734880b0c1217d430787ab1d82200470d8834a6cb0ec42bd443f8e124d8a078c0f101d210fa3f5d2010fd54d8e14e82d2a6c30a8415c535f82921e6a782c46f1e0a3cca9aec605105d4d6e8e793031e054d6685e854aa6af0a8417e82b8a6ab166c849507b85ee41ea931d07d043e4a1a769c3f31da53b3612f8ecc8d7b049435e430b8caa0c2a925d24b24c521e617b8878a36b12ac8da4bbb8c3a2eea8f0c5ed23c119d62f6867491c30174470408b8bd2022a7b8c05b1ee13c8e0b18f228e5f016c397505f874a0104035411b82563b4c1cf8ef302360054002905e907b01d441e525f8bd2497a85dc4f321763c7288dc5e922354d4e2518778a10312c48bf507fa0fe18422d1c5a32101135626a9032a6a309cc87f52c7a58e4c3a9a7cdb91a6e049c6ef4df3897a1e4a2aec57d1be615729a6c07b01020faa9a5c07d0102126a9a4c45d268f4c5422d52b18bb2176c07e4b23a5622c8a926c4a124994d163568678a687108422153418972140a988c01b00520dda498c2ff12612f660c0831496d72dac5ec4befa6222fba99fce4903fe34ba98dc51b26354cf628b853ea34b0bfc8d28f8ca677167c99385b6a673167c2be51b5899242128d9d1b31a0a46d46745337853a4cb20e3c1c71f192eee30f862117754cd62cc857ca66716fc78e5331841a4082886c60b22194c76040931ca65f06041774aad86060bfc556532d85fe0b4a995c2fd15e54ca67f38498a63f031498f532784da09cc2be532584da0892991ce6d1b0208bc7174f5d81823d72990c5b121254c7e05982969ceb011c73a506d806241b298ec333006d34a61e2840508bd2ea66948ba908d22eca694c4651a514c6e0108035242d4c667c2800d0d152dee25e8c28867f0cfc1e24b6b96f611bc5b546f38de60aba5c8cf1d0f262e4223ec7090f4211f4169504b8bda412a98bc27b03e94c562048392a62717fc84e5311978e0bf45c9530f85fe0c7a983c517212616040d58c3a9dff0eec1f24bfb81de104a5b6d21d1dfe42725b5cb6b16da11945b84a7d8b1229f254ac54515292d9e9838b66969f0bfc5a74a5594ba29a417e8a7094a72fec5298a54a61b30ec8494bbd977a34348d48e22a0ef0a24119420583860812694c46f1749348e05880af062930ee2c0859f04492b16563846515892b4e2f3927f20ed) (ReplayFast.packedGroup 6 0x3f1e2a08fc6a87f4e3c6b2543d8d8a1d2c353543b87e20c9c1da543987e635caa1bc33b072550d66bc83f701ba150412b8d5b00b605c4a198d6304ea35946e89112a86705c402d82b50d923df433286c7002607c2364c00d001e1b227dbc27b1f6e358a114c25904520a3a7e5cce301c6357c6b980c901623f2c6b19435286607d2a1ac0c919c635cc0718d5f1f96358c05894371ade50d40fa543781c6357c6718d730192046aa1ac0c919c635cc0718d5f1f96358c01a812b02ca01640598c6707260e544a28d75236e35dc27886770cf61d9c13184c71ad618e4978543398ce0fcc1fa8d6f128a35da7e5c0770256059413081ff0f823f2c1fa83f71ad635dca18ce191af13ec60958d5a841f09641148fb1041d3b661fa8ed8a85f3d146b053198e8e1d0c3509318a85b059c12e868a84c701dc1318f7ca85716c46bc4fe184ae096412d825f1aca358c7f08d78a853461c9b78f7b1efa509e0b98d5aa84b359c10180dd04be07ec14782291ac9506e15f8ce3230e080c01f940b81ae01b2a02c75b08f1474606e841aa30f0e746ba4fe984523fa23cacf531ac603743ca8f7b0f2e0ffc02f91210a8207ec8888d6504f637248895121873e0e1e1ff8386a21f09948c350d981ae338a824c23d263d400e03b910e9f7b35948648d5c9f6f35cc7a9cce31d57037413482011bab0e7c1c24dd18f2e164a365cd5b21de1b2a672c3c719ca37266b58d4782e2356a672c09f014a058432583150af20b2c20b8d6520921d12670c2031ac11f163e28fb702992fae1d688e8971f2cc486292a896af2d5c6a3839f1d552d5e1cb839b1aa52416480890508ca242a560cb8f17d60bf45e04ab9956e2d941838b9c956f0c0c17f8b56955b2ab45578ab7060e2b02556caad156a0bf455c494588a6115479b493f926224fc4a249379ba213a46ea4931926224da666ce0f1a0a04bc6e64bef96ce2fba5e5cb67199a0bfc9ff8303179533365cc846517372d8c1838b9a999714342a54cc78ab64e12652c42b08b531d617b940498e30fd481d4c6f8caa4f0a636d0f11b8131ae6358dc9079e35ca635c3d3079235c2634c0d720065052493c0d91f011ea626d8ed68d8b0fcc278839d08350906653808b18f1021662e8241010a249c63640858d8a0214652468382ca047a042c7a901ae1b143198683007e17bc1138123059231a404286871ef619ec03681ff195e16c4a058559199a150466383f7070d1ea62f787a902460b2466447a98d8a089c3d48c708d8b1a0c2f885ef044e0e542d885730a8231ac6388ce10d8a32dc2ac8cd90742337a362c0cb007e07fc8ce90d90d8931ae2f785f1072a15cc2d8868301ae0ea41cf8c6b18de31d409182c9199531d62f785f10ae63ef465c855919b531be1d483a5072a17c42f982270cf23ddc34983c706ea335a635c54118d231d463781230ab231ac0ff8fbd1ea64672654c05506f93286065912098d317bc1648c6c8d071a0c11e941a8d07090463486831942048c652c2270f5132862f791d08d07090463480cb00e618cc12980590c6217c42f785f3052a089c1ca85730b62329465483a5073e0fdc64f8ca119ca0dd42ac83c707d23264349840304d21a0c7eb81610d15508e19383c9282a50863a2941f8e720ed2a0ec05302250906120941b8ba250662d8857ca82f012c089541587924e02a09c123021d50461d28cde9eff17bc7bf503b81ae40eaa07c1c9151931762f782c318b9198635c8660a81b3e8420b540b83f6445c12953d3809e4f4aa04cf590e5e501e00a8382a80b3bec0be82eca8070644280493382fe12340ad4931926224ca8bcd179134d4fee9fd88f2a803178c1728580a7ff0bfc1818b54a7fb12944b753fb92e6061c4b453f989c24ca40634bb781f2055a5a7c303169d2e065c08bb705fa2f7a9fbca4324b229ba9fac58904712b0e2c28ac289170f74245939aa7e7008401a837aa3e3108c8f853f18056007408653ef896a0db49a64e8f853a3a3a8b5d16b1c354fb61b49046a65302e405a808100fa4ca2963c29d258d3d8e1fc8f62a7d73dec9b753e9810201fc2c053e780fe01f417b82f0a7cb18bc2cd91ef26d54f8601a803305554cd60848142a34712d41b691a321314a6e303929aa5cf272425289c4a59f00cc2189069259e125288cc2f7048209c4179817d018d424650484a51435405e31393c49d5f12945024ea5938e12844e24c55938e127c4e4495b806e055475249558a2e00cc10f82a920fa409477d840702aa0f124a9c21f05ee21e44a6c25301c2025a28dc51b03aa42624a4c4d91fe524f617f92e7261d10fe17f843f261d24ee7d78692925f1df4496ceaf0b9214ca495c58511dd24a606b80d51981249e2f782c2924b288c0e4897a924717ec88c921c8117022c07f85ef123f0b0c0a1491d87be419a48dc055202e0dea241c54b09060ada488c1c912f11ba62e482ae890719cc3c742cd8b9e174c22e408b811604d40948c548117022c2f7890a811717c42ea86330bde17cc3748923125a24a4493843b086e10e423493e5124224bc9f385f709721324492856712563e5c811808b0f5a42443af891f059a120a374d3e9123617cc48881c912761ba44aa8567128e0e9c1d18c628dd317442ea86330be617e4914923d0dd21eac2c3829d1d82247449e907d043e16342cd82ed12ae)))) (q (q (q (ReplayFast.packedGroup 6 0x35c4340874b0cee1a741d48201000e100c1bf90431ada51746bb8d5b21de04747c284f721bd0476053816b0d4a357207ecd5b02e21b2a07dcd7507423d146b58d5b21de05c4a0440a184fa1554016409f86622faa003c0071ade50e46b9809f023a357a04fc38903ca35e40f080a11aee154407d8d63000e35bc6ad805b01fa00940159351230e338c6b3900b013e1cc43998f4d0d02511408b806e813f001c6b7918703ca35e40508d770712338c6ad80fd00b604842a881e12016103404f8d5d00664dbc1c18d71002e124c67283c4871307946bc80fb1ac602846bb8025005604746af935119c608046b3411d83ca35e40f085511ab603f40738165023907966b980fb1ac603f40038d6f0a8a461c73b8dd10e61048607d8d63000e35bc6ad80fd0aa204846bc8545286635ac1388fb71acd048607d8d631ab603f4073827f04f235ac6b28171056a1cb207dd463013e357407d80f9085d02860508d63000e12e404f8d5d01f600c423081f68143356c09082b5014235aa090c0071ade07946bc85451ab605cc07e80e70aa21b2433240a18142359c0038d6f03ca35e42a281210972027c6ae8d5b01fa039c0b08d6921920c5c6b2922b00ee15440b992df1eb104866ad80e704da09c46b28d6b056a1a8c09041e58142359c6ad817301fa039c0b0855103c23d640f2812320a2357a0f2c5511ab605cc07e80e7023902860508ce2823b51247ac40a1a8a6356c0b980071ade03f410080a10a8a35e408e81e180ee01e46b285791ae104766ad80fd02e6039c8778f58814341c40f08388813f05249589377000f338c0508541000e356c07e8033004a00ac63381e51ac60ad46b5811d013e05cc0b2816b022e35dc6af8d5d081203e407d90c91cc635946b381a7040207bc7b3867728c201ba08ecd5b000e07946b182b51ad6338c08e80a10a82016c07e8033003e0094015816118ce1f1c6b98317061e436431c8607255e153c2a985e31af203ec6ae80750b2d1f1e13882771ace3594a298201200507962ac80a0823b02842a9945b1af102866b9803301420e4c1ca8d5b21b207946bb8ce321de0474053816b1aba0eb46b6905f0d021d2c20b83c7231a31aa352c04121b231a420b8d71078e463208ec03319c643bc86c8d5b01ce3e1408e8ef307ee19f46bc905f17d635b20f2d0d91ab605cc1fa8ce3023b00cc0508393072a356c07e80e721de3e147ac8ef300064d9a050cd5b01fa039c1f78409080635dc6b88d7302e601e486c944b1eb1001e6ad80fd01ce001c1f78409080635dc6b88d7302e601e486c8664800f35cc01980a10726150407e90d91aea338c3e3811d21de0ea46b386a51de607947a6867d1ac601ac00381f08f8f35d407e811d0d4a3bcc8778f4d075219f43e394451ac502866968ef30cfa338c0508d6303ca359c6b990ef0f8f514c82f93711ad9079601887c704de5192050cce31a5a3bcc33e86a51e9a0e5407e944503ca359c05087c683cb0eb487781e51ae551161009445000e07b2696cce3023b356c07390ef02391f1e6ad805b01fa039ca33827104da35ac6b2817100ee1f1c2a88f7c8d471a8c69654679ab603f40738033004a00ac0b08c67018e03240718ce31abe04ac0b281191ee23bcc03a80030cfa357403580f901f65182a32d45b1af2156c0fa5463806207daa30c3950aad517e32385e28aa343646b9442f98ce182c2a840fd81fa095c01881f281fb358c1308d6504ce35aca2f82e9006600ac012801f255e10bc07e545f9ac6058412b8267061e35aaa2ec39509d20fd43a591d098e313a4638505980b213a41fa90d90d161d0c3df9059078e3b5c23d80a8836b06d40d8857ca8430fdc6b88c6b20b20c9ca104ed982d23b62a2dc3f71ae5515e86c94558d0601aa135c3f704d63df2a26c05d1aca01dc33b8dc90d1551161009368a87b10541e38fc71dad416686c8d7118d60fc420a4fc788f613127aac0d3026e01aa347d42707fe099403b8f550d1e15146be8d628d1f01dc13283ff00be43643474f5580be436434a87331f8d1ea613282108e5f1cbc1c1416199c605846b98683875235d20f2d05f1ad905866ba94451ac635cc0b083f51aee06046b58d5b02f6357c0bf90df0d0635bc1f88d7121b213c409690590d4e1d2c20e83c70f5105866b981611eaa357c0f28d6b02fa06046ad90df1aee51247c286a720571d2c3dd41e59ae643640f28d5b288a358c6b990d904ce50ca7aacd7321b251146b1816102ee05e46718d5b1aba437c6b5807504ce0ad48778f708f9350ac6b341e599c640aca228d6304ce07ac0f28d6b28b63d543e4502b8a821a0c6b780c32056410c6b6502ba1de35cca228d6300ba0584020905f28ae19dc0f3869d0d16003408c8d5a8f730e5c81546839ab635d46b983f3288a358c3418d5f02ee05e46718d5d1ad6035c3dc46839ae6036ca1e812d288a358c341944d28a933ee15a8cfa9eab3d54037545b82f251667d88d5ea8af43bca228d6300ba05847a480751aba05f43658d6aa8ab0ad46b5545381aa338aa26c16102fa51346ad539781aa4e5a3e4c17902fa357c3e48d5aa8a30fd46b9544f8ab207d2a26d0df1f09512e8778ce2a89304b46ba544787fe35e2a22c0c103f235a42b282c28f931f246ae5443a71e01dc6b2544181ae3f127e5c2651af209646b385551f95) (ReplayFast.packedGroup 6 0x3246718077001a359408c8cf91de635b433e905e814313b4263402d81f635bc090802d0812509c6bb402d9ae603ec6b7806319c602840168d630402514c0b0819d1ad643846b2811d0a8219b47b386771aea43bc806411d9ae603ec6b78ce3014200b46b1820128a635d487783a900de410c08e419d9a8e04866b9819d01f635bc03180a1005a358c12d8ce30402514c0b081b51aca04846b68041074a06c47e2867700f2003c7b38d7103da100c8708d6b056a356a090c1b51aca01fc6b9819d01f635bc03180a1005a358c12d8ce328a601640b0833102423df403c8d71080643840638d6b04f250d407d8d6f00f235c42019042824306d46b2807f1ae603ec6b780630142058409081dd072643840638d6b04f250d20eec0c502c207946b581dd0c720c5a0eec0a1005a358c12d945319c601640ce80fb1ade100c6b880790d2a1db46b9840903ba35da0f2c0a1005a358c12d945319c601640ce80fb1ade100c6b880790d2a1db42048d771ae6102c6bc863b03bb3acc6ba41b59ae6067407d8d6f014200b46b1825b19c60804a29805902c201dc0d3900322263df42a086dd0f2e19ec0d88d6d066204848cc83931af2031476682150b2a0bfc8038d6a8243338c050802d1ac60e5409041b180820e94a05419d9ae651446bb80a1005a358c12d945319c6080407e8d6b01f635bc03183f707e235e46b880811dcd045e08b8d5a81f735cc1c080a1005a358c12d8ce30402514c0b08eab03ca0e7c1f98d7901f6359403f8279018e356c0d887d9033906c60b881b51ad503ee0168d6319c602847558d790702079407d8d6b0362356c0dac27f000e0584633816b02e635746bb807d018e16bc8d38637091a05620d8c02d1ac601dc1f98ce3073e028412d820128a6067602c900a81f700b46b1807707e6338c1cf80a104b60804a2980591a8e402a016cce30142514c016825704fa35e413a8d651ae606746b7839f036a35841fb807701f506760ce8d73005a09f46bc80c50142514c67193710ab235b41bf85971ae10676016827d1af202846b982751aca01dc13d8d6b04ae02dca298ce3072a06d46b081b1072a0fdca298ce3033a06a40308ce3000e00e402080371ada0d6c0ef41b1814200b412b82751aca35cc03b82291ade06c40ee42298ab215440f08d7683bb0e041d741b5807e080c036867f0dda08a20d8cce3040635840d490d6833b351c7e2402d9ae60284671819d1ade0fcc01685410aaa35e412f81b1036a080c6b087950b2506d6a298ce3071200e40048041007e1e7c6b68d610e6214f40d486ed1f8207720d8cce30cee1ca4890402d833a35bc050828319c605848888d61007e080c1c4867f0dda50940fa81b1005906760da855902c2102c01640a19ace02840ce8d630ab235f20cecd731ace0284031816107de06741fb83f11af235c41398081018d06766b3942b1ace06741358d6504c235cc86c8ce300b209b41358d65034e359c0ce80a71b9209c42d882971af2089c88743ef84d635941308ce31ae643646b380a1033a01641f78409081635dc6bc942704db01dc8a7426b99c609ac0ff8d6104da359a135cd7321b2359c0508063033a05841358fd7082e0fbc2048403081635846bb8d711af201e48ce82691e9a1992135cd7321b2359c0508063033a05846b2807704c219b43638f4d04d6160c06383ef081235dc332cf911ab5160e040858310ad09ae6b2807721b2338c02c827304e235e46b58dc904d5160e2a785530b05105e6b98d670142018c67181611fae33e42018d6d1ae2092602083a518d102863328d6f033a338c0b08d7321b20e7c1f982491ae23f247bd87470142359403f8fd31ac616c420b8d7921e209a43608cf903fe3582050c20d049235c46b78d730cca05843358d6310aa02842c1466b833a338c7e4872b0d86069c130866b0b6235e46e487a904e23ee2124c66502c202047e98d631ade338c2d88d791ae609a436081ff1ac216d4633826d0d1e18dc124936d03b51a3e67182690d8207fc6b0826d1aca1a3c6bb83f321b206742458d6d21de238a136c26d235919966b7819d0cca18d498f85b11af235cc36486a31ac51b2611383ef19c609a436081ff1ac208f46b281a7221d1b0667190d91ba91a8e9c78f4304a5199698f8227033a0fbc63385b11af216d431b823f049235946b081a3221d0e261cf940a833b35cc2d88d790712358c2a28d6f0a8206741bf8d7107f6018c671816121b219941368fd7052e102411e8d771ac207fc01f8d75075213a481c940a8ccb16c46bc83891ac615146b78541033a0dfc2bf459787f60e94a11419d872a0e246b185b11af209a41d68d731ada165c0b080631fae338c0208d7321b235d41c48d6307ee067404080c704e243bca26806a833b35cc1fb90d919c605846b88c6b28420c9c27184f1076a357c39d819d0cf6048c82f45978812100c6bb8d7100f215461d68d6d1aea0e54671942720b110be0ff81a1007e502c0e9840d8d8219fa1c4c5411af900461f98165025a0e741c4801128110e26096839d02ca1cba0f2cd6f1ac6096c02f90d907de3d4c6bc8407081a35c46bb8079285106c66bc84071ae210346bb9187065201e402f90d907de06c46b28259284e3d920dac1b5289d0786633894503ed048610094530cf643bc037411d9ada01041d4820118d2)) (q (ReplayFast.packedGroup 6 0x37ec6ec8cf58256345a672c3111c09338e286920a99c3108c84d844900a60de4198845c99a33c8415c4ccd8bf63e72634c6cd040d319e0e48530988f188415087a0988b136461fc42b211d30de3c592c49817107c7624beb8e9e17b497987a082eb0ab499680eb02e92f462f6861d0eee1ec491a871509d60c7a272d02309ca139c8c14175a0424cb40ba90ca8f23011c1a98689010d14c62f687910c521e0437c8530928b161c0e6877d0de214c63748530927f142c2dd91610af924e608b85dd271123fe17f8fa32112434c3db84e711fd24c614e861d0c6a112c07f92c709de3c5a484c2ff0bee238c78e90d30fae13bc47fc71b261d226678687cf0fae1bc4384871b11323e3a471c4b909ce42140a4843e91c317fc181829b0bda18743bb86290c823c5c37e87150e1e12f484e8899a61e3ce49964857a296422242ac7d71e3920fe2529220905f076c7da81de8fb33fac2c0411b87e6046a3e6c165031916ce2d98636826304c49a247c98206275a3e3cf8d0566040c4e247a9853a3d3a3cfc425077e4f2c22747958ae2159447988fd1212072428687950b0a23fc3cf82af0dea1e042998343069e227c480479f853623da3cac8f30392159448490bf0f0a1be490e88f68aab15549c2473b82ae05740bf84948e6702c48274731935e27fc18189d48e5f3fdc328472d85fa0c1c5e846e387920f343e646d580f23d8a365c179033602c418745c18ef2170429746c985ee087c4aa91fc8d8f4f2436d46c181e605dc0ac46b181be1a9602580968d47197431b469b8b361a3e30492da8d0716242c28ad48cdb16041298407232919ae0e48273056519961df90308c77119494445978a4a045a2c1d2cb0a61156e0c08f3a8aa3087c17b8252898f1974763448d8cba42e220bc5ed1da9102e59b8a491546363459c43ef8b3220ba1c8c59f205109d62e08eca84db18b41f642298bf62e0c13682291e8109b62fc85f70b7e16ec61f8c4704ea311459e8a8b03920abc37a87810a6609b42b38c0a84e74554299426d869e09cc136435b885a0e4422e42bf8c5e18d49ea42758bee17e42af8c4684e7108c61a4229845217dc2fc8599188d09b61a1834f216e30d2135c1930a01098e2dc9292845317e42d08a10842b00cc44c420f9402040c4ce41f38102101487e41f1a69e07c46c9813519e907c6097812919d107be5f6857c83db2d5c1d28d4c83cb377c66641e1884647b20eec2330dc60aba0dac7072661041e34d81068363036476741aba7621e6c10881758d62053a0b0c3031661048610f8580823b00dc08cc5250446045e1df858081fb0fd40ba868a81f709fc88040e58246043c8d9402d81e60562009c931127e0c0c1838938801f036c820400d8772418a003c00f1ac6356c003802d001a3d0c6b08fcb287d003600680e4801f001c12d82690f910036003802d01c63f846b34007805a03246718007001a03ec15f83f507ee003c6bb8d791ac603f470c8d6a801b004c6b38ce3040200346b140fb80260396072802c801b004c6b3800719c600346704013800e516ca15400fa87235bc1fa83f71aee35e42ad81e0801b06a401680b103ea465c2aa94471add001e006800f1ac6001c6ad802d019202c467181f91e8a35841018d6701c615646b98d5f023635ba003d44b005a045c0d586770daa356c0b58d5d001a003c6b1801301f6359c058800702c2441c6b2942f0346083a08bc00d001e358c009802d0192338c02c81191e91003e6718161024235840d0802d019202c4006800f036219dc7b381ed022e1b5408e8d67041e35940f78d5b00264324470816b1ab9045e0908d610342003c0d886771ece07b4006802d0192338c02c811700261a2a0d8c1211ac2338c01f800f005a032487780688243338c877811d1ace003c0068d5b005a338c009812102e605946bb8d5f057e06ac340874b036235bc7559430836300b46ad81651abe0afc0b98d7702d6357400780ad0156338c0038c6708a606c40da86a51ad906d602a8331006e115477441b1805a356c0b28d5f057e1a0c67141ab805a356c0b28d5f057e0324671868300dd048608e8d671ab630dc671411d801e003400980fb9ab600b40718d5f02ca0324671805919a1003e0068d5b005a032467180590402359c0718d731abe04ac0b280130d1619dc00780051eb1004e03b80751f79003e01680c928aa338a006cd5b005a03240598ce300b235ac0b8800f1ace038c6b98d5f0256004c6b182b520c200346b04013801e359c6b58ce31e86358401f802d1ab6038c6af812b1ae605c40648059271e3594131867b28ad003e671800f040608040908d610352358a007c02d0192338c02c8d5b1ad605c40078f7d0d8e1a8407d8d63056a0674009918881f7338c07d8119807e35840d4802d016207ca07dcd5b1ad605c46718059005a0324007868b0cee04646b680b11e923ec46af8dc701f6358208ccce300820472007cd6b1ab600b405880ad000e01dc03c8003001e35946b881191ac206ac9ba8d6d0242047433b8f67033a371c6b1419d856a07b2090c02d0162338c10081f31ac5047601680c919c606c403482bf28b104666ad8d6b19c6080ca218d63056a20fa07dc02d0166506c9b88d6e801b00343458f7d1ee219dc36380050026417c03581f11ada0e7c2a090431add00360168d731ab6) (ReplayFast.packedGroup 6 0x2524560891e83430a6c90e8303262646c418f8f0305621af406c81fd04b63de20cec2f7033a18d41df842b2796353a0cec19d01ca0bdc31a862f085611248528d4d01fe1b1c94283ad0a7206844fe45398c0a11720d0c99913860a7479791230bf62de20cec0e5085618d417b862f27da29ac858836106da3d4c84d86c7121e12e44fe89ff0e62408a0bace011b9a38146fd8df71af6096c0d08d61033902fe05f91c281cb05d407290a484fb274c0c389ea81cb10ac17b86350d8e03940ba93ed0c6611241b9853906c2243c13e93010bc63d2422e490f8856116213ec2f70c5e18d40ba80e527da10ac2ed8f63017e182c585844906c214f45358627269612e426b84db168637540cc827d1faa2ef40f2891327f624644878f05122d09f60fd81f504fa4db25a1c5390a7a08740dd938526d92c2e31a82f7058629ae9f6842b0c0a411c84d83610d8e158422c931508b905d6072856b01ca05d45a18b0b05ee29ac2b684c917692d0e535856d09922c62585c17501ca29ac2b682f70abe13642648bdd179212e423d82ff06220b0c5c88ddd0f9e1f5c37887090e363e3c9b18f39261d29ae2158635092a117c22d8339080615b477b48dd9e36235a0bac8dd01ca0bdc0ba8a6b267a06f45854ac18aea1252535c2f7139e05d446e89e101ca157c3178f4f267a06f4121936d055b16345148a250bfa46920bacac111ba03941e3842b05ee18d43178f01256a4c4439d93750abe145c7a782ad139e05d44f082f7139e3e3451482ff168505d607288dd05ee145c15689e108f628a44bc8a2505fe17f45a18f8f14d61f3c3eb87090e364cdc7d4930f02c605d25a1ca250bfa25e43778ec114d718fc2c6857d047e07ec1618bbc855b2c2c15686150f5a1eac3db86f10e123b0438d8a6b13892c6e14d92f894d711ec7c78a6b1636282a535ca6b17b62f7c9e08b5e855b0ab45a1896913be278c9e089aa9687189c23d8fad0c2a1eb43d587b70e123b0437d871b1636289c4bd93a513792c6e14e82ff265a3ea446b816f02e90ab631389bf1f5a185415687ab13a2259c4e686fb25f226a2585cffd23420a744d44ac18ada039246ec0e50c4e0bdc46e8b11149e15b431786330c6a145c48f8b4b15fe0bfc58d855f169217f456084b909922d0420890ba95832d2457f82ff210a0524578939122624bea46ec0e50ada237255cc2ff21a5247e21584d91a4e182432891e702fa2eda46ec2f70c6a18bc30a87ab0f6a3b043ba842b1e9e237424a83c308b1237631384b909921f2c94789968f972be458588d71685055e55c8ac081cb1f2c07284d7085618d49a584db0992136448a8fd502ae1b6c31783c310aa11741c985990b6d215630586050ae51f2e07284d7085618d49a584db0992136448a8fd502ae1b6c25c87cb0b0a0bdc2b889cb11ba3d3448f860b12b216345e187cf0de23e3c42a49599faa18bc2db491f8ae210ac317845d071e16dc17b86330b1a15d45e185e30f9e1bc48468854922b02fc8dc48dd8ae245f407f891e90ab2d1c6148b4482af039426c84c90972161417b814911ba272c2c281571e991e8e31986050ae2155c22e4157934227749d482ff266e287c38785fd10a903963e583c7085618d49a58633210a125422f8ee326f6116c2018d5d23ce182c7b885851f3e117c87586350c5e055c0bb8cc70f46140c07247a38b0a092c161814122fa36dc1eb800681cb0bdc18882c301ca050c3d18959002638420abc59f05ee3f540ab8031003e07d40ef82c3177a050c0f889149f3f3b8c7cdc62f23de15f27b8c2f70c6a4214771842b26f6117c24a84031aba043c82a935c8f9710ac3e58f6d89b2182422d47cb8c6a0bdc85283c708561b1c94284491eca12e43e54f65875a117a7b1d1b50992477a7a9c4d9129218242d391749e9f166c4a447cb8b0a0f1c215863505ee429407f86c7250a3d344e589dd13420bfc7c785710dde1f2c5104f4d8b0a288a7a4c5df00c64c740db88e90af9137626e90e88e771cec24d4dd58212042c01b426782c63752098c16302610676133819c8023036c00846c581b61b127a2c4a524a93d0e2f991f087770eec9674f2b85ee4eba756c61d1d593ca61e4943a8f730fcc3dc4f218caa41e2290c2451e51088629082209dff032c9c94efd80764e9a776c60920653b3621193b488fb188423e4ecb8c3a483a5e1cd59178517362f585cc97233cc45c84ec78cb243b2762c61f1f353ace1fb92d6808b033c0224ead8bda4b726e7c5871b9d3aae255925a9d5312bc77f4ea7896614221ecc4a707b139de06f90669bbf01447954dd5819a06326a5c10d021e014c8584d4584564e8a5abc04f06660f7c1bc41ed83da2d5c1d0839d073235120f6c1ed1baa0e9c1d18d4a9bab3a9c1d48d4283db07b47544d559aaa3a326e8c65d248d372613d81f88b8f129c1a884650b8d371e2528f6d0c75364e37f82b89af318049b04d7785d647d49574d75897a42ea6b9c58d185135c6085836b089935be6c692531f5535b68d78f1c9ad7179c81b4d698a1a4b126b3c5e90a1a161477691729acb013c8c7448d8be612326b1cf9f261d07b60f68eac835f06bc29d8fda9ac307f477e4d5f8bd217ac5fe4d5d8bde18149df85e28daf01dc36b4d5ba0da340a19dd3e1067535366958949013e42c26a3c223037534b6150911e99f3))) (q (q (ReplayFast.packedGroup 6 0x1d3c3ee852d0ad6241a324c8fb1216184e3e18ab909df060c9a0447381b211ca272d1ab19e111ce16982d10296068c33343bb93b2275c4f089950c2623ea0d0c6350c5e13fa078d3d11215039631786351b1e0bdc07880e5085618d4239860b09de0684324861d0f4a1e8c1dd87cb13520c0c27292a08f9724c447f43bb877611bc22483430f951f7e18182ff15c11f2e4d189970fbe4fb44d047a38f4a192417b80e501e213bc0d08995137e26ac30e842b0c6a1e8c950846f13a91e9632482f709de1f2c3d289da8f97192417b80e501e211cc0d0860b167e2be457593c114951e9697f89b5214a244c8ea46498e62287439889e30c6a0bdc23d842b01ca03c439884730bea13bc0d08649113227423cdd32b160119264d389e313a226f4310829d254249bc38289f308de33bc32490c31e7244b20d0c7311452286c31a89a513c211ec0d089cf0f3626ea277c4730c1617d407882f701ca1f2c39884ef0c6a1e94470883f158220d2470d09113c2273c47089ba907f187441f84a508ca2b4a41fc9c513ae24245e848358c3a2d9c5e58ad28f4b26943d2846513351f2e17b89c908e60bdc07880e50e6217d430584ef143628644da93c112e513be50e8a2909de1ec631089d089df269c41f8a0a88e703c417b873101ca11cc2778a290e6228744e88a0b0c42129490444ef81ca03c431a84730f621cc484d80ff13c60bdc50e89a713a226f43108f8f11320a742fd8f170de2457c27790dc8f631cc45144473906a03c423987b113c106860d089ce8f6318d421582f701e2125c25c89cf08f606864d281a1137511ce31a842b106a125c25c80e50bce1cc430e87b108e627fc3bb87cf1ab2163426d84d7269618bc48a91be88e71ec417b89bf24ea1f2c3d8847308de265414e88e313ab49c438289d291c718740728f1688e71ec423989948f97276c3d8c635085620d424b84b905ee1cc447187b1209a1f2a3d8c8e30c3a18d42158835092e12e417b80e51326235c17f87cf0f622bfc936899b0e0a265c23788fe91c718d441a86db05ee238c4ea84a712120efc4e149d591c618d42158835092e12e44ea88d7053a2ae43e786f1056203fc21c90a51405275617b89c891c703946b5483585ee03940a48ca50972045441a88e31ad60bdc31a89d5133e27244ed88d71f4a4cda4eac9d5214a27fa4eac4a513aa42944cd49d59212429497348e385ee329408a873111c6287425290a51415238e17b873113a21cc44f18731134e18840728731106a179c3de8707029222649b1483581e21cc451482f7194a045425c814901e20394852861d209642443bb87bd0f9e1c1c4e789e105fe4ccc99647a5934a0eec4d3479b91c62382324c6490bf6183c3d687090f36274441a89e28f371e6c93c89be8c9326a44de890f1355100e17e93908777264c47f899481e3067439880f0833b181421584c908b503c617b83bb01ca03c44c982f701ca0eec0788635080617b497389d1137e201c4e4861d0f7a3b0437d89a90536386c85583031e06259c25f84c1082e3dbc0f3864881e318d43108403033a49b44d3899f0ffa266c4ca82ff0bd62bfc7b78ed50f7a1e9437e87cf030e1c1c3a889910542386c2ff91cf1d6e0aec25f84eb04ca03c4209419d8c42100c2f6819d0ae2275477587bd0c521bec38d89d5053a27d44fc8a6b143a26d44b98fa903fa3c0a535c46313e623844d649f993a6118c4ed49d593f227d2201c6050856411c84d8a6b0a721b1c6708403071e410a0cec571053a17b4310842b13ea27e477587bd0c521e9478b86fb0e0e1c6c3ba8b0b13aa278c4e9896913b626ac94781c9060e12e40ce89dc96172c2c492897b137a15845a1d3a5144d2c2e4fc847b266e4c3c0a48f39092e4c4c25c89b5135a4a3c4d749f593ea282c4eb8a031362129c4704aff8bd61aa43bb4ac193fe0bfc97343bb85ee15941dd433988560ce21ddc6350ae20edc1dd860508560e4c22e49ff93ae12944ed491f86fe117248bc60d0ae5243e7ad933691330bf47df47c39ac642223d1c5ff060e18d4869860f09721eb4842870926bd1e764e2810311f10ce6487849483430bf415088991c3506762159085092a05243ce845b1dc6117c0de833908063bdc1d6853e81cb10ac17b863501ca0eec1db87c3123e068484b819d15d64ffc5aa83bf211e4e2497f873b275212e40a4932d01f2245a0cec2f7033a1f0c48f81a10c6a03941db83bb085627fc5738ae1077e423c9c482ff0e7612e407c87a315e2119486949ff876e18d41dd842b13520efc847938905fe1cec9d484b9029203e499b89178f461c3c3eb8b908343247c3e180e5076e18d417b83bb044e10ac1df908f27121cec9d484b9122e03e470d87a30f9e1f443eb86f10f5e1bfc38d81a115fa48a457f491f8f86039417b842b135626fc9c489178bfe0bdc0a48635077610ac31783070f361c3c3eb87930c7e12e42c68495121e117c2db83ad04960fb23e1c73113c603941db863505ee0eec398842b187e136c9c48149176e1e8c4e889bd134e1f0c514473188563db2072c62f0c6618d417b80e50856245c39889fe922f03944ea80e5135e03944cc8303044e244c48b84b91c361f443eb86ff0e36068248bc0e50856116c77186051f36163418989fc92270c0c2ff862f0dde1bc476087150c7e489c18e473189b2) (ReplayFast.packedGroup 6 0x3ff48ff83430a5a21d40de89cb0a1614fa0c5c63505ee04cc07f909b138904ce00c813301fe18d40c5909b13b611944eb418b80320394099928b0c4217ec0c589d9132a10847fe91ff10ea183c0de852b0a161eb44ee874f216a14fa0c5c635026603fc84d89d682670a842fd822705fa04cc75d90c3225a1eb43d586bd0e121bec34f818b1d6d04ce17e80ff003218d484d907f0c1a04cc482818301fe069e161814083431eb48e4418b85721b0c0a5c261034e084200cc0e505ee006415f81a10872062c0a5432d8c6a18bc27f850909721f6a0c5c62f0c6a062c17e832d0a11110e20383c4831703fc8a8862f0c6a110c51480f10246412c17e82a10bfe062c987916b0e2a1c4c3848ec114263adc23e8265841a24fa0c5c2fd0542138c0c18503097246c478680d902ca062a0a5c1a1003210e417e82a10c5e18d417b814b08860afc32189a505621bbc3788ec10df61c1c38a8eb727220b5c51485ff258e4c1470d93131f521004132812d17f5190e0d0801908720bdc3178635088611cc2fd82fd20fe18440c187ab0a063b0425c88d7134d11ce150912488730bdc00c862f0c6a110c15f81a113a2273c18184390972408a21cc6350c5e140c196c18320fd068600c82f701ca052c15f89a90c5e18d42218bbb137a068425c8991065a23744dd432d9322138c07f9151053a412c17f89b310061ffc4dd89b10bee235c23684390842040408287cf0fa21f5c3c686f10e121d7c38d82af09024c3c7d4832d08e5110e3048642857f0bdc31a862f0c0a110c15f89bd0c871344328865702f21cba15fc44300320bdc3218e030c5e0b0415f8649207e269c4bd85650ad61bdc37e8b428def1bc4492921c8c87110c0a582f703421344580856b0ae22f045d78a690392487437a86d10f0e190c2b28bc48c8718040f3850d0a960e8410344438c6a18bc97a8e030c6a18bc2219151058204ec2844443803218d4317844322d6060c284444380320bdc22182ff1351110e17b814b01ca110c4d48991136210e421b89b312ca1bdc760875d0e0e190c24090210b1a0ec4106857e8def1bbc7c681c90ad626da221c2f71352006407289b313223e3c37786f70de23b043ae87510e2a190c78e8fa90bfa26c412f842109423d2c2408443064e0f3439e47db830645aa3cac56b120e1e5447a47cb862a09c48fb47c584b603749eb8201238d1e968bc8a0a8f4715c44e0479d843215fa399c5df2205044e00d80250225006617b8019132a1ccc1dd915101fe42044f082b10df21edc7cb89e28e670a6c14e8b4c8ac34c543b943bb9b8a108c3028539075a0cc422d8565262900660d0814b01ca134400c89d711f6278c23583bb0ae2274a00cc4d113c618bc17b86350a12048c268873313c2380c09d89bf01ca052c31789e105ee134c32484d11776056c25c84e3087e276440689ab132a20244eb89690f3a108425085ff0bda0404082801927621e943d184810ec23c2c37f8f8d26c207244ef856113b91e962ff8d2c8f470ec4106912e803317fc385870d1e161bfc75687631f1a4d8424081bf03920cb400c479d9b3236ec6ca8ceb1fe20ea4a0286a68e6712e417b85bf8cce408a2a7c60d0585133e14985b6841f3b5c19f845c8297052c31a862f0a12060c27f84cf097245fc17b80e5057e056c09186330c921ccc701813b22a2153c10789d122d626a2107c4b90f3a083c4de82fd1be23a846f08d3f1fe2035c01e8ef30cfa3b4c03593d71d3e0e5474d845320860cc42b0855721c60dea107c2ff261e37c47508de11a7e1c54389807501d6083c06b87091d82190c78e83f70b7e3d6413282d08f3b10fc6de454f82b626fc4f189ab060e37c47508d3f060e17fc1508f0d1e3a3fc43e78ef30e1219f476982d127ae3a7c1068e9b013e153c2be47338c5e18d4284818309fe12e48bf8733137e1e745ad8b590bee1f6c9138fb28f3b45ac4e8473383061ccc3ce82fd218639a4514479d8e6626f455c89ba8e6726ac4f18f1513c1199e21f8fdc8227044c0a14649a19e3fe221fc899087e278a309cf01283910fe18389aa858b032c89d420f82da05ac6f0414b81ca0bdc31a814b041e45fc4d3420f8c5e264c4ca86350c66083c4d28605058a043c21187a3216d0b164c9899505fe18e44ce861f0ff645444cd85eb094213fc28484d3099e060c399906f062a4c3c7b78d8b1d421c541eb874f13323cd43ee420f8c6a18bc309414b81ca0bdc31a86330c5e199c31c81a109a6052c6918195832a14220a5c62f0c6a142417b80e50342134c0ad84b90c5e18cc31a86670c92089c0c1819501c60b14087879d0f4a0a7498782ff087e4b1c38986f31d4234fc7398075041e3b04101805902963acc32142c58306133c21190b71d9a454407f810d01ea1f2c29c87c5058a26a44df83031d011f2e211863308aa153c2f147c5853a4b1c95589e08f4b27644eb87c909c91e764df879d1b2e36f46cd83030f89199e3d2866722fe27423d2d17f1429199e14e84ff09a2133c3338a0b084642dc766915101fe043415880f50df21edc3d285e32382153e2a790428f4b17d4302860f1451199e8bc84e48c93240c47c864922fe2432324c8fb0c9218143338423208e426c3d1c5391d9a116c10a83ad021a102407a85568ccf0bfc14e861f0bda2404250850903064c3c7b786f30e2a)) (q (ReplayFast.packedGroup 6 0xbdc0c583d1138e28444b889b3274a1bf4378921d039215ac507456381ca006417b818b0a720f4450686330c6a0cd44e4861f140628642108563136a3e3c4b986ef0df64e922b1c82710460a742f68105020226d430082fd12e64e9437e86ff0de21c243d08717243a3adc288850f0cc61b64865831c8a7303944ec86330c6a0bdc099818b0a72278419a89d68a73006429c85630ae227e22b1c13313c114e609989e105ee039400c818b07a2108430f928b137e0a744ef89ab0c0215c42b589d313ba13d6286834f0b990cd63028423208e14e427a8335075a4c52281c2fd206a4e921e8c3d1003203940c582f70c6a15c44ca84731346264c4cf899d132e266c210856b1342258c7a2874d0df64e944c844738ae215ac23944f58c0a4e32279c40322624e9225fc56b134111ce3028423208e14e4670835d268d0f4609989a4848f091c126853f215a16020dac9c5261e282a0c5c133031615944d2418b826615944dd82f70266062c4e782fd12f2157c51081c91f1a1bbc0da93ac831715944f041638c120cc426e83928267058c099818b08e600644da81630266062c7c786f90f6e3af40b1818b053a188409980e50c6a0f4423984bf135a4fb438284f3093e129c4fb44f38e0a3c5c4d78585136d12fe099816307a2039400c924b2286062c4f38f8f0df21edc9148567140d10e610e93ac87a3058c0c5813300323e3c37c87b72452286400c856713d50e362f3887e8317006417b89c901ca0bdc00c8c5502c604cc0c5838d08ca27121c6c2f71f5a271215fc3312629062e21180e505ee006462a8163026618d44e3861f031611bc4e0870527da270c4e58585254226a20c5c2bf0f5a1bc40c582b0857f3aec4d4418b853626a20c2cb4f175d058e00c8635133e058c2378465132e266c82393ed13421c144cc83430846480434889a282c703944ce8019133e0bdc4c9899525221af44d3860902c60afc47a41638c6618d4099801905ee264c072899d132a267c35e89a70c1226544b1860d13220b0c2fd82fd1d761eb43d587b70e9e1bec38d8cf126ae0c744cd81fd0846426c719810b089214f4809413382c604cc4c84163826626ac31a80ff0872426c0c58163030a25bc1c68a070bf218443d686f11f1a07242b68a04871b0e3440b881b071e117c26f85a712b1061607280190c6a03fc21c909b2496062c0c28a0d12e60f4421d84bf0f5a18442dd85f91432158c50b84c3839209cc7c644bf80321bc47c681c90ada285a1e8d18b0c42179c378874f0eee3e3428187dc857f061c32441a58ee21c540c384f51e49061617b80e502c618bc0c282fb2786056c232818b0c1a00640d282fb03320b249858def047e0b3c73341a582c6182407f8465094a19240c1813e830b04140b1860908720e540c580e5044e06944b887f30fee108423284a5053a18842f3861523424a4c32487ad0f6a1edc0c281890e121d3c3af87750e360b443ee831d04b214b415f84bb1d9d0696232843903160a7407281a5234207242b68a0e834b11940c5829d034a468215fc48109e61b8c15f41a5820a040c0b18439072a062c0e481a50842119425286210c2a4a4c3d687b50e9e1d7c3ba87dd090213cc1e882bf87e21c920d2c609026603fc306801905ee18bc25c865111ee0b0c365814082c703fc00c863502c6426c0d28265943a119450541a581fe18d484d818b01ca06942328cff097a28020d2c5f703160bfc00c80ff0c6a426c14e85e7140610dc7cb86210f5a1eac38487a11d820994168416383160a742f3801901ca089c25f82bf1046287417f85f70f862ae484484c310ae243c0b187ad0f6e1c2423e871b05a206947d4825901b21b5a15fc6150316039400c84bf0d7a0a7407f87ad0de23e3431a909b14160afc49244bf853a207440f8a0d142a0bfc3e18ab9211212fc487818503121eb43db80eb0e5e053a21cc18b053a039421c86430cae040437b867105fe1f0c55c9089097e243c35e818503121eb43db8075029e2074397c7090e363dac1688fdf1f5119c64f98a15084219c451182bf857e1852338c6711e891bde21c80e503160a7437b91a10e5e283c0e489708e5f145c9f246f78cae0414080843901ca006431a80ff2136492c0c5829d0c4204cc210861523424a4c3d681bd0e121d3c16b87dd068614b437b834706961cbc4dc89b70a2a14fa397c615037a1eb42f382270bf21e8428581a50a7e20a42c5c6630b151bde99e89ec8d7b12f455c46578c6a03fc84d81331361192630a87b50eea18bc8c184f5a56e13d2321c63501fe426c00c8a03003218d407f909b08720394925818b053a1884506861525261eb43a787dd2342140e1a181bd0a5a4cf450b44398c6a03fc84d8019087227ac2348a02887318d407f909b08ca11bc4f342bfa3421eb40de874f257e4cf2130c5170bc5062e31a80ff21360bdc15f80e5138e108400c89c904c2315421c89c103160d0c338843c83170bdc0c589c30ada272c2c28ec483170bdc31a862f07da092c0c585b688730bdc15f80e5138e108400c89c904c2315475e87ad0e9e10f47a2834313960bdc28b818b267a090c2be42bf85ee2712130c63505ee006407f909b057e27120c5c58d0b362dec4e8413380320bdc099818b04c20afe23289c884c3062c09980e505ee006462a89c9138e264c845861f0842) (ReplayFast.packedGroup 6 0x4723cac5df1c3215f23bac01b2712055484783bf05d21f642bf8ee7011e34923b9c21f250e04822e3c5c70c3a27ca04dc09b22d2013499e44338036458c28b861908663c1a397c4ab22fd171e39885c68867045c1b8822305be10ca327cc010c9e305a351c4ab099a17742eb84950aea1a8a08ec01b06f24e240aa811c84c3006c30184ad084a042c89e85f309ea09842f1849b05ce3c82130c01b095a1094224913d0be60ccc1df92af04c24a1238cc01b1fd51a8e26690d08c3312bc31b45c78c3e27a22a7c52326f913e63049174864b1c6427c42978c3e3b420cfc35d25310446174815a817f346c2a28d42817b0e6c72f40ad864a0d4a031c585033d01860818cee80af07f462c402989561a8a013c4ad214500961188f6e8037015c40580bd015a006c013811111262114438802510be076414b81c3051200a2012c0570222224c05f88c710e2015c0128844805301846eb88bd056a3882012c0250c32185c405805700c600a400d91c500321dcc875845d097221242688ec911964b4c0de81c9242e23020cfc61f26a505162c285c682233f9401240bf8a9e009205dc5850a1a4862012c80f0eea02ec01281110fde1f9c05f84b10e0a371470e93ed0fca0d0c3f587ec817f02ec0128111017e1f9a088c111117d044e2fd8d40822304440898145101e050c07f84b100c64fb43829047238238741a185f522460a6c4508895240222920a2c80f09624fb438290471c3a221443983432402222a088c0250eea23640a28143033e1dd4446818301fe202c84088f12336229a012c02501761f8c21a8112804b009407f8143086a45ea012c775017610d401281130fdd009687584b900c61dcc21a8801104a1344089806300c2009400d81110fe236d46d4872f0fda151461440bb83ca02ec0568ffa8eeb202c05e80bb0ae23b7c18b87750aca1e5418191dc8f2b015c03088c5218221123bac57124291dc632e85b68ebb12c427f474d99fa1774847473d84063482397c06300c235cc8de472584460bca175c5e305d64e7a13cc57b0b0209e49cf470385fa4d8489592288d270f2c34946f79d5e285a371c07d2089123e00c8254867f123c202833e8dbf0bdc17646d787e20f2c20a8fa101111b2e2588450889f3ae4227444d9baa113235ec4b90d7a13ac49b46bd9bce13b46e944338bc610c62198431006d1a460bc819a8ce30fdc20d40f781ee340a333c56508e5195e7f185088ca3340ca0e853e8c930484203907c8c8701340ef45cd894e25ca2c5c61d0c422f1a2c1c525043a15f22b1c2f7043e09422b0c07f1bc9153603a8f688a7305f41738bb68a23199c21f89d08a1f14340e4853289eb148c2928dd489cb17cc81644c39d763b0c8e744bb8ac23b8a1e8c46908ca2b1a1a3d24314a207140e48aaa866b19542db42ad8952279a125ca09095227f2121c311255e42ca0e3c3571d5106d603b82591ef9069610f936c8317161c14481c50b0506261f4885307c904ce0998c2f0b122b72099c5870b0a2b3a072c4072325028e1df906280330bdc31a8227003204cc0c583d10a72028c50d89cf144a0a740728a09213603fc7c786ef0de21bec3838715034a061c0c489bb0c020bf420182bb26ae4e9418e8ff103d63de20d2c0ff1f1e1bc438a831f05fa26ea072c0a305ee04cc4e786210032039494a83d1034a06d45108c6712f106d60d280a305ee04cc4e786210032039494a83d1036a06f477541b5814604cc0da41a5814604cc1e882f7139e14e40c581a51442071c0de82430a2e4db49b582ac838f028c09981a5144206d60da875101ca284c210801914364a5499e856d0686407421e41a5836a1d8c05181330316289417b89cf07a214342c289fd034a25e41a184c2836b1c0c05182f70266273c29c818b144a25e49d289ba834b039405181331426006450d86350c5e0fb4835824b076216dc894859b145104e62fe84bd1e390406668831e8147173429c85630c6618d417b818b066a0f4409c8649014615c44d640a3834a040405187a2820315c44f740a385fa108414d861f0bda18049d281e70dfa1c0433986ff0de21c243d087870fae1c5c90e82b1038e0b5c75b85110a1e37cc18e810121960a1c36c86df0cc61c44051805f0b2a15320d2c57112d504e609c81230b9a14e42b180e5003218cc31a82f703160cd492583d1034a259c3fb896f12ee259414e82fd08c606d430084e50dfa1c543b893570576040418e831f03d6104c25d8fa6834b173430f85390ac6039400c86330c6a0bdc0c5833524960f440d2842108c606d437e856b0b160a6c1a389cd1396180427a4347a74a0d1c50f458b936e26a41a3c1c91e8a44fc7c641b58ac6118c2e684210c3e039400c86330c6a0bdc0c5833524960f442f682270e9e1ddc67887dd1e8a04140808347069615ac4db89cb105220ac50f8601188e14442c541a5940e27144d8829d274a1bf437882af039215ac50241398b9a158c07280190c5e18cc31a82f703160cd492586050a720f440cc810f0ca2190c09c89c5120211c40d286f11f1e1f1c0e4856b22f906960c38715034a06d209cc2f707a214e4319863503160cd42b185cd0ca200640cc810f0c861e54231818700ce4aec08181388ca3259c4798e8f12dd190e32181870c92119c0818da48c9315c44f346438ae223f22e6c53901ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c24c85e1265d126e0a9849a91f31fb411e8c7491ef0c3463748f18bf648ea471d239165d23865c4846516f9237692089b08b9b17344b648d9940a12a44fd48cb85fa2e042328bbe919326bc25389b4912b22544b748bd917a4ff453f48c789921d72462c0df04a121c643890a48fb7454410a87da91871ef47608e1b060613ac7b744cd899a14e468448c189a61d722e1c825213516f62e185bc917f1bbc37d8f028b87170c21e48bd894a25ca453ca530c7d22962528a1c910b0bdc261c885049d06c675d87b70e36130c20091db25d605a40d848a181c21a9244cd36d204a16b41e246a981220fa2283c6a91335136626c8506912b12a44b6489394fa28f20f7c1fb03dd22360fa8bed22e1222e4c1858913c92216908825090ff146425d48758166030c0cd4873895618da438c425095a1b1a42fc5dd0929215e9468a4890a702bc05984e090934ecc01b48458032094a3ffd3b30ffd114625a8451089611241ae882488a312d421385d9104a0dbc2284835895e349424a808f0861190e127864304a11f9e0428f5c8fc73c3c28447e188da11a449047db9d9a0de46e247c79ada0c7a3bcc2f724c5147e216851e8e5b1de44f442ad8fc20ab45f845ab878604822d4c3cd13e113be7b784ef0c810f361e689ed1382265c97e896a8a53108429444738cba3a9a1e6c20f13e50186236806085b30c1c76087070f2612e49c8814919cd09ae2d485ab018d06160c28b5d030a1cb45ca4185830a0bf45a78b7284c309447748642841f0b643018ec705b209ac10787c704c24292107c7db04d61f1c16c856508e618d43f184b5093a108c77686030be6171c2cd85131e4248ac1e6820f222a0b94a0087e70a1611341a189ed0bd244da3edd2ad05b11f1e13582d913da159484087c70b4a1f6c2d285c7132e27944b5858503923baa3edc5c715ee2e8c530858518cd1f1e25a84728a9f09dc1e6444f8c06166c790922b0302166c289854e85b327c43ed88350fc60bdc3e387db106a1f8c17b863504d6113c2f988c312962b242c48bf50b36234c211868f21360b642b9929b10491f8e32a826b09ca4ef442285a30fc5211632a826b277a13945fa85891592168e30485a28fb7195413589ed106a21143ed87e2908b19542c287c313c920fe1a180ff214120d64f68997278a25aa3edc2f909c91f0e00c84e48b4719542d1444f889e27c44e989eb0c121f0c79f47a3a756352a3bcc4a313c916964f584a713c913460588edc879f0f3c26883cb0792360a268ce8707a636121e7cd871d220f3c744444fa10209ae13589e6852f07146c682890f0a1b4c75a426b889e09ac77682970c06357c4f684d10b0e0c2c32a859b0a263c8418685a5018d13463ed85c70ef23c2c4cb896b039248744d6444f84d61e8c268401b8036113a2b0c01b0ac11b8e00d86e28863006c218444d8036113227ac01b09e920a600d8dde904b006c6ea42438036090a411c01b1aed1f6600d87d883e7006c0f9451f8036147a1c8c01b072103ee00d80fa9037006c88c481780364fe2407c01b2565202e00d93509013006c95748018036325a3ffc01b23c91d0600d87408ff7006c87f47f3803643823f8c01b21e51fbe00d8e628fdb006c7ea478d803641ba3bfc01b1dcd031e00d80c6806f006c01b45d980363ae2268c9f100360a5c304830b1dda09ac32a8d5f13da1f6c26885870b36144c790830d018e16962db82951305168e2cd821f0b4513e617d868e89a3171c3bc87af1d7626b2135c26b09a21e32135c29709f21694464801b04d516964f685a513ca0d44900877e8b470f3432644f991fa13e44f89249132d13e624e85d9099a37f427c426b89a240fc7a0830d04d6168a3f5c42125a91f9e29191408fcb0d444f241b98b360efc3328cfd0372175c13b8f208fc7161c56147e18952279214bc731052d1f6e25289ea8b7b429c2de9288828b12a41a881450b7616f492e87e08e270724286829b0cd2461214bc9e7052e27042b289e913a610846af89ed0b8e265c4f7871313591f0e17d8f208f1b166c91547138a1a0a7417e86010cd21e3437787130e163a1490e831d063e249c168477fa5d227ba14bc9e7052e1dfc4f489ed0f861f1e2c389828f8727c476289ea8f6b14b48d047a3a46627c23bfc6550b3616dc00d82950ae637f479d93a9275a10149ef455d8a3a157231dc59b1e810a5e2d282968bb312844f445a5896645fa294cc470a521f722a7c01b0caa13548df4297852e180c2cd8f212456060486383cda062153c9b5429793ca0a5c6038bf9181216142d285c70b363d0460284651b8d0a5e1e68585094617646af85c70c763004314870f0efe2ffc6fe93a91e764eb425c83b105f6083414b85cb05a11dfe2e392648c7718ec6fe8f3b275a0604863463b879a357c2cd83510b0a128c2e387790efe482c7b985bb183205147a08c0e879b17645fe8bcd182e1084251859b0f460f3460a8dfd27523cec25c83b105f612047899074879b128c2fc83cd0c751e8e80a87a2879b166c21084a30caa3ccc3d687090e9e1d7c3ee83cd090212e432685d726d641745b7463b8b36171c31d87a39e8230322eccbab175a2e941a88585174e2e942cd924d1e822ea2219c5170be233f43d185d90b5e10ca3d1c01b077e145c2c0822327121dd478382e306e20d7c4ad411d86de) (ReplayFast.packedGroup 6 0x1e6457f865d14c216c45698bbd112a05d2569c045267a197453085b10c1a0b0c3cc927f0c1e1eb43a78aff06862ef4463c8c7119316244b048c794ea1f7453b47998b3619544a48a60808b18348b1933d06c20dcc5f482c3008a20245b740458c1a458c28b933d06c22fa40228279095a0b0c3cc894f0b8606647078a3327f51e663068bfa84f3197446340458c1a2fa493f860f0f561bec99e837306c2145c8b185f117f2030c022817524de232493985cd164649ec58d8a1882eb2b4c7d1861f1429030e2f085db101209e41e280c50166030c9cf8bae808b18345f48bf9267a0dcc1b082c30a2e458c5fe894f006e4cd499e916915fe18341618199008a0f145c0931f177a4fec0ba40458332189c311933d22d22bfc30682c3212616342d88bbd14f24fec3cc8df71c1a38046bd8e0b04ba01125fec60d17d22fee1618b6e97f34cf48b48aff05861974530859d0b62464c7378e331b12394c74a8e9304b607f40224be9a67a0d842cd865526fe424a5b3cb6708d2171a5efca4b22a628725ebc2310cdd2dbe18885111d0129a62d785b5212642b412a4a659a5e392473f8e2f10b210ba531cb6f030929763db871b0f5a1c2452e8a69279a29c24a7caff1a8d24864908c0308da253a530d0930b6e4c7c8c94a339a6e38cc0ff82031ca635f47374a2f94c6298453286c388d21f72351c5850b0e28ca34fc1fd26ad0bf65298a2f1e5a297a0a5c6210bf60a843088f9d0f5a1eac3db87090df61c6c17e86a305a20b4c15c8ff10d3e1b0c0a58b3117ad0bf655682fd17af16245eb4a7994ba224c6664a399472162453c4bdba67e38ba517ca53264628ba5ecd36d21260894062919297a308743364bcf8fda2efa5e6c37f233215fa5e5cebf08b52f1e63a81588a9f166c32a86090d362ed42a7864c978b18040f393591b191a8e2fd82a12265133621286a30999128e50984a313f92f0e0e28b5a81770d4405d4b5f843e2e5224bc27f092d193e5af864e9783030c0ad45358bd214d25dac6550b362ed4790489991320ccc8124bbf8b360cd25dbc57d0afe148c1e2404b92a6012c2a84bb5a05e19321c4c03f07112ebe1c8857c892f475c5ec84968fb300dc1e187d896ab16ec5ad450b8a162d522a4c50d0a912eb64528a0a9753493c505440388062ea475b48e18bf217ec4704bab930a12844c34b9b86861e7a5becb7d27fe2e6a5d4c20d029224e2438d28510e12e9e4f0818714352e9630e861f18912e8e3418c22973317a49ec4b9585e62e340164b91979e30747658b70862f12e42c6874c85db0bb418b8b8d85da05f41794b8986fe40042bd4b7389562dca3f2c58913f5195e4f387e513d9065632b8194970303148f54b7d977e2fa417e8b8c96f723ac0c24b798bfe18fc6c987d096cf187430f8c34929b25341274b5f96be2d9c61c4ab9957228225b9c4c906712dbe5f7846916a32e045cc82ff06062d425b3c34b069e30ba5afc34d069e307a5aecea11a7e0e7c74f4b5b8bd247e2555caab1a092d5661d857a969f0f7431b45ad8c1216b496c43bd877a16025a6c3c120b52d261cd8e3c84df09bc8c84b4586623bda28fc51d221a147c01b4b4386fe46648494b3f98d631b46df4b1d8a3a3d0a585c03306f52c060bd8f8895ff4e3c2aa936c95a3394c0978dd8959751047e280cb1b0d10369d6936d0ae5074620681d08e7b1cf48e68d15040238b239ece470e7a389a564cd151c820e7c71f4ac79e1207fc1d28e3a9587014c1bd4aab95563832148c53d11d501a61488fbb00d102f605e8ac2958b3e8c54143979a22344c1cb8d0e9587347c68d83971a3902f605e83a5073e397205ec0bd1cc12b0601e803b000d063e069818e91d735544758d071a69216642c8d35073a34ca42cc3a110b12ae62508a1291d723ac1cb8d3095570e9470346cd8d9a082a53fc99d0942266a53ec971094225ba535c20f1639292e4d784a313651ebe7a385088b8318443d687af0efa1702294c74f0a51146e8d1836d0a36075c00d430b80320c2c47bc07f00f6094a185c0190c123bb447b830b0fda4f6c06341479cee051a51ec0d700d528764cc84a31339133630384cd0bc5281e25c8dd089fb17ec14d84fd224527e62fd86110f5a1bc494f915293eb0d7c7544941839248723e4d1090f9225024eacd7d270a16da27cc2830b6213e418e468f83f24e1413d868e939b079c58748ff840223fa4e3d25927ee071454d49c58caa420a4e1d231132d21fe28a887e828b11940a2467181ba19c2381c5f90e0526fe0658d4484eb16e413a40a187ea028208dc0d3023513362ed84cc822305f4088477385ee1dca26ec60909b919b6336857c8b8317a42e049738bce4ee24adc61d223d208e3028ce085c30b8441146d580be1b524acc05b2631206e03d881a84eb188c13a479f895e1e7a4abc0d92859003e0b4800e814305a4050494b84b23fa21c2c269070919a62f686688d3304d434c493f8c423baa49bc3d11595203e751880e926327744838187142d249e804899e924b197484143d1958a0f442378ad0899b17842669386924311a423a8956922b26c425089b2871f0e3c30591c0922718bc127490f88561324917490d95d611945734909940e129450c490592da128c4b84901933612a44cc48ff84b64e0a322c17d0c8923ee1818a3e89bf137c7f9449b82a6)) (q (ReplayFast.packedGroup 6 0x28744c889a71f2e0c0c3d587b705b21c6c4c98b310f3225f21a8c58509fa16e41a683510c7a07146b593c5008a18341618a6b0b8233344d386210ace1a3c65881e70c3224ec55345c1808a2a64573879915c218847ce856711e116ee27e85bb202e26522ddc58509fa4f142dd85fb09fa161431e85b91f3a07141a8862115362c1c3cc8af48b77161427e93c515c513f64b689630b7622542e684fd12c916ee4b185850b720e341a1835101fe25bc4b28027199a187c4b8454f8e62153a2dcc5e70b8216ec2dc91368d971b2c85880ff17bd24ee3cc8afc8183030413b8bae828b266c0a289988fc31f8458b47e58fca262a1c6c38d0b72171489148e5a10e2eaa219d1630865232e2868bc4884f14946a343bd8a460ef20cfc427033d13be30e84ee91930c0c46548c38c3a230a463c4a125c122160578884906b02ac41a42478a2e091a453c0db1db11e5617287948e2717b438942e180fa0b8240dc0e110351e8e25687a32149224e10f8f2b1bc521662f98e148fbb18f47ce81c50c3e2a8a3d8cc651986080c6534799843e254c0ba804b003e008c01386d70bbe2f1c84a46d7824219241e246a3a44a0c4a336c3511665194617d858d0ef118f613a8b551f3918665938351165d184e8438b328b7b405c480441984be106228fc6a31471142603e8081093111362c28589131510f606886d6886316349b2442f88461132072c5170b0203949b643d1a60219421b9cbb90fba2eca1b2c4ab0a110d7e2fd8f9d1ad61ec219cc59b26d90b1625c845e83770bec81040c39f063e72022c5270c1a145c99e8045044e030c1b6836505862bfc0dd833905560b141888a631c5e39246978e7f075210ba19cc019267a0d941b685f114d21862162c60d008a030c16181bb267a0d9400c8aff0a2e41941b6834322c617c4155866d17a20c4410683390a3e0a6430a87ad058a1c243a78bdb05a228ba19ccaff0c1a0b0c99e836506da17c493f8a690c1e18dc1ee8339212506ee99e801906be145c83291630be206ec30482ab0cda08645da42c58a2e4cf4022851105570bdc10f866c83770efc67e8117043a00dc2189069211e03e4a2f418592760b12061c045267a145c8b185f10a4e183406181bb030a2bfc2b682c302ea0c4411392b50c263c0453182ab06e62e2453243738a3e013c5ed8db11b0234bc09a88e4830b01140dd80c3267a05d4113860d06d20b0c28b933d0abe2e2457f83110a4e21640c28a6486731eac760858d0b622ef44538a5c8377183402280c3267a05d45fd41919cfa39fc1cf8d2e81871cc4061417592a6013c2a840c3808a4cf444c821f0a9d01162af851722c617c402280c319fa12bc2d7863708660be2061d33d008a0db4306856d02ea492c0c8927f018606ec5ee40c382ea4cf4022819106da492c1a192ef0f5a1bc43a780c30672266c4c292a713610ce621e87dd0b96267495489868323145c2f8936b0b36424c1ee87e905f20b6c34d4175a67a01141b6856d0a2e458c32e84b30c7605d46e88473067212e42db858d029630a44904175808a145c2598aff0c1a0b0c0ba8e331ca60ce40fe8e6e82eb4cf41a1804506da18ec93f860f0f5a1d3c061414b8322064c1c840c392e21f744b740458a2e4cf42b68b8915fe18341618045018605d4695814b06e60f445b58b190386248a1b9c4ab06722ef20a5c895029635ac4b5846915050ce632e93270fc506ee1e88bc916d62c646b5892306062f5a0bac045018615b499e85bd16ce2c6c57f860d058605d45de88951ad629e20bad33d1636030c2b6804515fe18341618bbd029728d4234888a8187011428b933d0ada2e2430682c322c60d840ba90a504f2231c0ba933d06e60d848b18893008a05d485280311a96048c31e927f0a2e4cf41b082790c221eac76087ad0de215b406181bb01fe12b44a7833909721e64937814a82eb030c99e804515fe1834161856d163616f40ba8bbd037717344b58d6b08de2a3a061d33d06c2011428b856d17121834161916302ea030c85281bb118f20940cc81e510b223f20ddc0c3267a0dcc1b091630376224e40481b705f24db42d793bc83774cf48b480c3214a03fc31e927f037600c46a581230c221eac76087ad0de212b431383610ada145c4a783390972052c3ccc5111e61052e4e8814b1f1e2bca0ddc60d0c221edc38d87ad0e120b0c4498ad303760a64891463da67a145c2b68b891a55030e0ba933d15fe18341618b1b0b7a49fc30887ad0f561edc3848ec10e362ef499e85bd0be2458c28b836106e6030c8b4856d0586224c56981bb0bb218f42c6909326fa116231ec63d14b20bf68e7896883772bfc28b894f03760c44529820d20420bf22dec59b0caa29820bad33d06e60d8402285170ada2e2457f860d0586458c2f8848d05f220244a785d90bc617d430887ab1d8209e432e856d267a2c6c53088590eba2ef42c6859b213e29ca022c60d267a0d0c022879924fe183c3d6874f02ea232451988c7242616f47d18a0a918f0b0c2f88029118e0be2519c8950b7a2b12464c60d058628cc464896c95a729142c48a2a918f17c40148aff177a16c44634a75895619746c74a35946a162453a48c7a6da0b8c8da41758c1a4cf416180450f3249fc30787ad0e9e2bfc1a18ad3242605d44638bbd163716d42d88a6095a74cf430682c3008a) (ReplayFast.packedGroup 6 0x149c08e82df076e06c40618265028a12d44fc89bc84cb089c0a285f71f2e1eac7608265051e2d4c2c685830a22408c79f84bd12062084228428f9f2e1eac760851113b237cc4d542659f2e1edc38d87ad0de22df497f902306260abc20081c913b60c7418f80d904be05a47c0828f1e221b9c45788ad0d1506c67c186110f561edc76082651f0618443d58ec1133e109c4d340c3876e0b7c08e81450a4e030c17b821f07de456c1de927f0c221eac3db8ec10e360d440d889bd1246278c0de835f8aa213f40498808836349fc30887ab1d820bdc113835f06e61eac76081b114024a744d841b18f563b043d6875f0de211940d884bd0842231c2ef8430836326cc40e881f1422473c4a08e1b0b2206c21b9d24b1ad6187430887ad249626d45068a191406248c28684210a5a2faa1afc9d913b612f49dd865120450d462938265934e1c6c10f82f7132a09944c8929d1339099657591cf25d61634141854e81870b7c1db924b023a030c1a889bd0bf609941af435180322eec188924b1f2e35ac3db871b06a20dcc2889023063e0f342758ea0879b3e5c3db871b204613b418f43739f2e1edc38d87ad0de217dc2f492ff06e6448c15781bd0a5617343d0843717650d464ec89db097a16fa061c9a7076e0b7c7c18611132a1edc38d87ab0df63b0408e822716a60d442b380c3121a23244718e1b25d60c7c2c8858f01b213ac0b4887d11022be49d28ece81873e0c30887ad0f563b045dd80c3084e17a459a8b2d15d614a457c43519f0618443d687ab1d821d3c29383cd06a2109e28889911be62672212c46908de280a1b9cf970f6e1c6c3d6874f0de24bfc15787b5037a17341b94351966a0d4459643b785be051408e83bf095e4ca421583b70db6423c0bf83e90122205c1c8879c862f473c18b8e1a85bf051416f811d0cba1f0a16fc145023a1834161865d09660b7c188916700323a9c2638085198a3dfc2db8b5108da052c00943638cba16649d685b7010a08fc26342df85ee087c84193390baa0bb2131c50d0cd107e610f82ec823b05143068527023a19540fc84e505f2098c382857284c719548bb8f3b0f2a2c720fcc36303f2159c131861511c21842131c145023a31142cd81f90ace098c32a85b70f6e1c6c16f84f9155e496449142df8f6e1c6c0a2811d188a166c0fc856704c619542db84f91535098e84388f105bd07e61b18145023a31143068527041e07e449b86150f5a1d3c131897f1246149c45a426395420d4455141f9a49618342c3908703f22c6413143638c76047216fc5870c22109c84387ad24be1f7430f8a4883f3161c3088427210e1eb492f85b90c3e0d3c595411d8c7a05140fc836305be18443d68527099a188425a9329084a1c14847844d0972148c8118aad023a3c1a266c61d096a1df42c392a524be4a4499484250a163c1c9c4844d06de055438c41f986c60b7c0a281f90d863c1c1a1898f0b0e184c45285b883f30d8c16f81450a4e13340fc862192fe26044c48987060643da0fcc4af077e4ea41f481890162038430682c303b607e45de8960899b18742c392a501850d8e2fb85fb0c423e0a16fc145099a0d8c2668527028a197427282f90cba139448b93ad05be2c72266c145099a19b4361cba90c221eb44c7908724be187c59e466d9f2e1edc38d87ad0de218740a284cd084e497c32e84731ba2060c25c8c290b1a16dc141832114622abc4a08a9a899b197426640c38a0e030a31ec63d134d14be25793290b79099630887ad04ca17a44e88a0b137a14a450a450b896a10941df879f0e760d0c018850b0a5d18f6843898e8c43421c55a46198e3a3fb21b1c3631b8910c69dd843122dd16f61df81210ee617743ba454f8b06190a266c4b3077e34947e78188889b33f4847858d1825109e4728a7e86a30d3c36142d98c3a187c545414585b2051408981bd124626ba16cc999028b05140898275837a24aa0a2c2d9134e26442fd8585028a044c0de827506a249b47ce43518be6044c0de923d0c7a268c2668a1c828b051431d899e85b3044c0de85851f2e1eb43be853706861bc431c88ef22360d44365926c8227011416c811313f50e36153842683431f5c8e74113889a044c30c81a105b2011493b89b7199a0e3430f80ff214a283a0d0c5bd089a186408982d9008a108c50b89b70fca188414d80190f32385c75d89cb0a9e241c23781a1144627b438493091ae208344a646218f6e1c6c3d68709136e1f9400c8799279a272a089c44d0c32454407f82d9008a044c4db4619808a0b644d045c180321232226c5c1089a011416c88d91342285c4db8a0508ca47fc7d1861f14461cc450745c1889a011416c88d90b811736788920d1f5117064db8ccd1ad6187c511872f141d11362de82d9008a17042268019142e26dc50284650c2a1eb43db87090e364f344e58879043e13f414185df25d64dac51145c185b201144db87e50bf6006430887ad0f6e1c2438d93cd13960f0643c83c1010a00a21e0c3c112a6177c01186d68b7b011416c89dc8b77006417c44cb9dda2f3a1e0c55112a6425483d88791036007c0be8159276e192426583c110bd13f683d923710f10d462c289011ad619b42dc42d985b213f44d785fb0c221eb4378894113310b6627e8585278a0d4416c926d0e5e287216cc3510b0a13f42dd93c50b7a))) (q (q (ReplayFast.packedGroup 6 0x204c32e875d03e216fc280442d83e219743ae8dd10a021464235842d0ad644d429085bf93ce052c4e1452183e2146423585010cba37443ae84ff085a18d42908b150b7e2fc2216c42d0b9b14f41ba45bf8a02197427f81f10a3211ac31a875d1ba216fc290c56b0b620dd46a881db09f2340c2908579167d16fe280865d09fe07c428c846b095612743ae8dd10b7e173431ec56b06e91736216856b17e910b621681ec8b7f149c2df834f0cad16fe29383750b7e44d40a545bf837a043c6e18dc119da0ea45f987eb056511ae4d2865d0eba07c46e885010b9a11ac07885bf13fa0d2c4f845bf91b6052a235c65d0eba28240f889f11ba219743ae84ff095607c42e6863d0a3214041a588d10b7e1d4c678846b0296254231ecc33184e0d2c60445cd8cba13fc2558a130cba1d7428c84ff0a0218f42e680f08c7b12742df8753268628222dfc1bd233d146628c863d144214046e8865d0eba07c428c863d0c9e223c0a582c90b7d193e6e8865d0eba07c428c863d13e2193c1ba8979039238e471d8573073a0ea42a98d108c7b07c422f842d91d21814216845a8a3315ac6e8865d0abe07c427f86350a0216c44f885191cee400412a89a512f20ab40e1898c8a3307c429f851911d2451a0f8c50103e2374431e81130ae21736419814a83e314046e8865d0eba13fc31e810f022618d432885b109f215c42b381fb059207c42e646518cba37443ae863d0ada043c089857101e214441648da68c7b16c40de865d09fe18d43ae8dd10a0215b489a828f03b615c465484f90af214840a5820d0c76158c16483cf0c7a030c4fd463d98622ec45948f1917a9188601e903a8c2b124c9be45f787520e8474e45bf821e0dd4089864f01e236ca288ca3b0a222acc94b8aa88a232a445598adc8a0b34947728852855706043f941758a2e087c99e82ab022e05d222cc5ff05724c0c3c94407a54e0a247cc4385873e1412156cac903eb4f1c1d4839d1a2107be2b5856d03de01144f841ef8ada265c2b6856b13e2101c29d853d037a15b434d855f017a1eb4378838503ea0acc0d480ff0066009c15681ee83eb197429e855f0be2075417b81f510e600ca1c2c69b0ada101c2d281ef070a41ea203c56d1382101c0de869b0ad615b42af8f8d0df21edc05e89f0880f15b44cb40bd8c223e5c05e43858bb617842b6855f123d03163d289211b7102f62fc8c1a80671a6c2b5856d0abe031429e80bd00660b0c1bf88eb0e5a07be4458d6b13e500ce2b582c3044e031429e869b0ada157c1bf80332422184c0f782ef8b6208f49b64033844e031429e869b0ada157c1bf829502ba02c405780b3078a00cc288823585ee087c92241ef8a22057673d8e491cfa34bc736804104b60e6c1009382817b031429e856b0ada157c1bf89f1017a03964dd8a2503ce25e2062c69b0ad615b42af837f008a4cf48c980b3080e419c062817505862fbc2df8e831c9239f46978d8117b603441cf8384818b4cf42b5856d01ca083402280c503de4c6c199939b02ba111422c415da326426c3169205050625e45098973134a26344fe81c30469031699e856d23264e6c0ae855f06fe03148ae82ee881f2ef44bc40c581660314317840e82bb15b42af837f02ba4cf49cd845e8b9b2ef448c415d8a7617342fb803302b2057405792110c270bdc0d2821f0b6209422fbc3c50dae2f022e6cf3d20da499c1e24505958201aa135c80905e9034e255849304d61412037c0d300dd16fe7188d351ca23a3474b81ff152916e606f921086270c4c9fb8b0d03862afa2d9c5af0c6d07be0f78bd88aaf114c2ab45aba12a177c09044398bda486a033c42325320d0c0f08c4b1a9e067c3828a8d08722d046088a8d12ba019c62581c90f4e0b24686443981fe239c4128b410cd614347ec8c4d08722b6a2bbc45508a63ba22aec54f25ca0eca2a8c87f0a7d033e06781b48a9f0fc41e487be87fb353c83343458d3a1ca41fe9407068914b6020806b27ae034c6ff452b94a62952294cd3b073a34f2291c01f1615142e6e493851bf113f698b8bed1bf107d60fd81f5271602c426144f9918a130a266c4bd1e3e33c21b9cee906e511b61b490b683df15dc2bc930c835306a40f744658bda2932187c1a9061d113629185ab16bd10de2d3855c86a30d444c4443190ae4a340e28aa2884f17a425480ba879b161c1e644038c3a2d6a1e6c1cd16b50ee629184ba876f38dc71c839f072d0dce88a894c86a312944c243138a4e271a056c72101590c3e5f691170b6d0b866a88d0284d7038c37140cd819a1ad2006c26b00190b7e469857d044600da147c03521b509962c38bc28343100c67e870f0b1a06820a2c2f7043e21e42a883bd00f6024c404880f1702206a08eccf70db1030e0a2811d0186144c32a826505ee087c4499031061a0ee45e74265818604740d8c6550b361a6c26f84cf061d030e08e81450a4e0b7c1db80c30be612d40d8826507de49fc30887ab1d820b8417d828f062619bc1418879037a248c4d989bd027226e2189c11d05be0edc0618527028a06c4132828f0be612d417082fb07de49fc30887ad0de20c4c5b4894114e10c4e81184bd13b10a3e0a285f3096a0b8417d83ef24fe18443d686f1051e19bc1418879037a248c4da42e1843e0ef417b877920f60bc42d982e0851f2d8c4a08a6c84cb) (ReplayFast.packedGroup 6 0xc72a80df1bf613b40708e451a2e148406480b31bb233e43e686b70d661aec33d83450e9614b472686711c96410c2a98e56814f003c2ef85db0bc202c465782270456029a001c00f1ca2000c72582cf1a2e4f5c33b86810d3a1c743a58e531bb2033c7f88e491bda1a5c07c8da9026e37ec0afc6c108f6124c1d98e4e826f13c42a784f71c9d000e728800307ee0fcc27f8e56814f0bac72140039ca6345c56880031a2e376472880a71bf6033c353874b1a01033e0078ff102be37b2053c00f0a4202cc05780b10f1a35fc77f86770d3a37647f885391bd9000e05980b1015639240018d7f014e37ec3fd8e4504ba033c0b88dd8819f345c01d8073001e14840648fc5177a06b486b40a79c92345c0b380031afe01cc2908e510192016401d8e53014e3d5433b869d0d160c048858dd88007148472880c901c2037c68b8e451bf60c6c0b38e53014e000c0c740a789e204dc7c38f54801f394400780a7195e0fdc1f983f11cae3934727845308aa4602053c0cf1afe394c68b80df1bf604dc72884f12076033c6bf80df1bf6345c72881b51cae029c726811b1bb1029e0538506836b00140018e531a2e033c6bf80df1bf604dc0708e4504be104c6ec418f80b2255c1a840a79ca6345c0678d7f01be37ec09b8e5109e20384722800f0a4214b433e86810d721d2c3388e570a52029c0c7831b1c92192c97840cf9a2e2b440678e4b042602ac059800f016206d46fd87fb1c8a345c72985211ca23bfc65086770d0208ac38e874b1c863d5c72b85791e52393a067c213015602cc00780b1036a37ec3fd8e451a2e148416780cf19410cfe1f88e4e842702ac059800f016206d46fd87fb1c8a345c03980590972148472880c9195a0f1c1e583d507ae0f4c7278e4b066618546f682131cae0fdc12f82cf1dfe19dc39b868b0b2a164c0b692cc859f2b4468b4213878e003c72883cb1c9e0f4c72583330c2a37b49cd833f091602ac05980b1036a37ec3fd8e451a2e148465785790aea390c2f182590456191c16782130db219ec5688efe859f0b2c16784971c9106d668b803b1ca6003c2908e5109e23d5409b86790cfa3ddc35c82671bda10f47258387078e0f2c0da443d9a2e394c01d85211eaa19e47bb8e751ca10e26727847b07e218641d943878192021a142cded036b4e74727400f9ca23954007811189d2394a067c227045e08ac7118e4300aa33ca007ce511caa0fd429081111c9a003c6bf83891bf6038c68b8e450076005c72783cb01fa10f41428f50802f0e1c0718e4500e639441fa8521019215e47218259002e1b747c88dd8802f08ac12c805f0422005c3fa81b5019d0e2668b81691ca20fd429080c901660e243a38769082a0f1c1e583d31c9e392c7e39192871300ec290867b08fd0e1e72b83891c8a038c6fd805f0a42394423587bb0e8e1d0c1c387670b2202821c3c5211ef60e1a235cdfb00e6394429088a6871301cc02f8e5107ea1484064825f0ce21d0c34581b582e63762007c1111c9a39540078e4f1a2e394472a8389036a392a1c4c54f0e8a1ce479441b59c9e0ca406f8dfb02d20384722805f1ca20fd429080c90712390c3fa81b48713013c72780e11ca211ac1c4824519e50e2668b8bbd0712388a235c3291ca20fd429088ba801f39441fa85210192106c06f8dfb00be39441fa85210e8e1d0c7bd846b0cbe003a088ce550a9a044472785b91afe11ae070846a8b7339542a685b91a2d11ae2358e448b730444727846b1c8a038c2dc446b84be09642358e568b73044472780a51ca20fd429080c90b7219dc34087670e9650f22dccdfb0076148423f41119ca20fd429085b90e8e1d1433d87390222391407080e31afe37ec68b803b08ff3d5472941119ca2097412f82591c92395c7218507076611ec23f81111bd916e62908e51019210541e58d7f01c24744722454d9ca239541fa80a91afe037c2948d171bf6394429080c90a9a04dc729454d80b21d1c3a1867b001e000c03545298a423944064841a8153394472a83f50a4203240398dd900b605cc0544507813e392a07ecd170076016472280731ca20fd429080c901620f2c21e84151ea2089c1158743177a390c2a680fd21f237b41748e4881531a2c054874308f610541e383cb0a0d14867288e530a330ea468b45079dae393a27fc09f1c99127e650822b08d715e472143518e8634020d0c49d03421bdc0619091215e0d4428388bd03421bdc061909111ba250437a87811b1a159448441a188d62eb446e9213249627fc28b81a108664b9a235d213188a492a1a8c01906a106164e189e6824f049c0c244698bbe1a6c172936a885b085c128437782aa1f620f8c49f1ae9064e30e9268817b15ac107402f8c0217f45c9401d97de2d742fb8528800f374428081f1085a044c2dc802f08d60ddc0c98007003a370c6e583d313c900762d8802f08d6197427f8dd1085a044c0de81f10eba14042cd8599003a052c3f08da10179007631a807f003a02048ac8fee8327140432e8dd1085a044c3ae810f1a06500c0c9802b07210dde6e8865d085a044c0f8875d0b9900be32e81f11ba210b4089875d0b9a14046e8865d09fe10b40f881130eba00bc0f684ab1dae11a42dc81bd0c1a0ddc1e78b1f12462dd2234c60d08d23a2c1bbc14b059100be00e802f06ee23a40f6446b83e2)) (q (ReplayFast.packedGroup 6 0x394c00884e3059e3fc43538ef30eb619f423b84351a2e0b3c03e40178012392c00b8e551a2e39441fa80ac802f05fc27b802d1c9e11ec0048e4b0022138c728855d1a2d002672880091c9a394c1678003073a005c3a3867b0076393c0298d7f1dfe345a029c3df0d49005e0048e4d002e01bc729839d07e6014c00884e3059e345c06b80a5082a35fc1e38eff06fa19f43ac853d022611e2037ce53073a0fcc1998e4f00761d1c68b801109c6035c05280db082900ee729839d27d5005e7268e53073a0fcc00884e30006005c199819f1c9e419c6bf80d100dd005e21a8e4d1ca60e741f9801109c60b3c23b87550eae1ca43a3936f1c9e117c264840526fa46541e38d7f01a21052004cd171ca200246bf803b019e394c00884e3059e005c1e383cb1c9e3b5c81d83f50992395200bc2cf1ca60ea477f86810e9619f435c80cb0022138c20a83f507ee0fc472a8e571c9e13dc040849f1bda391413380171bf5002672982cf00061a941ef83c71ca2393c1f88d1701ae0ea405287470e8a19ec39c800900d5033e16780e701e637646f6816b019e35fc7c286a70e96345c052ce5100061a94729801109c6035c1d480a4819f37640798ded02d6039c72982cf1f0a3bcc33e8d171dfe0ea472840ad8022138c16780ac814b0f1c1ef833f0829021e06582cf1dfe021c33e86611ca9028672189bf1c89022676b8456808f3bfc065903c802302847258e51008e376400883f3075a3932008c0a11c96014c00880cf1c9a02940b5808881b70f2c6bf40cf8142392c1d68046814b394c7288047072a0b3c77a80a50cee28f468b40a58e521a741c180151f09002600483b4810f036c167803b1dfe19e433e8f770d72021c8738267078e0a12050ce531ca2011c1ca80a51caa033c6fd80a11bb102b69eb86810e9602b43df40a182d2036c1fa84e9059e038c05084c508f603dc6f68ff10d4e1d2c07040f7859e03cc0568159082a05f43a389591c921a84184811e81c7036c3b5874901c302b420a40cf9ca2029472a83f51ca613a41678dd9019e05cc6f686c108f613143b48d170cf64f5a067ce511bb20b3c7f88ef30cfa4f5c68b40a5819e37ec6ec8e51059e345c9eb86770d3a1c740af80a4819f37647288e5309e2036c0238395015a033c6f680f302fe13dc1c48158819f394405680471ca613c406d8395059e3fc4353874b083902b600183c707a61a946bf40a7818627c2023ce53002244e40238e4b1a2e0e9c053820f17ba03fc5e48b6b163202ae14d88bf22a5029e00891391ca62c640238e53002244e45e485511ca6004489c80ff195e06f415986ef0df6340c07b80f510fe479c5b5922317b9011e0238011283902267fa8dec80fb3bfca0b8d7e808f011c72682cf01e637646f68ff11de6345c1678ed31ca1011e0298011195e3e2ca0e80f5008e1454886404786622d0a008ce511ca6011c28c89eb002239340448331088e11147288d1701ae394c0238dd90a320b3c0018caf09e213a46fd8e55081205ec98a8ef700fa37b47f88ef30cfa3bfc8db8d7f1c4601ec2bb85c3032d01f6029807d01e6200408a40899a2e39447298dd90a3210d41678e4b21624f5c33b869d014e13c404440a7859e4e549eb4011802239446ec8d17059e3b4c08d8ef3011337ec7f886c11bd900467298e5107e60e041678003227a376422f84db09ae031c12b80111bf6345c06b883d1f9a37b2023c0a71c9a1c141ca8e531ca210d416780030d4a35fc0238e4b06b2345c76980891de61d64727847709d2395430a8ded1fe23762023c7b9008e0f4c05640a78e0a0e547288435059e000c1d68d171c9642c402093d71dae1a9433c8e4f079e1c8c05340a9a7ae0f2419391bb0cf1029e1938352814b3fc46f6408987420ca41fc88bb1dfd01be1e58eda80b30344a068086802f0fdc1fa8e5710163952007c3d30f21000e0448cf9002e35fc68b80e11c8a000c72a80891bf6394429080591c86003c1228bbd00de40ac340405980b201dc12c88a6801f005c6bf8d1700b2038472280031caa02246fd81691ca213b41fa800f0bbe176c2f080c9016232bc0db822505d60b946f68e4900ea0c6c7af4017800639540448dfb1ca213b41fa85210192005c20a87451eee021c01d8d16802f39441e98e4b002e394405983c70796464c72740898006395400780b3015e02c43c680e31afe39140528da901521abc04482270456029c7218ded02de06dc11280eb200902260548687015e02c4059878d1afe345c01d80171ca2032482986930112392c72783c7232502a60528da9015e02c4059878d1afe345c290867b1dfe04d472940a5815e02c4059878d1afe345c01d80170006395400785db0bc2148472880ab195e03d43608ded02de029405481ad10520c8c0ef81d90a4e14f41138e4b07a6414c3448354815302bc05880b30f1a35fc0398d170076038c7228e51000639541fa8521177a388c77e8acb045e19e412f82591eee395c72186930af2393a052c0e31c8a02bc05880b30f1a35fc68b85211ca201440298bbd1c46392c77e822f1f5e414a00bc47b1ca2000c72a8111026e37ec07180cf1afe000c72a8171014a02a407e8e4d002e393a0b8c0c91ca214840018e5507ea13143b58749083504de72880031caa0fd406484ed02d23764262876d0d7633d40c640cf9ca2) (ReplayFast.packedGroup 6 0x4fbc04a40d183c62b1a05dc5e90175033e13f84ce819717ec181866e81930a9c32140c59aa20562059d2f7171502b617b81f881533bb432a859b09be2f3a052cf21246e2efa051c5a711a5028619c820d03761a6a04dc2f70526085c261409985ee0a4c2164097809a05d204ac4b50a3502460e48289128a1b32047c6f1128102263e4899480b312d433340238966420a008c65d22c6008c259856d00b202242db911d0ad616340a5808f01220db46b2853d07d215e46e881950972032404a82c9021e03c4008409598520b2408780c4802336b40088daf1f02369a048c0590be2008c259865d0c6e145c29f8fd11dc1023e32e80230be212cc00c86368113022402c85170cba4cec78740898be2008c259865d0c6e145c11f9418810f0ffc2a2914e80b311cc011403389f6001c2db402380464c8428b8023264e00cc25591b5169a034a019c02300b2145c0198649263d00ce28b83c523260d04177853e8047016428b865d26f202240198087078a008c1a080970c25021e28b91630be200a48da815305c62eba019c0870cba157c044863b13aa0d949788032810f19742af856d01120dfc28b9379277e01642b5863b011e275497882c3010e0a440f7408f8cba157c2b6837f0a2e4de48b185b70b3e15e407d86e303e6451417a408980b2145c090809b0cba157c2c081fb26f215b42b582c3010e14f479e83cf072623ac4f24087808a103a03ec4fb000d016628b80590a7e157c0d4863b0ad615b42f885bb05860c4401480330b02424c98390fb044e01f42af85f116864f8487a800680fb0c445bd815c80b3145c32e853d00b24cec022863b0ad601f4269939b21260c645f782c3010e34ba03ec5170ada157c5c4845e80b317c42dd802880a73c1c02c86590b5e014c1b88367014615ca029c07d00b2014c32e84af0caa4ca431783bf093606240598fe702aa022408c8036811301642578053077e062405885af0cb200d44fa833106ae0cdc2b9885524ad01f625780590cba1954994862f077e01f43a6849b044620d41c8405980b2014c21981da80b310cc02c40878aaa16c400191a912f1016602c807c81072a6451f8a2d039a296a03fc34715262b7c0e18b4680fb12bc1df91271272165c33285810afe0ddc0a985dd07221254047850480df067c4244059877e12bc02c863705c61b6a02cc053095e174c2f9906902aa01641f5941d116a090202cc5d320d2055402984af0bde01fc0c4808f2752088c02c803680a712bc17b8053077e126c0378637010a01f412a824f012215842db407d877e12bc17b806f0c6e233c029807d048a349203ec0850baa0bdc8ad82510dbe02443bf85b680df197432a852e80b3071c2b94053895e14242de404d8a2e04840ea81d712aa0f0c01b4047976e2e043bc404383ce000a01ed3bf011100ee25991d2805f1434132402da17e1e1437c82af0b8a14c200bc3a91c5500562e292c28023369c6d7820319d1003e2fc802e80132fbc7024003802a37ec00183c70022392c728800f005a393a001c2cf1a2e000c1ca80091b5200f472880d700d61a043a5800f2702393a008ce5300060e540048da91a2e00f40078e4f059e10ec0548e508007345c0018e4b00220e9c7294011859e002400190a11b52392c729843b0286251a001ce51001e393c00b809f1cae0fec68b8e530752000c72a84e90021000e01d80151bf60024001817b0286065a01dc4e31a2e39440078e4f002e027c72b83fb001236a401e82cf2076394a008c0151bf6003c72780091b520b3c01e80d7002201ac72586810e9610541e3802d879639dc6bf40179c9a003c727802d00764dbc00b8e508077003c727832907f2507c395402d9ca20f1c0078e4f002a37ec1e583c91afe39dc7254017873a394a00ac00f1c9e00541f88e50802b394c0048da9059e394427886211a2d003e00780151ca9003e0048da9002e37b4075800f1afe394c01683df1ca2392c68b80d70d3100b60078d7f000602640048da9005a392c20280171bda003c6bf8e53059e000c113803b004601341e28d171c4611ec1d381311bf607cc12b82191c86068c10886d90cf64f5c728403b801e35fc0018096805b003c0168d7e803f007c15490950129005e0078d7f0102000c00a8e55080a124c0bf80c709ee056c018801f01f2025483d821705ee1dfc13891710c85005672980091b52345c01e82cf18e23942007ce5101a200246d48043059e394c00b8e4b074610ec73a800f0d0e005408340179ca639440048da90086005c72783cb07e2146402c40179ca639440048da900860b3c00b8e5509d20fd481d8d16802f14847298e51002e37ec27880871a2d005e01d85210662345c04080091b52010c1678eff008e0f1c76b861508f6005c6f6403b9ca6394406880091b52010c04182cf1c9a0e741f98059078e0f2c7278081066600ec6fd80530c2a4e6c6f6847b1a2e005c1c240539ca239341f98e53073a0b3c72a84e908361d0c1a28dd880770fcc0048da900860e7402c83cb1c9e0f1c06882cf09e21b143a486b9031a099c0b48ded0c2a3952016c0031239005e0048da901d619dc33c86ab1eee053c001816f02da395472484050e821fbc0504011a7ae3f0c2a740099bb2394468b801101e637b40048e4b059e40649eb40118012392c7298011074e345a008c0171bda)))) (q (q (q (ReplayFast.packedGroup 6 0x20340388077110e21ac03d8eb7009a21b2090c6f1008e235402281bd10ee487444d411f80e601dc9fa40e18e7e038440c410da45220b2070c07900e616141ed409b81361ff205cc88705ae22c205ac85d0ebe1bc4370807500f201cc03b81bd04720abc31385890b9622a42439307077e22aa03dc07500f201ea04dc70923e501ee43b907310f5011e40187fd101a011c3fc87f7053601cc03b828903860772023c831008e02d43fe804700f620c432980b90bde01d403c881f103241cc3b087651e161c3c16b8807210612dc401921d037a0c2a03dc047210202e440f807500f21ff440c88030fee41cc3b08f0b128201ea023c047106d01ee008882a808f01ec413809b0ec6011a04dc8310cb602e440f807500f241cc40c84b101c1011e401807b104e203405c88310e1a1f5404d91cf05ee087c2c6803b008d01ee05c880d106e207c03d8802817302e439888368173203408680710b7a205404b882b017220c403c83ef105a0f642b88810821b1ff4403809b0e121c5438586ff1e16200c3fb921d0bfe1a7c7d440b990620674413409b80ea01dc40382d5101901ee181807500f212147ca8df280571834009401d843e1dcc2d586450afd004e2e0801d0056004c211800900aa11742ed845f2506111c940801910ea3bc422686c68027002400e802b01fe004c0b884231b8a066409d90b1023e026c06189ed00f63a2c1e7846f185500ae161802a813747845d28a21021a026c4cf8b8b017230b2086cb93186202e45a5409b813612f4509409b9376026c5ea8b110173161495c409b8bfe0c0c320858513f900ae0158009003a4a0419b9283088e00642f986370b5e15ea015c02b003a05c400484231b8a0434858811f014e01ec04d8ba5144227f46b393a91449026e858810b022602e40ef407b9dae23aa015c01d02e20024649809b2506371403d89ed0b4a00ac0618585172101ee004807b1c19026e0098d7b003a00247058e0d079600ac03dc07b1c120e74707407b9c1a015470383a31c1d01561989280805727b40618bf6803b45440b8800908464284852801d08be00ac5c0887506623b5c1bc8055022601ec3b98bee80f7384c50d402b88be2d1422d401da2a205c400e817b02fe06040158141021a367c7078deb1c0a3734094843f21a900ae09f82c6803b42940b8915109c210245c08f890012428439381590846112c245801900560de402a81130af6177c859801d0b5100ae19b857a8027004c0b886a5015e0024211802b1b8a42c443492c080571a94004801925022d5c19b8331091a117c21180091df20484438401380f605c4004842322a2004c16390a52142026c015900f009e214c01b833108c215ca009d15102e2002400981472141004e0cc8013021a2aac053c0a713d9004e0cc807b0e4e403c027906716ae00dc9788337066246cc47e81910242004a0b8c03d036104360af80c3126100f600c85f3007a12d43f4403d8be6182421187991dd200f425692a30ffe136201ec21f00120064211803d0c5a112c2248b9511324a042ef8333024100f610f8609003216b44498bb7061a38645e5803d0b5502d600c8653016a13942d693bd0362087c4498e19176d03d6130824e81c300642728009119e208a05ac6092719026e1fe90a0801300642468171016a0b1c070836b06b20da4382801922b600240cc8931013602c639885a30361026e07a8809015a02c404d40f582ae3392004c70502e2030c0c780e106d202d416391e10332057c70780f5088e367c08681b1001104360af8199187a168c1638dcd025225444a1893512ba257c2c288c281eb02d416380c301c200641b585f3213618dc086865501ea2d7c004c3110011063e06180e106d200648ad80b5058e0dac1ac84ad214a4ef432a87a3033204340af815d09b603d412190b3001105c607084230c0a0eb422e40e18ada428407080b50f4d0386823862d016a186c05a838f0e0a428407088a1108a07ec858821502e23b5c69441719142044c0b840e18032411c38290a10c5a02d41c7824f04aa07ec35880e10c360b1a0b8c2c3144a0f3c53d804316ed02d605a8705216202e42b6801922b610bc1c583ae817300d40b840b5831e12b42588197016a02e49f4851309c2175c9c641978ae2063c22381a706b2108c6b88705031e12b40b88037088e12c443a9193032e087c0d8819f0af62c047b2419f9dc624cc3994197803216045db84f910163b8a0b8c52502e1063e1ac8369003217cc31b915b0b8616bc2c14171843a05c20c6d26b03bd06261db8397074a2d220b8c57d088616020b7c8eb236623f20b6c9271329057e5d3890a81f703ec4cf415d89224ecc8f1844a82b74e3c6be824e82ab07ec0d98dc90dbd054e2158ebe829f108c850845d057e116a0a1c6010ede19a4605854a826f06845ad41358b1a15f2098cd510d0900ae0158726823f127422481a0823717a4232411983a24e5a08ac84f1a69044626e9436820f0a6c9698303236207f422c40fd8c5214d437c86e881f73e344e4402b806200ac228852281f30a6c793915281ef14341e640f18a1a25040e4915681d717b420b893f0c520a0c0de870f2662093a073c585094e319a071c77d039224b2070c1e5177a23ca04bd163012d003605c800c81b714741dc40c1816e030206bc0530371034e07a8d02812b) (ReplayFast.packedGroup 6 0x2db40558287051a163c076808681ef10844ad4027839217f405981e705360c0c0138b6d24c202ac07b8100804f0c0c14d85fd0a1a17a488292d10f9e1f443eb81cf03821bc43d086ff0f161c6c2a3915301da4c4c18f832b024a059401341298bd218a437c87770f9e1bf42fe850d0cea473c8a9830326263dbc0c980f781da16442c78125021900be4b5812913da03dc54e808f0b8e00ba07bc0a70ad6023c2e389ed01ee260a094c56b014d04864f980bd817a029a047c997011e2704053856b13da0a744b58627240607248e5408f8242127405385ef0cb2023a090c9ad12d6029c090856b13d9048631380f1052e2c0a053c0a713e226b402281bd1246265a070c0e1018604a43068121058626dc50f89dd12ea1c0c0f384070086272c0aa898a8253038406189a08243038409040a58f6e1c6c30480a48243030c4db863b0ace083c21286090bf6183c3db871b014a030c4ee40fb854e1c92003c64b000d03ae0899207136d0386026812081671c4c31180f081430bfc00c80ea812f46c4573408782e60382026c04d0166021c04b81a50c2625542d1859f242202bc11a40878166021c19c823d177d021e2b580b3037a15b42af8087144a02844e789e1145217f48d28f190b1a083420640a18ad62694043c56b0142157c05981d5111a06f42b681290f661eac3db87351d821c6c07d8993058649fc001813d12c6265c4d3846f00ba0bfc7d4930f11ae130431f80d904b608042768087075503ee09487ad0de2248c7c689a8814315ac059853b037a157c008899f139203ec37786f90e0e1edc0508129053a28945f38c4f261217f48d2820d026901360a080b30a7a051411e8245009a09b42db4145816614ec2f8857d204a16c42d983e104a10506059853d0c6a09341f6413d827a290a08acaf103ce293a059c115016617c400c848f267a16c42da8b4f21250456059856d0be2145c99e909907c60f7c12385b3212502ce2b582c30abe02cc0fd85551afa244c2db40b38ada0044022856b0abe000c0598979000628940f38b7116ee104408a413fa54e43147d54017839a005a09ec9cd15c504862b593550682157c2cd83390a2e19542f886090d364dfc32682770ada4c545da8bbf05860b9416d8f0f10b218dc09083dd028205ba094d27f0c2103363138321063a08ec0b380cc824317c41e84027804e4042043c027010d047e01384188223009c7b0410d804e104a073c0271f2103860138f5881af009c34a40d1804e1a3205cc0270cc502d60138ece8137009c3e04091a36604f4485408fa106260a03bc0110ae501c64cf901f139100d66a4815a802f161c29840158a4e01dc0ed8565086200545438077002a28dc038850d00f6295a00ac63900e60ab400a8077263e18e40398017072a194c0b18393006a13f471380d11a2901c600a828300ee2ce45518587217e1e143698a491d6a2ba200bc01500ee18e403983950a4e15942d881db263e07d41c9837f067a15ea00ac0770c7201cc2938565002a2c2455181db0862102c524878505121b4c00b820a802b0244286863900e601dc21880710b0e42fc3c187850ea21be40478123002a4b0c31d85cb05360a7c1598b8316c2295c7a2818b01ce36ac6b7408f80ee10c404880710b0e42fc3c286f90a4e076c160921f1c522d841448a5680e318e403b8a370862149c0ed80910a1a01cc2b2850b1562023c300807103ce1e242a583a11c4d025632986030bde0442048c565167201dc31c80730a4e2f8c56b81cd03b62a1c0488289002f005c716407b8b0e073491640798ab637f203bc6031042132c2cd8f21030248aa00ac623002901ce50a807300eb27a42b88a1280e701d4107860d0ace1a3c06182c300e501d62b689e880e72e146208043150901c60f3808f039231a2026c57907cd00ae6418c53025e31da013c0270f5a00aa023c30b0289009e013802b808e043402380c30abe20aa013c7fd004e1c2416b86f100564874448402b8e120b5c0138047037a011405c81c91081009e013802b008e044c37886e1037a487444b811f10b5009e015804d00e2009c1b681da804f0134378880d00e206f415980ff055e172c01586e100e601dc013807510ca41dc42640758ebe1b8403a807900e601dc243862704721fe2038c04d005601c41b7933d0dc201cc03b882b1b9e1fe2038c0710536011c02280470186228a038c04d0f563b043788071056203fc8d1807b0bba10a42ec82df0446163440680470186228c8e7936b11d901ee02686f1056203fc80d402b901a01343db871b0de201c410f802b077a0d7c17b80710b7a01ec10f81bd055e0a6484a8b8d018900ae378804d008e00ac03dc175037a0acc15780ff0532025404b86c8809b2064026807b0ebe01d403c9073102a207c03885bd013501ee03d80d7037a03843fc807900ea1d7c83981bd0e121b84406807300ee08cc1448839108e213416b805301690386370880d00e601dc43082330512212a03dc07b0dc2203403980770ff2373c8b6883881af0114023407b8ebe1c24406807500f201dc46a88cd20e6237c06b805311da0b54458404d8dc2011c2f3807300ee038409084a9009a01ec02288670b1208dc3bb82830c3a2efc476407b8dc206f408f87f8809b0f1c03d81bd009901ee0898046809b0f1c378804d243a200a026c75f0e12)) (q (ReplayFast.packedGroup 6 0x1407a40fb800a0dca07bc005067503ae00285568053001401440e7800a1fa2070c00504dd035600289c48197001449240c3800a20a2060c005098d02f600293a0816b00149cf40ad800a4dca055c005204d029e0029300814b0014841409f800a200204dc0051e6d023e00291908117001488a4085800a178a03fc4392572020a03ac4af0029011601c802f00ea157c0228f3d168614f40f64075809a00e2036c59b060901ae06c80b480c30a6c18186f280af11c4017404980be152a00ac06b0022283c035865d13b2012402b85e900c22cec00a8ae90aca285459c861d060617fc0348b21143a109c27784b1165501a6002808e80c32764024805700c22a2400a8a570aca285416c8a87025229f402c890480c3015c50985651422005450a861d00d6018402480f1113a319c48a806914950126035806d00fe012403a8587166e2f845c28473150a060c09f407580da01fc03a862315462b545588abd10c600542b28a1515ae009c51b407f80da15ac03ac05700d62b642c3807e80db015c0368be5011600140358585010a2f4a036c00500ae01ac03a806d188616140428c2680eb15ac002806b00ea2cdc2c28b21010b0064263407580d601d4042809b0aca31045c38585020e281c612409b80d6026c03a408580d601d4042809b800a01ac5428a570b0a29dc047c32d098d0216311881d141e009c4d94075889e2852039c34f005d015e035801100ad0186030890280d3114400284c708e6052c020406180c202140354061933a01d4034802f00c21c14089827513ed0186002807500d201cc952898700d6138c1148a012492018424e89251d49022e2b58be080eb01a403a407f8022310a036c01100d501a6036806b09c62674509822908ea183c3d6874f00fe01a4500915f0b9611041a780858022283a03fc06b09c601b4509822908ea183c3d686f1133a454407f9153136501b60358e0302460b02035c99d00d615ac507806b002a285430e85ed00da1be403f8629093a199c0d0407f80da1bc438a86ef0df63b040358015142a18744ec858713660a6c18185ff1c36473c9898f03063e0c7415e840102e609a406c803f016a009c2c9406d936625044b8406b941a284c02b899d0ada011401781bd08de3ff44d94023800a008a034c1031401015e0618a0e80932e8c3418587159900e601c80c3136d00c6292803104460a9c07d811723f5010629280310042160c16f82f88073030c4ee85fb007202943084039818600e4511403f8e221e5c06b80e700ba0ada01cc3030072032c141865d0d4500e606183030bf6184481187ad0f561bc47608a17097a283c18b80eb134100ae06c8169016900961d1802e800b0b3462e809f075a001466b8cdf0082009465380ab0492015c66e4025810a330c04f8567072a17c431581db061e089c47f8cb8800b027c1d685f10be6022c0028041007e0b8463f40058116027c04283ad0ace24a431585f10be6009433b869d000a076c6a8830f044e00e46818085005631f464087c518f50016002804900af021431585b70b1a029c25c85f10c6617bc2cd8579049e1444614807e8093001404580a718f232140978ff1279e323a012c09f072a02142f885f300d6048c097802b190e04c40478048800b021431585b70b1a027c1d6863107ca026c034808b010a027c49483950be217cc01287470cf60014035806d024600ac0988056800b001401f409b814e12e431885ef0be6068453a917f184101a604f85670ba207ec2c04025810a027c49483950be200940ed8227000a00e4034809f072a02146609415197d00e604f8395010a026a002c63107ca022c04285f10c6600e40028041105e32f466a8cb319a6322463f86b107e2096c097810d1929026e65e88ff196501a647f8cb5282a32da012c085013e24a41ca85ef007e015c01280ad00d250541618cc880d3027c1ca805700da19fc37686771ece1a746458ca3196a04bc7f8894b19f6324465d90c9199d009604f8395010a24a401f805700da19dc7b385e5197a314466a8cb3193e334c64483f104b623fc67d812f01360094034409f813e02f401780c107420ea466c409f817a00bc06080850c5616dc04f93dc818302f401780850c5616dc631839d0746318404f8c5e817b319405380850be217cc06a840901c2330c66b837527a60cc47ff83c718e62b0c9288c8d1906030405e8ca681c3504401740d599b600bc1cf8cde8183156402b406981aa01a205ec22f024d02b60428cc118b6092465f40ab810a1ec2053c5cf0ba6116a02bc0a700ae315c1008c9880af080c02b40a7810a316c64d81ff1955023e10193688093021464d80d500d604bc642403f807e317c0248c56807f010401f8c9e810b02143f385ef058617c42f981db193a1444189808301c24bb403f8303198900ee2f584bd01ed00be053856513de048401780ad13a500be4e980a70ad627b4017808f0b8e265c4b580ab18ce00642c2803b13c902ae4cb80a70ad627b40e480bd00b2030409180ab1359030647e8199021e061413e8d9c817b029c2b589ed011e171c63385851172009c4d640ad92d6029c2b589ed037a0a3c4d685411a92079c00182c1024602ac1818659005e02f409a82c508b20a641508af720f602b497884bb018104d64748393179a41242db40ab83ce498496880b3020e) (ReplayFast.packedGroup 6 0x94021803880af0024012806700ae383a03dc00322a212c4766807b0b821974460875d0f5e4fc410a8ea7032a05741f4905125e21dc42bc826a811f0094163800303860c442dd80950332023a04ac0c100f500e601c81ee811f057c702407f91ee087427a825307be160202ac02503a200f4021805503dd01ee02180090fb501be0218025002604ca02cc02503ba010e2af8042801315b42b38025000607943828009026607bc0ee803d00b2032430e80c5107e01fa02cc1dd03de143438281330006100c0b8405583ba3bba012c571004a18142b2814e804b181476380250032042c211856b0c0a199c02c915b088e03ec05e842f08ba253410f80f6804b00941dd8054804b199c012800301fe15ac316849d00f612d430f851f0b6e163408d87bd00fe3b045288a43239e28fa012c3bb0ad622d401280558006108c3028f5d263e199c03d809508b500962b581db019e15ac0ed84230ae21814037873d013e009422e8d0f00b20152037c4230c0a02b4047809b016e01bc41240cf8ae2344c72080a91c72111c33340cb8b62130a064c17f01e2063a063c07d0102205a062c5e901f9005e0d381a9030a187400b404395fe15ac0f280c50586010c0a240c58ad6068a00ac07501260052017c39d005d02ee1cd802e816b0e7c01740b1874200ba032c065005d02a61d3802e814b0d2401740a3873200ba04fc3a9005d0266231802e812b11ec270401589320052049c3bf0029022e1e180148103135c00a407d89b6005203dc4ad002901e6215801480db037403640638bd2018a037c60b06b501b61fb811e80a71284266403d80a600f403c81b500da182c2119151093a1474053806f01164eb203cc07900da182c029803d1b8a108c766915103b244f4487905707861474053809f10e101e6029803d1b8a108c1b6846d06c22dcc0ec406d80a600f4036827903b101b602981e100da07940f7850d032e052c03d814480db014c2e0803c80a7071c01e909703a900f601e81b9036e06841b68f06807b06dc0dc805303de06dc0d081b90c4e059c0d1814b03922e6c3d4401d973e338c5cb4011960a2c9c5728297153d00360a3856b1499000e001856b003a22d40018571001a004401e8469012900f60018571003a15ac0ed82ad005d000e34d800d1b92000a01bc34d005d00ce7c68166803f161c0cb401d8a2602a200dc9b712ea079c50f40038586039400140118c1201b4790818121ca2efa006cbbf0ace168432a89491dda144c2af856523c207bc006863b03763cec00a861f005e0a0c17d80790fda04cc0ee8eef069a00ca006cf3b002209c403c801b052a00642af915b001a031a00dcf3b002209c43038dfd00364eb416d80b508a610da00dc5670aca039c79d801104e200bc3038dfd263e157c0ed81dd27524eb4051848b0312114c07582e5016900462d08334800f001c10f8011007a006c00e804d0025007601e93ad03ca014c0eb8047037a01340f7850d03722d6a00dc007043e0bdc03e84e5096a0ef402380a5003a0134018801b01320bb42f0818c80370bdc018808101260f7c01b801b01e6007a052c295219901f610f93ad0c4607941618dc90006017408a804d03de16140d2818502b2009c0d64007800e01f40ba81ef0162045c0528011043e4eb40f2807d02ea0bdc12782832096001c0d082fb006607bc0d080bb027d01f600380b1000e087c008804d014a07bc08b807c814b18740ad407d83de4eb40f2850d037a04da019ced50349001e0238033043e001c03e80d301230b0c048407d85ee15b40298b8d018a0bca019c033009a07ba019c02f00a6005410f8011275a07942868033027e011c0de85330f061d44964819c80670d3c09f4011843e00cc03e82f70196004412780a51aa23aaa052c2f7019101f6019865d0046087c4424033800e00cc0c0850080530bdc014865d004600441e2828f078100ce019865d019e0292019c01105ee0c3406f915b0fd9001e0bc800700664bb432a80d51d6201f427d8ff281bf182426a40a585ee00a432e8023002208d46a883c08067001c0bc90e4800f001c0bc8033177e134418a4033800e05e40cd80df0ac5001e019865d02f21f2c32e80070b6d00ce32e80330149045e2c2819e807300e408b4071807201c20f7c0391441039601c80e4822b00e408a4091807202420f6c0391215057e01c815e83cb00e451241dd80721442033c03900cd076601c84a283af00e45d241d580722ae20e8c0390b15071e01c824a826700e409941c380722fba0ddc039187906e601c9294836f00e493e41b5807220ca0d8c039174106b601c8b76835300e456741a780722ca20d2c03917a9068e01c8978833f00e44fe419d8072286a0cbc0391319064e01c8b7e832300e4546418f80722a5a0c5c0391715061601c8c3082ff00e45c9417b80722d620b9c039116505c601c8b4a82df00e44f041678072273a0b1c03914cd056e01c8a2882b300e453d414b807226920a3c039149d051601c89ba828300e4540413f80722822022c2e923b100e60228038826b0d8c9d685990cba4c942db41318966166432e87e30b6d04be25c8129987e0052022c56d0089006e25a934d0035049e17b821f0062190a090c4b30182032c2dd411792222692089c34b005d01c6038940f133d043e6a7801281eb07b41d7802e800b))) (q (q (ReplayFast.packedGroup 6 0x4e02180010b22163c00985410035004e181829b171e17b430e8f030026116437e86ff02d21bc438b921d063a0a2c118877709ce00cc42881230221000614d85910b1a000402a830325f21bfc38b831d0506011202ac0430066048c0f385fd0a8218e445b8abf0b0607dc0028b9d02ae35e407c86fd0de21c2490e805527624d8c0df821102d60472002c77920fa0bdc10f800b170217742ef85d711f2001202acabf0c7248740de800b0622055c6ed400b90f21de483e821f25da177c63a40018002010c5374001853616442fe830300aa016c000800b013a0af45b686ff03a61c5c35f86eb063901560148303053617b42c785910bfa18740158f032626150c029c0510972013438a87a1083e116a026c31f009a0c72028d16b236201360b2806a805719cc37f87d70e2e3c7418f802b0639012e286829b060617f400982b908b205a437e87010dfe1bc43c387171282152c18e805f00d5005600a8303053607340e081bd116a0b04091804b2362386c22c8f0d22d61f3c0f5816501b21bc48a98cf70dd5012e2868303009a012c18e404d89720a6c2ff85ed0c3a1c543d0841f0052116a025c303053617fc2f6828310f2259c02591cf16f224f43e781eb02d21bc43848c4708fa06ac076915280970a0c2c68045804e16da020c00913ad00ee020803b013e00bc69d40419a7a3a740588ea0807b00d43cd8b12807734fc05a8e9e801f01d400740399c8202c471e403796a201cc0ab40078cb6001a014c605000d009e32c80068023004401380371d41009e01380070a7205f43028153010a006406d40278022266c01384e30c724bc4348831105962e0409182fb132a26444b180291c4a1af47868de9257a0a641558efb12f900a60148df4804f0bec013801109c6066447a899b08ce138c0d0816d1b460c940444027804e004401bc99b0053006404c4027804e18e400a941311ea0c441658b8125e204ec07f80110052379c6a98e1f02ca00dc6fa82dd05ce03cc022817d0fe2340ca0b8e6b25da09ec7208d91045a39e408c8e64806f3fc40778150804f504c013403385820052014c05315ce00cc2ff81f0804f23d401b8027007200a46a98de700762b8c15a8e65271e39ac01e82f50dbe03cc6ad8a9b282e39041168d90807b17842ed80d301c239041018e7880770c0c4c8403991f6290a014c007004e00cc01c8010804f23d401b80111d42258c01380991335009e00380290ade01440ed828f03be44d40134037800e004401a8ea1006e291c01cc571013100de00a813b002200d47508e11097234f401b8e350052080c04c809713ad00de0038617035e029c68140299a7a001c71a820303fe39c472c85691af900464cf80070aca268c4ca8007133600dc01c861d00d20044014856b084e2932014c007133600dc01c80690022196c0f38043000e27542b883750226397a008c007065a196c31c8a4503ce15ac592801113aa396418892f11702087c01480cb0afd00e6003861d15c62bbc2fe856b15da109c5728dd108e612e40c187c6806f26440038035060615940038b0f027a00645218037153615ac58681db0626355c46580b11c8100de003865b027a00644cd802302aa2c14089863d1cbd00d63ef92e28067275c1818ae6806302d471f40279012086c36f40258aca001a00fc4bf000d00662b88006802f005c00c8d3b01523a7a00cc0a3017634fa00bce9b1a7202c474c4015a272001e0048006801f024c1f4400782de005c001800703a2052c01e800f02ce02840ad400f802a003c2c48196801f003c0cf4015801e013408b81ee801f000c0ad801902960a7400782cb003e07bc3138025002a07949d693a9041a0ec4049807105a212f4386870f0ec61f5c8f48480804b006417f816e802b17f40a5800f00320b2c00f81ef0b0e009400a8f1d0f9e1f5c37887090e3600cc810816f063a4c3c0e081c91ee900560a484b9002a12f40ce40258bfa00640a5829d001e0b4c38787d7033a04e40978f1c801f0064165800f024201dc09a82210261006600b800702cd003e001815b002e00640608003000e0c440e1856703ca003c01a802500ea04a403e9149006202043f6859f04320a02012c1e5003e07bc311802502e606c40b1817b004e052a012c1e5004a0a740a54025803e07bc2868037004a062c01d8192806f064401d81408063024c09486a9018d0096150862503ce35e422c86fd097211f4094401f809a005a003c00705ee087c1788025003e05dc048401f8ef216749f383910fda007c2b14025800e41ec01280470095009600480d2803f087c36f82a905ee0bc43b980af011a4e640458808802f0514001814b0536065c0b7815b06062e3c0d14013853617fc0804009804a00240f68031003e010c16381990026057c02b4009804a007c00c8017008600242118013021e227c1ae810922b6215406140318b82007e02181db002f009402181ef0012108c001803d00ce007c1a180372532005a00fc00300ce0164012804303de00f400f806f1dde14dc30e85c50f0a42a40b8401f804a00e402181ef00ce016421184b5113e0d748a485c3003e16ec020838d0b1a16640f1809b03ca17d42868549217a14ca00fc025008607bc0018031003e0152033c0250072010c009801911ee043c44f807f08a100e601282c7011e01ec0cc815f1bee) (ReplayFast.packedGroup 5 0x160c69d81f70021004e021800d037a00042a086390b1a005c5b280830b06002c0fb8311156e004a00bc00d037a000431c81c9010615042c68583001607dc188803d0025003600680190c72010c89a81db0a8235242c68583000a435c1888017017e002401b400d803200a402185411a2a003468881f70366028c0108d0f001202aa00ec37f01b615ea009cd3b0023151468c400d9a161514688400180320034000858d00862c3443785fd0a8218e4521813d00222a6c2c1800503ee0c4401a8af51af21c0472d8787199600bc72c4011808615041138d57119607140ed80bb016200247138e3b27e607da006c019000200342c785910066048c1818011257a05840f382890e2e1b3c37f820925f20adc03282a5010d004600480430c3a2934523858700e6109c5cc8a4500d20682006c0010b1e16442c680110bfa00340f383030a8218e401981230086222455288830b0600140fb831115f6396c279850305423c8c1468459020213ac0884011860600042c785910bfa18e42c685270bd214340098011003a016c0268715188e009a00ec50d0a4e0c0c2fe8639003a00ac15d82a1004f20ec52080051455007602e801c8023143418185fd03ce004402d801d80be120a008c01303ce0c0c00882b70bd2143400e82a1054a0a8c0f383030b1e16442fe8009004e152c3c4878f0f0e1d3c38d87d3063a0c7c70d828d030605a408684b901ae049409681870eda131467885011405009e014838108be117425c807922d646c470d8165021a0a343e787d1025603443af86cf040e1ab40e5814d0daa1222008c1e700520c0c00085fd0e0219cc37f87870fae1c5c6658e1b063a0c7c1c084b902d2002422b807900c604e40368010803b17f430e87a10dfa4be2009c50d00520c0c2c785910bfa107c2e5801303ce4be422c870109721e1c9f18cca8027172c18185fd00260aec380802b0f0e01740244013883e00a402d8f9300a100062c785910bfa18742f6829b000214340098029003a0c0c025805d03ce00ac0299312803b0a6c2fe861d0bda0004286801d0f421bf415e80b300323ab438582630dde1c7c00985270b2218e42c68a31108600145298a5f05720aec9d88f8d1f1e07a42a280e9041a08440e7857f0db20ec405c80a5065d0076020802900260004286861d0b1a00742a281430ef6009c02ac50f12d1007620f80290a1a0a6c2fe85410c3a01540a1854b0ef61e3c33982b905f60c1c00e801911a64d2202ac1e712d10116139921c804f002400c807313ad00762a08ce3003a1de455d4013a47e00062c680010026010c013822705360c4c53782af03ce1bd4368914d0409)) (q (ReplayFast.packedGroup 4 0x2c0028541003626dc14d80010006288a000c00126b50016004800512de002400289d7000e00444d84007800a000c00740058006002c00b8103020a00540e480130a4e20144de89ab0c3a17f400091a5084e26a44d780070b0e25fc00285b1024d001e00489af13560724901802d0f0a0684252871b0dca001c011897f0512033200bc00b002a006428680730cd500564b280138032002c03985270026000400b801d0efa24bc00a8054803b000400b87cf05f9005e07187891ad1004e039850d000625ec0e480448017258c005801e802300040f38303239e2de43e885c9186d002e0058003134d002e293800b132a00944c891cf0fa21e2c6b489a2801f0024505400d83920034968400b804a000450f800112ee00044ef800b0002268c006c303000225040e481070dde018493084010df605a412f80d9007e164a005c001004a26e2000c0190086002400089650002002c006863901ea0dd4007801102ae0c4401d400f8002002c006800f002303d448d8047010600e404f8030801f1634469800b001a18e418880f500760d0c1bd891b006a2d4402781c90a1e003c01c87830942108404f9164801b150400c858d0039002e00c858d0a820074021800d037a000431c858d0022002c04140118c7200040068013062215042c680830a56) (ReplayFast.packedGroup 1 0x8600040018025143d000e0028025000600040058007144e00344dc4007800225da002c001004a277a000c001000a010c4ee40018086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28979 : (runProg 6 (evenMask 217) (s28979,get4 s28979 0) p28979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h68 h75 h78 h84 h90 h91 h96 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4062 u14 14) u78 78) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R (R Z5013 u14 14) u78 78),Z976,Z976⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7434 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5155 u84 84),Z1177,Z1177⟩,⟨Z2316,(R Z6150 u104 104),Z2316,Z2316⟩,⟨Z3359,(R (R Z7737 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z450,(R (R Z4741 u14 14) u78 78),Z450,Z450⟩,⟨Z1558,(R Z5339 u90 90),Z1558,Z1558⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6774 u68 68) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3577⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4924 u14 14) u78 78) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5472 u91 91),Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6992 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4092 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5045 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2089 57),Z5716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7490,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4346 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5198 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z6374,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R (R Z7787 u104 104) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),(R Z4787 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5365 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6814 u68 68) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z5519 u96 96),Z1827,Z1827⟩,⟨(R u120 Z2856 120),Z7075,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4135 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5074 u84 84) u90 90),Z1105,Z1105⟩,⟨Z2160,Z5823,Z2160,Z2160⟩,⟨(R Z3234 u64 64),(R (R Z7557 u104 104) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R Z5246 u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2411,(R Z6514 u104 104),Z2411,Z2411⟩,Z3495⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4828 u96 96),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u65 Z1704 65),(R Z5401 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6853 u68 68),Z2613,Z2613⟩,Z3677⟩,⟨⟨Z873,(R (R Z4967 u14 14) u78 78),Z873,Z873⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2942 57),(R Z7147 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5103 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6002 u68 68),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3319,(R Z7613 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4650,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1479,(R (R Z5313 u90 90) u91 91),Z1479,Z1479⟩,⟨Z2451,(R Z6686 u104 104),Z2451,Z2451⟩,Z3528⟩,⟨⟨Z705,(R (R (R Z4904 u14 14) u78 78) u84 84),Z705,Z705⟩,⟨Z1746,(R (R Z5435 u91 91) u96 96),Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z6887,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3737⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4989 u14 14) u78 78) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,(R Z5626 u96 96),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R (R Z7261 u75 75) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4069 u14 14) u78 78) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5019 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z5685,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7446 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z270,(R Z4292 u90 90),Z270,Z270⟩,⟨Z1193,(R Z5170 u84 84),Z1193,Z1193⟩,⟨Z2321,(R Z6202 u75 75),Z2321,Z2321⟩,⟨Z3380,(R (R Z7743 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z470,(R (R Z4746 u14 14) u78 78),Z470,Z470⟩,⟨Z1571,(R (R Z5344 u90 90) u96 96),Z1571,Z1571⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z6789 u68 68) u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3591⟩,⟨⟨Z778,(R (R Z4930 u14 14) u78 78),Z778,Z778⟩,⟨(R Z1791 u43 43),(R Z5489 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2792 62),(R (R Z6997 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4097 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5056 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7512 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4379,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5206 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2365 62),Z6398,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,(R Z7799 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z550,(R Z4793 u90 90),Z550,Z550⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2566,(R (R Z6829 u28 28) u68 68),Z2566,Z2566⟩,Z3642⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4952 u14 14) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨(R u117 Z2863 117),(R Z7097 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4150 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R Z5080 u84 84) u90 90),Z1113,Z1113⟩,⟨(R Z2183 u108 108),Z5837,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3256,(R Z7588 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z334,Z4508,Z334,Z334⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5252,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2428 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨Z599,Z4842,Z599,Z599⟩,⟨Z1715,(R Z5410 u90 90),Z1715,Z1715⟩,⟨(R Z2635 u52 52),(R Z6863 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3692⟩,⟨⟨Z879,(R (R Z4972 u14 14) u78 78),Z879,Z879⟩,⟨Z1925,(R Z5588 u96 96),Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z7158 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3879⟩⟩,⟨⟨⟨Z162,(R (R Z4254 u90 90) u91 91),Z162,Z162⟩,⟨(R u7 Z1148 7),(R Z5114 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨Z3325,(R Z7669 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z389 1),Z4670,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5319 u90 90) u91 91),Z1487,Z1487⟩,⟨Z2459,(R (R Z6738 u28 28) u68 68),Z2459,Z2459⟩,Z3546⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R (R Z5442 u91 91) u96 96),Z1752,Z1752⟩,⟨(R u116 Z2700 116),(R Z6891 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3753⟩,⟨⟨Z932,(R (R Z4994 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5637 u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7284 u75 75) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4075 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u53 53),(R (R Z5031 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2041,Z5691,Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7456 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z289,(R Z4315 u91 91),Z289,Z289⟩,⟨(R Z1207 u56 56),(R Z5181 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨Z3386,(R (R Z7754 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),(R Z4758 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5350 u90 90) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 Z2522 57),(R Z6799 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩,⟨⟨Z791,(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),Z791,Z791⟩,⟨(R u107 Z1805 107),(R Z5501 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2843,(R (R Z7027 u104 104) u108 108),Z2843,Z2843⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4115 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z5060 u84 84) u96 96),Z1089,Z1089⟩,⟨(R u121 Z2126 121),Z5752,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4399,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5214 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z6411 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R (R Z7843 u104 104) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z557,(R Z4799 u91 91),Z557,Z557⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u52 52),(R (R Z6840 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3649⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4956 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7128 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4165 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R (R Z5087 u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2188 u108 108),Z5923,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3260 u125 125),(R (R Z7592 u28 28) u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4548,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1469 u30 30),Z5270,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2433 107),Z6602,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3512⟩,⟨⟨Z625,Z4857,Z625,Z625⟩,⟨Z1729,(R Z5421 u91 91),Z1729,Z1729⟩,⟨(R u116 Z2643 116),(R (R Z6870 u68 68) u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3713⟩,⟨⟨Z885,(R (R Z4978 u14 14) u78 78),Z885,Z885⟩,⟨Z1936,(R Z5597 u96 96),Z1936,Z1936⟩,⟨(R u121 Z2951 121),(R (R Z7197 u75 75) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3883⟩⟩,⟨⟨⟨Z194,(R Z4266 u90 90),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5126 u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2260,(R Z6082 u104 104),Z2260,Z2260⟩,⟨Z3337,(R Z7700 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),Z4730,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1497 u125 125),(R (R Z5325 u90 90) u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,(R (R Z6743 u68 68) u104 104),Z2472,Z2472⟩,Z3564⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5452 u91 91),Z1757,Z1757⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6895,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3759⟩,⟨⟨Z943,(R (R Z5000 u14 14) u78 78),Z943,Z943⟩,⟨(R u7 Z1981 7),Z5653,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4083 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R (R Z5037 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2054 u56 56),Z5700,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u116 Z3115 116),(R Z7463 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4330 u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1235,(R (R Z5193 u90 90) u91 91),Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z6350,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z7769,Z3413,Z3413⟩⟩,⟨⟨Z514,(R Z4766 u84 84),Z514,Z514⟩,⟨(R Z1605 u91 91),(R Z5356 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2541 121),(R Z6809 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4941 u14 14) u78 78) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1820,(R Z5511 u96 96),Z1820,Z1820⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7059,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R (R Z4127 u84 84) u90 90),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5067 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2149,Z5777,Z2149,Z2149⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),Z4469,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5234,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6434 u108 108),Z2401,Z2401⟩,Z3472⟩,⟨⟨(R Z572 u28 28),(R Z4813 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z6848 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3663⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4961 u14 14) u78 78) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1900 117),Z5559,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2938 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5095 u84 84) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z5978 u68 68),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7600 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1474,Z5290,Z1474,Z1474⟩,⟨(R u107 Z2439 107),(R Z6634 u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3521⟩,⟨⟨(R Z647 u78 78),Z4883,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1740,(R Z5429 u91 91),Z1740,Z1740⟩,⟨(R u116 Z2649 116),(R Z6882 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3729⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4983 u14 14) u78 78) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1945,(R Z5610 u96 96),Z1945,Z1945⟩,⟨(R u121 Z2956 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5142 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u43 43),Z6114,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3352,(R (R Z7723 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4737 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5333 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2480 u64 64),(R (R (R Z6759 u68 68) u75 75) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z5463 u91 91),Z1761,Z1761⟩,⟨(R u117 Z2761 117),Z6900,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3773⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5005 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7404,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4063 u14 14) u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R (R Z5014 u14 14) u78 78),Z982,Z982⟩,⟨(R u71 Z2016 71),Z5671,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7437,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,(R Z4289 u90 90),Z247,Z247⟩,⟨Z1182,(R Z5156 u84 84),Z1182,Z1182⟩,⟨Z2318,(R Z6154 u108 108),Z2318,Z2318⟩,⟨Z3372,(R Z7740 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z456,(R (R Z4743 u14 14) u78 78),Z456,Z456⟩,⟨Z1560,(R (R Z5340 u90 90) u96 96),Z1560,Z1560⟩,⟨(R Z2503 u108 108),(R (R Z6775 u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3578⟩,⟨⟨Z758,(R (R Z4925 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1787 u43 43),(R Z5481 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4093 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5046 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5726,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7491 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4347 u91 91),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1250 57),(R Z5200 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2356 62),Z6378,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z7788 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z546,(R Z4789 u90 90),Z546,Z546⟩,⟨Z1659,(R Z5366 u90 90),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6815 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5521,Z1829,Z1829⟩,⟨(R u120 Z2859 120),(R Z7077 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4140 u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1107,Z1107⟩,⟨Z2161,Z5826,Z2161,Z2161⟩,⟨(R Z3235 u64 64),(R Z7568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4492,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),Z5247,(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2415,(R Z6518 u108 108),Z2415,Z2415⟩,Z3498⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R Z4836 u96 96),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1712,(R Z5402 u90 90),Z1712,Z1712⟩,⟨Z2626,(R Z6856 u68 68),Z2626,Z2626⟩,Z3689⟩,⟨⟨Z875,(R (R Z4968 u14 14) u78 78),Z875,Z875⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2943 57),(R Z7148 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4221,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5105 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,(R (R Z6010 u68 68) u104 104),Z2253,Z2253⟩,⟨Z3321,(R Z7614 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),Z4654,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1481,(R (R (R Z5314 u90 90) u91 91) u96 96),Z1481,Z1481⟩,⟨Z2454,(R Z6713 u68 68),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,(R (R Z5436 u91 91) u96 96),Z1749,Z1749⟩,⟨(R u116 Z2695 116),Z6888,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3739⟩,⟨⟨Z917,(R (R (R Z4990 u14 14) u78 78) u96 96),Z917,Z917⟩,⟨Z1968,(R Z5627 u96 96),Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7273 u75 75) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4070 u14 14) u78 78) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5020 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5686,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7447 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4294 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1196,(R Z5171 u84 84),Z1196,Z1196⟩,⟨Z2323,(R Z6210 u75 75),Z2323,Z2323⟩,⟨Z3382,(R (R Z7744 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z481,(R (R Z4749 u14 14) u78 78),Z481,Z481⟩,⟨Z1594,(R (R Z5345 u90 90) u96 96),Z1594,Z1594⟩,⟨Z2507,(R Z6793 u68 68),Z2507,Z2507⟩,Z3593⟩,⟨⟨(R Z779 u14 14),(R (R Z4931 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1793 107),(R Z5492 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7005 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4099 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5057 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5732,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7517 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5207 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),Z6406,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R (R Z7808 u104 104) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z551,(R Z4794 u90 90),Z551,Z551⟩,⟨(R u1 Z1674 1),(R Z5374 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2567,(R Z6832 u68 68),Z2567,Z2567⟩,Z3644⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4953 u14 14) u78 78) u91 91) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1843 u52 52),Z5526,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u117 Z2864 117),Z7100,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1116,(R (R Z5081 u84 84) u90 90),Z1116,Z1116⟩,⟨(R Z2185 u108 108),Z5841,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3257,(R Z7589 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),Z4510,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨Z2429,(R (R Z6554 u28 28) u108 108),Z2429,Z2429⟩,Z3505⟩,⟨⟨Z615,Z4843,Z615,Z615⟩,⟨Z1723,(R Z5417 u90 90),Z1723,Z1723⟩,⟨(R Z2637 u52 52),(R (R Z6864 u68 68) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3696⟩,⟨⟨Z880,(R (R Z4973 u14 14) u78 78),Z880,Z880⟩,⟨Z1928,(R Z5591 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R (R Z7163 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩,⟨⟨⟨Z163,(R (R Z4255 u90 90) u91 91),Z163,Z163⟩,⟨(R u7 Z1149 7),(R (R Z5117 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2257,Z6050,Z2257,Z2257⟩,⟨Z3326,(R (R Z7678 u104 104) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R (R Z5320 u90 90) u91 91),Z1490,Z1490⟩,⟨Z2461,(R Z6739 u68 68),Z2461,Z2461⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z5444 u91 91),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6892,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3754⟩,⟨⟨Z935,(R (R Z4995 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1975 u118 118),(R Z5642 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4076 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1047 u53 53),(R (R Z5034 u14 14) u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2048,Z5692,Z2048,Z2048⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7457 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z292,(R Z4322 u91 91),Z292,Z292⟩,⟨(R u120 Z1212 120),(R Z5182 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,(R Z6309 u28 28),Z2336,Z2336⟩,⟨Z3388,(R (R Z7755 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4761 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5351 u90 90) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2530 u53 53),(R (R Z6801 u68 68) u104 104),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3614⟩,⟨⟨Z802,(R (R (R Z4938 u14 14) u78 78) u90 90),Z802,Z802⟩,⟨Z1814,(R Z5508 u91 91),Z1814,Z1814⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7043 u28 28) u75 75),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4116 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R Z5062 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),Z5766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4413,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5216 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z6418,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,(R (R Z7845 u104 104) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z559,(R (R Z4800 u91 91) u96 96),Z559,Z559⟩,⟨(R u65 Z1692 65),(R Z5381 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R (R Z6841 u28 28) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4958 u14 14) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5544,Z1893,Z1893⟩,⟨(R u120 Z2913 120),(R Z7129 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R (R Z5088 u84 84) u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2226 107),(R Z5958 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3291 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4562,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1470 u30 30),Z5275,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2434 107),Z6606,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3515⟩,⟨⟨Z641,Z4861,Z641,Z641⟩,⟨Z1734,(R Z5423 u91 91),Z1734,Z1734⟩,⟨(R u116 Z2645 116),(R (R (R Z6874 u68 68) u104 104) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3715⟩,⟨⟨Z887,(R (R (R Z4979 u14 14) u78 78) u96 96),Z887,Z887⟩,⟨Z1937,(R Z5600 u96 96),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R (R Z7198 u75 75) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4270 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5137 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,(R Z6086 u108 108),Z2261,Z2261⟩,⟨Z3339,(R Z7701 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R (R Z5326 u90 90) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2475 u64 64),(R (R Z6744 u68 68) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3566⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z5453 u91 91),Z1758,Z1758⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6896 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3760⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5001 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z5655,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7379 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4084 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1054,(R (R Z5040 u14 14) u78 78),Z1054,Z1054⟩,⟨(R Z2055 u56 56),Z5701,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3120 u108 108),(R Z7469 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4331 u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5195 u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),Z6358,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,(R Z7772 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z515 u43 43),Z4772,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1614,(R Z5361 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z6810 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1822,(R Z5514 u96 96),Z1822,Z1822⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7064 u108 108),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4128 u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),(R Z5071 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z5788,Z2151,Z2151⟩,⟨Z3231,(R Z7542 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),Z4474,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R Z5236 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,Z6470,Z2403,Z2403⟩,Z3475⟩,⟨⟨Z584,Z4814,Z584,Z584⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R Z6849 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3665⟩,⟨⟨Z859,(R (R (R Z4964 u14 14) u78 78) u91 91),Z859,Z859⟩,⟨Z1902,Z5565,Z1902,Z1902⟩,⟨(R u57 Z2939 57),(R Z7140 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5096 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z5986 u68 68),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7601 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4584,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1475,Z5296,Z1475,Z1475⟩,⟨(R u107 Z2440 107),(R Z6638 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3522⟩,⟨⟨(R Z649 u78 78),Z4884,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1741,(R Z5430 u91 91),Z1741,Z1741⟩,⟨Z2658,(R Z6884 u75 75),Z2658,Z2658⟩,Z3732⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4984 u14 14) u78 78) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1949,(R Z5612 u96 96),Z1949,Z1949⟩,⟨(R u121 Z2957 121),(R Z7218 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5146 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5334 u90 90),Z1553,Z1553⟩,⟨Z2484,(R (R (R Z6760 u68 68) u75 75) u108 108),Z2484,Z2484⟩,Z3572⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1762,(R Z5466 u91 91),Z1762,Z1762⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3775⟩,⟨⟨(R Z969 u91 91),(R (R Z5006 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z7413 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4064 u14 14) u78 78) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5015 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7444 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4290 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1183,(R Z5166 u84 84),Z1183,Z1183⟩,⟨Z2319,(R Z6178 u75 75),Z2319,Z2319⟩,⟨Z3373,(R Z7741 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z460,(R (R Z4744 u14 14) u78 78),Z460,Z460⟩,⟨Z1562,(R (R Z5341 u90 90) u96 96),Z1562,Z1562⟩,⟨(R Z2504 u104 104),(R (R Z6783 u28 28) u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3579⟩,⟨⟨Z768,(R (R Z4927 u14 14) u78 78),Z768,Z768⟩,⟨Z1788,(R Z5482 u91 91),Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R Z6995 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4094 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z5049 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u121 Z2115 121),Z5727,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3188 62),Z7493,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4350 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R Z5202 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2360 62),(R Z6382 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z7791 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z547,(R Z4791 u90 90),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5367 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6818 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R u120 Z2860 120),(R Z7078 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4142 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5077 u84 84) u90 90),Z1108,Z1108⟩,⟨Z2171,Z5827,Z2171,Z2171⟩,⟨Z3246,(R Z7578 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5248,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R Z2423 u43 43),(R Z6534 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3500⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R Z4837 u96 96),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1713,(R Z5406 u90 90),Z1713,Z1713⟩,⟨Z2632,(R (R Z6858 u68 68) u104 104),Z2632,Z2632⟩,Z3690⟩,⟨⟨Z877,(R (R Z4969 u14 14) u78 78),Z877,Z877⟩,⟨Z1919,Z5580,Z1919,Z1919⟩,⟨(R u57 Z2944 57),(R Z7153 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3877⟩⟩,⟨⟨⟨Z160,Z4223,Z160,Z160⟩,⟨(R u7 Z1145 7),(R Z5107 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R (R Z6014 u68 68) u108 108),Z2254,Z2254⟩,⟨Z3322,(R (R Z7623 u104 104) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4666,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1484,(R (R Z5316 u90 90) u91 91),Z1484,Z1484⟩,⟨Z2455,(R Z6724 u68 68),Z2455,Z2455⟩,Z3534⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,(R (R Z5437 u91 91) u96 96),Z1750,Z1750⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6889,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3741⟩,⟨⟨Z924,(R (R Z4991 u14 14) u78 78),Z924,Z924⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5630 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7274 u75 75) u108 108),Z2965,Z2965⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5029 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5687,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R (R Z7448 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z285,(R Z4306 u90 90),Z285,Z285⟩,⟨Z1199,(R Z5176 u84 84),Z1199,Z1199⟩,⟨Z2325,(R (R Z6218 u75 75) u108 108),Z2325,Z2325⟩,⟨Z3384,(R (R Z7749 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4750 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1595,(R (R Z5346 u90 90) u96 96),Z1595,Z1595⟩,⟨(R u57 Z2509 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R Z780 u14 14),(R (R Z4935 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1796 107),(R Z5493 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2825,(R Z7017 u104 104),Z2825,Z2825⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4103 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5058 u84 84) u91 91),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5736,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7518 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4393,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1296,(R Z5208 u91 91),Z1296,Z1296⟩,⟨(R u126 Z2380 126),(R Z6409 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R (R Z7823 u104 104) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z4797 u90 90),Z553,Z553⟩,⟨(R u1 Z1678 1),(R Z5375 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2579,(R (R Z6835 u68 68) u108 108),Z2579,Z2579⟩,Z3645⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4954 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1847 116),Z5530,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2865 117),(R Z7108 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4159 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z5082 u84 84) u90 90),Z1119,Z1119⟩,⟨(R Z2186 u108 108),Z5845,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3258 u125 125),(R Z7590 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4531,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,Z5260,Z1459,Z1459⟩,⟨Z2430,(R Z6566 u28 28),Z2430,Z2430⟩,Z3509⟩,⟨⟨(R Z620 u14 14),Z4844,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1724,(R (R Z5418 u91 91) u96 96),Z1724,Z1724⟩,⟨(R Z2638 u52 52),(R (R Z6865 u68 68) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3707⟩,⟨⟨Z882,(R (R Z4974 u14 14) u78 78),Z882,Z882⟩,⟨Z1930,(R Z5592 u96 96),Z1930,Z1930⟩,⟨(R u57 Z2948 57),(R (R Z7192 u28 28) u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3881⟩⟩,⟨⟨⟨Z164,(R Z4259 u90 90),Z164,Z164⟩,⟨(R u71 Z1158 71),(R (R Z5120 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,(R Z6062 u28 28),Z2258,Z2258⟩,⟨Z3328,(R Z7688 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z396 1),Z4691,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1495 u125 125),(R (R Z5321 u90 90) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R Z6740 u68 68),Z2463,Z2463⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5447 u91 91),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6893,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3756⟩,⟨⟨Z938,(R (R Z4996 u14 14) u78 78),Z938,Z938⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5645 u96 96),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4079 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1049 u53 53),(R (R Z5035 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2052,Z5693,Z2052,Z2052⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7458,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4326 u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5185 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2342 u125 125),Z6318,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4762 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1603 u96 96),(R Z5352 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2535 121),(R (R Z6802 u68 68) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,(R Z5509 u96 96),Z1818,Z1818⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7044 u75 75),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4118 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z5063 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z5767,Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7534 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4430 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5221 u91 91),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z6426,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩,⟨⟨Z561,(R Z4811 u91 91),Z561,Z561⟩,⟨(R u65 Z1694 65),(R Z5390 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2585,Z2585⟩,Z3656⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4959 u14 14) u78 78) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u53 53),Z5549,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),(R (R (R Z5089 u84 84) u91 91) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2232 107),(R (R Z5962 u68 68) u75 75),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7594 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4567,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1471 u30 30),Z5286,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2435,(R Z6610 u104 104),Z2435,Z2435⟩,Z3517⟩,⟨⟨Z644,Z4863,Z644,Z644⟩,⟨Z1735,(R Z5424 u91 91),Z1735,Z1735⟩,⟨(R u116 Z2646 116),(R (R Z6878 u68 68) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3725⟩,⟨⟨Z897,(R (R (R Z4980 u14 14) u78 78) u96 96),Z897,Z897⟩,⟨Z1939,(R Z5606 u96 96),Z1939,Z1939⟩,⟨(R u121 Z2953 121),(R Z7199 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5138 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2262,Z6098,Z2262,Z2262⟩,⟨Z3341,(R Z7713 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R (R Z5327 u90 90) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2477 u64 64),(R (R (R Z6754 u28 28) u68 68) u75 75),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3568⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,(R Z5454 u91 91),Z1759,Z1759⟩,⟨(R u117 Z2757 117),(R Z6897 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3762⟩,⟨⟨(R Z966 u84 84),(R (R Z5002 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z5657,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R (R Z7388 u104 104) u108 108),Z3018,Z3018⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4089 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R (R Z5041 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2056 u56 56),Z5707,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7470 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4340 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),(R Z5196 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,(R Z6362 u28 28),Z2348,Z2348⟩,⟨Z3422,(R Z7777 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z517 u43 43),Z4774,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5362 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6811 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1823,(R Z5515 u96 96),Z1823,Z1823⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7068,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4130 u84 84) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z5072 u84 84),Z1103,Z1103⟩,⟨Z2157,Z5821,Z2157,Z2157⟩,⟨(R Z3232 u64 64),(R Z7547 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4482,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R Z5239 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,Z3489⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4816,(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R u65 Z1701 65),(R Z5396 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),(R (R Z6851 u68 68) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3668⟩,⟨⟨Z864,(R (R (R Z4965 u14 14) u78 78) u91 91),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2940 57),(R Z7141 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4199,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5101 u84 84) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z5990 u28 28) u68 68),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7605,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4586,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1476,Z5301,Z1476,Z1476⟩,⟨(R u107 Z2444 107),(R Z6658 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3524⟩,⟨⟨(R Z650 u78 78),Z4887,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1743,(R (R Z5431 u91 91) u96 96),Z1743,Z1743⟩,⟨Z2665,Z6885,Z2665,Z2665⟩,Z3733⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4985 u14 14) u78 78) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,(R Z5615 u96 96),Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R (R Z7248 u28 28) u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4285 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5147 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2308,Z6126,Z2308,Z2308⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4739 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1554,(R Z5335 u90 90),Z1554,Z1554⟩,⟨Z2490,(R (R Z6761 u68 68) u75 75),Z2490,Z2490⟩,Z3574⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5468 u91 91),Z1763,Z1763⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6939,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3776⟩,⟨⟨Z971,(R (R Z5010 u14 14) u78 78),Z971,Z971⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7416,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4067 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5016 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5681,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R Z7445 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4291 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,(R Z5167 u84 84),Z1187,Z1187⟩,⟨Z2320,(R Z6190 u75 75),Z2320,Z2320⟩,⟨Z3375,(R Z7742 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4745 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1566,(R (R Z5342 u90 90) u96 96),Z1566,Z1566⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6786 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3589⟩,⟨⟨Z777,(R (R Z4929 u14 14) u78 78),Z777,Z777⟩,⟨(R Z1790 u43 43),(R Z5483 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2790 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4095 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5050 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z5730,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7497 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4362 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),(R Z5203 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2362 62),(R Z6386 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,(R Z7798 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4792 u90 90),Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z5368 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6822 u68 68),Z2560,Z2560⟩,Z3641⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5524,Z1833,Z1833⟩,⟨(R u117 Z2862 117),(R Z7085 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4147 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R (R Z5078 u84 84) u90 90),Z1110,Z1110⟩,⟨Z2180,Z5831,Z2180,Z2180⟩,⟨Z3254,(R Z7584 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z333 71),Z4506,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),Z5251,(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R Z2426 u43 43),(R Z6542 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3501⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4839,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1714,(R Z5407 u90 90),Z1714,Z1714⟩,⟨(R Z2634 u52 52),(R (R Z6859 u68 68) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩,⟨⟨Z878,(R (R Z4971 u14 14) u78 78),Z878,Z878⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7154 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3878⟩⟩,⟨⟨⟨Z161,Z4231,Z161,Z161⟩,⟨(R u7 Z1146 7),(R Z5113 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨Z3323,(R (R Z7648 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z387,Z4668,Z387,Z387⟩,⟨Z1485,(R (R Z5317 u90 90) u91 91),Z1485,Z1485⟩,⟨Z2458,(R (R Z6727 u68 68) u108 108),Z2458,Z2458⟩,Z3545⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1751,(R (R Z5441 u91 91) u96 96),Z1751,Z1751⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6890,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3750⟩,⟨⟨Z926,(R (R Z4992 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5636 u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4074 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5030 u14 14) u78 78),Z1044,Z1044⟩,⟨Z2035,Z5688,Z2035,Z2035⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7449 u28 28) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z286,(R Z4308 u90 90),Z286,Z286⟩,⟨(R Z1205 u56 56),(R Z5177 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨Z3385,(R (R Z7750 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4756 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5347 u90 90) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 Z2521 57),(R Z6798 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩,⟨⟨Z783,(R (R Z4936 u14 14) u78 78),Z783,Z783⟩,⟨(R u107 Z1799 107),(R Z5498 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2842,(R Z7018 u108 108),Z2842,Z2842⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5059 u84 84),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5741,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7522 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4395,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5209 u91 91) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R Z6410 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z7827 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z555,(R Z4798 u90 90),Z555,Z555⟩,⟨Z1680,(R Z5377 u90 90),Z1680,Z1680⟩,⟨(R Z2581 u52 52),(R (R Z6839 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3647⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4955 u14 14) u78 78) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5531,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7118 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R (R Z5086 u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R Z3259 u125 125),(R Z7591 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4546,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨(R u107 Z2432 107),Z6578,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3510⟩,⟨⟨(R Z621 u14 14),Z4848,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1726,(R Z5419 u91 91),Z1726,Z1726⟩,⟨(R u116 Z2642 116),(R Z6866 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3708⟩,⟨⟨Z884,(R (R Z4977 u14 14) u78 78),Z884,Z884⟩,⟨Z1931,(R Z5596 u96 96),Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z7195 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3882⟩⟩,⟨⟨⟨Z166,(R (R Z4264 u90 90) u96 96),Z166,Z166⟩,⟨(R u71 Z1161 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨Z3333,(R (R Z7693 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u125 125),(R (R Z5322 u90 90) u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2467,(R Z6741 u68 68),Z2467,Z2467⟩,Z3563⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5448 u91 91),Z1756,Z1756⟩,⟨(R u116 Z2706 116),Z6894,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3757⟩,⟨⟨Z940,(R (R Z4997 u14 14) u78 78),Z940,Z940⟩,⟨Z1977,(R Z5652 u96 96),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7358 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4082 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,(R (R Z5036 u14 14) u78 78),Z1051,Z1051⟩,⟨(R Z2053 u56 56),Z5696,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u116 Z3106 116),Z7461,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4327 u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5192 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2344 u125 125),Z6322,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R (R Z7762 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z499,(R Z4763 u84 84),Z499,Z499⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5353 u90 90),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6808 u28 28) u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1819,(R Z5510 u96 96),Z1819,Z1819⟩,⟨(R Z2850 u56 56),(R (R Z7049 u75 75) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4119 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R Z5065 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2140,Z5773,Z2140,Z2140⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7539,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4448 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1362 u28 28),(R Z5222 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2396 u78 78),(R Z6430 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3471⟩,⟨⟨Z564,(R Z4812 u91 91),Z564,Z564⟩,⟨(R u65 Z1695 65),(R Z5391 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u52 52),(R (R (R Z6844 u28 28) u68 68) u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3661⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4960 u14 14) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5550,Z1899,Z1899⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z7132 u28 28) u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4172 u84 84),Z88,Z88⟩,⟨Z1129,(R (R Z5094 u84 84) u91 91),Z1129,Z1129⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5974 u68 68),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3293 126),(R Z7596 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2438 107),(R Z6614 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3519⟩,⟨⟨(R Z646 u78 78),Z4867,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1739,(R Z5425 u91 91),Z1739,Z1739⟩,⟨(R u116 Z2647 116),(R (R Z6880 u68 68) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3727⟩,⟨⟨Z909,(R (R (R Z4981 u14 14) u78 78) u96 96),Z909,Z909⟩,⟨Z1940,(R Z5607 u96 96),Z1940,Z1940⟩,⟨(R u121 Z2955 121),(R Z7204 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5140 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2264 u43 43),(R Z6102 u75 75),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3351,(R Z7714 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R Z5328 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2479 u64 64),(R (R Z6757 u68 68) u75 75),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3569⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,(R Z5462 u91 91),Z1760,Z1760⟩,⟨(R u117 Z2758 117),Z6898,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3763⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5004 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1987 7),Z5661,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4091 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R (R Z5042 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7479 u104 104) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4342 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),(R Z5197 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2351 62),Z6370,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z7778 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z518 u43 43),(R Z4785 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3627⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1825,(R Z5516 u96 96),Z1825,Z1825⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7072 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4131 u84 84) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1104,Z1104⟩,⟨Z2159,Z5822,Z2159,Z2159⟩,⟨(R Z3233 u64 64),(R Z7548 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1366 u28 28),(R Z5241 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,Z3491⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),Z4825,(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨(R u65 Z1703 65),(R Z5398 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),(R (R Z6852 u68 68) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3672⟩,⟨⟨Z866,(R (R (R Z4966 u14 14) u78 78) u96 96),Z866,Z866⟩,⟨(R u117 Z1905 117),Z5571,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2941 57),Z7146,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4206,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z5998 u68 68),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3318,(R Z7607 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),Z4627,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1478,Z5302,Z1478,Z1478⟩,⟨(R u107 Z2446 107),(R (R Z6674 u104 104) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3525⟩,⟨⟨Z651,Z4903,Z651,Z651⟩,⟨Z1744,(R (R Z5433 u91 91) u96 96),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6886,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3735⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4986 u14 14) u78 78) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z5616 u96 96),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5150 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,Z6138,Z2310,Z2310⟩,⟨Z3357,(R (R Z7736 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R Z4740 u14 14) u78 78),Z440,Z440⟩,⟨Z1557,(R Z5338 u90 90),Z1557,Z1557⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6772 u68 68),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3575⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4922 u14 14) u78 78) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,(R Z5471 u91 91),Z1764,Z1764⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6961 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3778⟩,⟨⟨Z973,(R (R Z5011 u14 14) u78 78),Z973,Z973⟩,⟨(R u7 Z1996 7),Z5667,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z7418 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4061 u14 14) u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28979 ok28979)
