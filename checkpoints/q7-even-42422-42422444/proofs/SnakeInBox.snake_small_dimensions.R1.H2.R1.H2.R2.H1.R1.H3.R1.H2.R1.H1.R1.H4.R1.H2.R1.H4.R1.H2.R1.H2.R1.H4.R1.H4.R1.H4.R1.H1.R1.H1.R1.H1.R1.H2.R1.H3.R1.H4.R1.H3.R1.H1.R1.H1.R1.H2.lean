import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36101 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 6494001601647080685604) (lf 90117)) (node (lf 1333091880732508196) (lf 119852807700520) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 9150621000632472748108) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 138002669437008) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 125353654517800) (lf 108863999901766) (lf 1138699)) (node (lf 26941189365801) (lf 8412616112101741101100) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448521) (lf 1130511267736879112) (lf 14027448521) (lf 14027448521)) (node (lf 25233924214) (lf 1071938084302340104) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422773267) (lf 105562445267008) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 1008906379203444790) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853197) (lf 1103489670912180246) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 12349177868) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 8043600154838469885976) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8265060184905422045248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1103503965503078436) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408183) (lf 936859783100235850) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3424633) (lf 7305793448880598712356) (lf 1204359)) (node (lf 26941055131661) (lf 981894675969933352) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9371981937213971415130) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248690353) (lf 1130512371275055172) (lf 17248690353) (lf 17248690353))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 7674755370644922777670) (lf 112711552868493)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 1103473177566429196) (lf 1794259) (lf 1794259)) (node (lf 2056429) (lf 738665111585325064) (lf 2056429) (lf 2056429))) (node (node (lf 10000416900) (lf 112159515033676) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705591) (lf 1026926274868150330) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 134702523695130) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244303) (lf 693636815919464470) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 900803495471939608) (lf 3422871587) (lf 3422871587)) (node (lf 1026932878649892996) (lf 8486529200181396406336) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 1130517866820010022) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 6125057707475405668378) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 855775194571587622) (lf 4630814725)) (node (lf 103915728511117) (lf 1144034160575987752) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 9371981942711529554020) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 105557411708939) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 100062672142390) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 1130525561656688652) (lf 16577519767) (lf 16577519767)) (node (lf 69826975227967) (lf 792708307113869320) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945346057) (lf 123154631311456) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 1035940071326974010) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 2007224) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490077) (lf 13154549828) (lf 3490077) (lf 3490077))) (node (node (lf 2751766533) (lf 8486529178191163850776) (lf 2751766533) (lf 2751766533)) (node (lf 48933166964805) (lf 8265123239698251857992) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564976683) (lf 1130514568553513002) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342673) (lf 93469494558756) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 855780692129726512) (lf 1237127)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7231754255613330292744) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 7114014731) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 138002669142096) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 8191246156226359771144) (lf 17249067201) (lf 17249067201))) (node (node (lf 3959644179) (lf 139647305891946) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 125351439925306) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 792727002838073386) (lf 3309867) (lf 3309867))) (node (node (lf 56628540203047) (lf 94565113888808) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 1117002666804592712) (lf 13490495625) (lf 13490495625)) (node (lf 1941733) (lf 1103496269726875696) (lf 1941733) (lf 1941733)) (node (lf 3440993) (lf 13557497930) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3211631) (lf 747687704002871332) (lf 155659)) (node (lf 58827831877675) (lf 7114014760) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 9372062994310682837068) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452463) (lf 138003608961118) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 136348502523944) (lf 7674728344649111994430) (lf 614411)) (node (lf 35737416605713) (lf 8265060173910305767468) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206733) (lf 1130514566271811592) (lf 15101206733) (lf 15101206733)) (node (lf 17249018041) (lf 6493947543058389352456) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 918844284206678088) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 9150611981338590085174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034767) (lf 1103496267982045206) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1026904284635545624) (lf 6375858207) (lf 6375858207)) (node (lf 6778593349) (lf 9371864829330008408128) (lf 6778593349) (lf 6778593349)) (node (lf 13208400242012121219142) (lf 1130496976098770982) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391803) (lf 7453178242589612261398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3539321) (lf 891802892078989348) (lf 1335435)) (node (lf 26941055082509) (lf 1117002666804314152) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8486529217773582450784) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 134703328460868) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 100064886734902) (lf 8191291226307494019142) (lf 7527046280383705464964)) (node (lf 450611) (lf 9150611975841031946284) (lf 450611) (lf 450611)) (node (lf 14698569875) (lf 1103478675124649996) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 7305658325498614562824) (lf 2105581) (lf 2105581))) (node (node (lf 10256524826167014998022) (lf 1026940570868416602) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691372703) (lf 1144019866924613690) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 1130511268944838682) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 765694409957523478) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 8486421091800106762264) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1035933474525855808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 1130525563401519142) (lf 16711999717) (lf 16711999717)) (node (lf 3162439) (lf 6272640667264605274138) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7674737338654227218470) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1117015860944044072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 1117019159479009382) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1103512764146368586) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 112159246352442) (lf 1433745) (lf 1433745)) (node (lf 105015777091763) (lf 8043645207327418089526) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254024700054) (lf 137999045263386) (lf 135254024700054) (lf 135254024700054)) (node (lf 14093884496544902529086) (lf 909828288926007304) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462613) (lf 1035953267681312868) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 1008926169741606970) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668572) (lf 16845930564) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 1212504) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 9150620972045170425880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 9371927884122838220872) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 1130525563669954602) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473749) (lf 11006574628) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926016521) (lf 94560953106443) (lf 891809489148756016) (lf 40134926016521)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130493675550572552) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 9933225992) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 136348770959418) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 8486421108292781178934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002650) (lf 138004682408046) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105569) (lf 999873890375893000) (lf 2105569) (lf 2105569))) (node (node (lf 85232590957989897410068490) (lf 83566776352792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 1117019159478976570) (lf 5570617411) (lf 5570617411)) (node (lf 59930162274341) (lf 134702523777060) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 936845489449074736) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120685952352403462) (lf 864791188308672552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033081294923) (lf 8412697194487219961932) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 1103503966308384816) (lf 15906676909) (lf 15906676909)) (node (lf 3375461) (lf 108864402407486) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7231916400593078714404) (lf 548883)) (node (lf 90068884532267569981440010) (lf 981890277923356712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958097) (lf 1103492972131467326) (lf 1958097) (lf 1958097))) (node (node (lf 1663115) (lf 94567328596012) (lf 936853182003937342) (lf 1663115)) (node (lf 11215908654132681342992) (lf 9371864818334892130348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 1130525561388253192) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007723) (lf 114358336749576) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1026930675263766600) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 9371981917422762115126) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 1130525562327777302) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293449) (lf 909828289194442764) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 8043645190834743672856) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 981890278997311552) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911075) (lf 1103486373450989606) (lf 16040911075) (lf 16040911075)) (node (lf 3522875) (lf 6493992586751244533782) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3391869) (lf 8781415882289246978086) (lf 1597603)) (node (lf 11068532859376786292772) (lf 112157300195368) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 1035951066711900256) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007667) (lf 1130534361507938372) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 1008906381149601846) (lf 1071971067906162768) (lf 385041)) (node (lf 12282388643) (lf 9372062976718496792620) (lf 12282388643) (lf 12282388643)) (node (lf 22817685572) (lf 1130511268005314572) (lf 22817685572) (lf 22817685572)) (node (lf 2007261) (lf 828755799051681800) (lf 2007261) (lf 2007261))) (node (node (lf 10268893331) (lf 1117012562409111559) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833775) (lf 1026930672914726970) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 134700509888538) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 738675011216506906) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 8486484142194890063896) (lf 12013854883) (lf 12013854883)) (node (lf 13490512067) (lf 1144019866924957760) (lf 13490512067) (lf 13490512067)) (node (lf 16711999689) (lf 1130500274902138922) (lf 16711999689) (lf 16711999689)) (node (lf 3293511) (lf 7231889373497756303386) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 819738704393715736) (lf 828759099868315690) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1117018059967332392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 134701181263908) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 123154362794042) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9150449851752004452406) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 134701315686438) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099734106334) (lf 855758701897170952) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122707067016) (lf 1144039658134208523) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197744817) (lf 1117012562409111610) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 16443375696) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 891802896105521188) (lf 3309863) (lf 3309863))) (node (node (lf 125355869642914) (lf 94561892663336) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 9150593976835685220424) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176132714901618730) (lf 138001058758704) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391835) (lf 108863060230186) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 9328607272) (lf 909831590682116158) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 94565114003500) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1130496974085505032) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 792714907404861448) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 900825487919087680) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 8265123229802647207990) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1103472078725873686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 909808497985142796) (lf 3187075) (lf 3187075))) (node (node (lf 119857170497674) (lf 1116976278524985368) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 1144050653250650170) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 1103489671851704356) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326257) (lf 114361558532176) (lf 3326257) (lf 3326257))) (node (node (lf 1035923583015338118) (lf 1026920777309929512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 9371927886321861476428) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 134702926594110) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506533) (lf 13154058308) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 855785095276511268) (lf 1138821)) (node (lf 94569476931722) (lf 105560230330408) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941681) (lf 138001460691006) (lf 1941681) (lf 1941681))) (node (node (lf 5167751181) (lf 981879286095626284) (lf 8781541999571487998020) (lf 5167751181)) (node (lf 11879702701) (lf 981879283881033772) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 16442818572) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 828752500516749320) (lf 2056411) (lf 2056411))) (node (node (lf 83572884127876) (lf 1117002668079775816) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356211759) (lf 900825483422728250) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321423) (lf 1103472078994309146) (lf 15101321423) (lf 15101321423)) (node (lf 3244301) (lf 882782498684698636) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 7527172385566955733016) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 8486511185782886891584) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 93468823470106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 855785095410728998) (lf 2483101701)) (node (lf 97318390292621) (lf 1026940568519524392) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1144037459111002208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651140118577370775602) (lf 134703462678598) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647179) (lf 1116992772206690358) (lf 647179) (lf 647179)) (node (lf 2523186) (lf 981884780365168694) (lf 2523186) (lf 2523186)) (node (lf 14161600663) (lf 1130514566540247052) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 8781415865796572561416) (lf 1810621) (lf 1810621))) (node (node (lf 12282159251) (lf 1144034161448697946) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 1144024264971190330) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818520) (lf 16845668388) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375389) (lf 11141283878) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 8412724187497681911832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 8486421118188385828936) (lf 15503843527) (lf 15503843527)) (node (lf 2040009) (lf 1103489672254357546) (lf 2040009) (lf 2040009)) (node (lf 3457357) (lf 8191120065332397817882) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 900803497418096664) (lf 891806190613872682) (lf 188423)) (node (lf 4228259887) (lf 136347495776296) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 134700107628552) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 138003608223832) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 126450682773515) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 8265042165009354391606) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901657) (lf 134702926299198) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 8781532959386884407304) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101165338624136) (lf 1117019160754192486) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151800) (lf 123152416636986) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459491) (lf 16443490398) (lf 7181459491) (lf 7181459491)) (node (lf 3162411) (lf 101166211039270) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9150611991234194735176) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 1103490772168654896) (lf 7315742765) (lf 7315742765)) (node (lf 3539291) (lf 114361021104176) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7379382255801213173892) (lf 112159514787880) (lf 909834889216999492) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 138001058430984) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 891794099207192584) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 1026926274868150283) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475160) (lf 9150566945342316298294) (lf 136351858475160) (lf 136351858475160)) (node (lf 9224371956933029609626) (lf 1130500273559961622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 6493947545257412608012) (lf 3260675) (lf 3260675))) (node (node (lf 19059130380) (lf 8412490000317058220056) (lf 19059130380) (lf 19059130380)) (node (lf 14161600707) (lf 8412616123096857378880) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 1130514568150859812) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 909834886801080388) (lf 3473717) (lf 3473717))) (node (node (lf 26940786663461) (lf 1144014369366392872) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1026932872340865100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538449985582) (lf 138001998348358) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424615) (lf 122059079008326) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 828753601907441700) (lf 155653)) (node (lf 1333088032240467976) (lf 123151745237032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 927853687049044106) (lf 9371981929517390020684) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 16443179096) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 126452897726504) (lf 936859785516154954) (lf 106507)) (node (lf 35737416622121) (lf 900814490588217388) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101206735) (lf 1103490769484300296) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 82472499068936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570256915) (lf 1116998269764829248) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 9150593966940080570422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 9395961868) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 864774695634288664) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8412634137495366893632) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 1130525563267301412) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424567) (lf 84672461881366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3449251) (lf 882795692824231972) (lf 1335431)) (node (lf 24741897609229) (lf 1008916274136809512) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 1117012562409242714) (lf 121510062301387) (lf 121510062301387)) (node (lf 1153052362329948336) (lf 1103492972534120516) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 112711552835717) (lf 1144008872681259052) (lf 8191264204709729747014) (lf 112711552835717)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 1130494775330652172) (lf 1728707) (lf 1728707)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 10201768068) (lf 1117004866834595916) (lf 10201768068) (lf 10201768068)) (node (lf 96111964126363120197550110) (lf 1035933474257109050) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 138001058578458) (lf 14967070927) (lf 14967070927)) (node (lf 3260687) (lf 10067542038) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 9150485864056349065240) (lf 3422904355) (lf 3422904355)) (node (lf 1630279) (lf 1026926275271098432) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 134701315194918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 6272631660065350516762) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 103915460010125) (lf 1026943867054456872) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 134703731114058) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 105562444922938) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1116992771199549494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 1103512759985618956) (lf 135254830104774) (lf 135254830104774)) (node (lf 69826975096895) (lf 855785093397463048) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 153937533673494) (lf 1117015861950873696) (lf 153937533673494) (lf 153937533673494)) (node (lf 175926223028272) (lf 112157300195386) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 2056376) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 13288767558) (lf 3522845) (lf 3522845))) (node (node (lf 6778331173) (lf 1026904285038542872) (lf 6778331173) (lf 6778331173)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 1130517867088445482) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375445) (lf 12349374500) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 7305793455477668479024) (lf 1368199)) (node (lf 4228243495) (lf 8043600165833586163756) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 16442785800) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 9329000506) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 8043699250522946633782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 16442884184) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 8781541966586139164680) (lf 2105593) (lf 2105593))) (node (node (lf 6107127827) (lf 1144050653854679160) (lf 6107127827) (lf 6107127827)) (node (lf 4765294659) (lf 1117018059967332410) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 891806194640404522) (lf 3326251) (lf 3326251))) (node (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399305) (lf 1144024264971468872) (lf 14027399305) (lf 14027399305)) (node (lf 1941709) (lf 1130517867491098672) (lf 1941709) (lf 1941709)) (node (lf 3490145) (lf 13960151120) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 828755800930730020) (lf 286731)) (node (lf 90067113590792198824411146) (lf 136347495383080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8412724223781565628506) (lf 1679437) (lf 1679437)) (node (lf 1144045712428351662) (lf 134706147819630) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 136348770959400) (lf 882809986475393086) (lf 1155211)) (node (lf 35737416572945) (lf 8412634126500250615852) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 1103496267042521096) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 12349145096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 9371972910223507357750) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1130517865746268182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1035911484024504344) (lf 10671579287) (lf 10671579287)) (node (lf 6778626117) (lf 8265123235300205346880) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012121219110) (lf 1103478676869480486) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440955) (lf 12349259798) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3187075) (lf 936838888352776228) (lf 1597579)) (node (lf 59926672416805) (lf 1144024264971190312) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793849485) (lf 1026943867457142880) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899))) (node (node (lf 918828891648401546) (lf 864791193341919286) (lf 1071965570348023878) (lf 918828891648401546)) (node (lf 483379) (lf 9371972904725949218860) (lf 483379) (lf 483379)) (node (lf 186922882973764) (lf 134702523580428) (lf 186922882973764) (lf 186922882973764)) (node (lf 2105565) (lf 7674593206973476683784) (lf 2105565) (lf 2105565))) (node (node (lf 10256632912558071889926) (lf 1035947770123173978) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200686117047) (lf 918844280247222330) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 1130512368456482842) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 855766402505097238) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 9150620994035402981440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504023753) (lf 1103512761730449446) (lf 15504023753) (lf 15504023753)) (node (lf 3211591) (lf 7453232287984164061210) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 9328607239) (lf 891803991590617126) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1144037459110920232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 1144040757645885542) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 119855827861562) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830006422) (lf 2007188) (lf 135254830006422) (lf 135254830006422)) (node (lf 14093884496544902398014) (lf 936849886690279432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094462601) (lf 125353654567012) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691421873) (lf 1026940568519524410) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564942032) (lf 16845946950) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 747687708029403172) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 9371981900930087698456) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 8412724213885960978504) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 1103512761998884906) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490133) (lf 12349390886) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926082057) (lf 94567328481320) (lf 8191246178216592326704) (lf 40134926082057)) (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 738671711876317192) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 139646432919563) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 918834386655871030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844702937114) (lf 1130488178931875862) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105537) (lf 1071931485487562760) (lf 2105537) (lf 2105537))) (node (node (lf 86871821664394) (lf 1008889885857480728) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570650179) (lf 1144040757645852730) (lf 5570650179) (lf 5570650179)) (node (lf 1603340847750594628) (lf 138001058660388) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3211569) (lf 96766956077104) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298467) (lf 900819985864507432) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 8486484170782192386124) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 1130525564072607792) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 12751405118) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 7305703376888051138596) (lf 548899)) (node (lf 96218878664867) (lf 1008911876090232872) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928551710789) (lf 9371954915616207143002) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958065) (lf 1130514569895690302) (lf 1958065) (lf 1958065))) (node (node (lf 1155085) (lf 864785695783780396) (lf 7453376426261984362564) (lf 1155085)) (node (lf 11215908654132681310224) (lf 8265123224305089069100) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027399313) (lf 1103512759717183496) (lf 14027399313) (lf 14027399313)) (node (lf 1007707) (lf 9127526408) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 1035937874518523976) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 1116992771199942710) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357382577569822) (lf 1130534358420930582) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326217) (lf 936849886958714892) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 8412580072309605793816) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 9150566950839874437184) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007367) (lf 1130507971215212582) (lf 15504007367) (lf 15504007367)) (node (lf 3211583) (lf 7453250300183650320406) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 1117004865827602472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 1008906381418037302) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 864791188308705334) (lf 12282388627) (lf 12282388627)) (node (lf 22817734724) (lf 1103490769752735756) (lf 22817734724) (lf 22817734724)) (node (lf 2007229) (lf 7231889363602151653384) (lf 2007229) (lf 2007229))) (node (node (lf 100615985504407) (lf 1117012563415990362) (lf 100615985504407) (lf 100615985504407)) (node (lf 140200551833759) (lf 1035937872303685690) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 747682210471264282) (lf 3408153) (lf 3408153))) (node (node (lf 15235080355) (lf 981868288764755992) (lf 15235080355) (lf 15235080355)) (node (lf 13893181639) (lf 9372062987713613070400) (lf 13893181639) (lf 13893181639)) (node (lf 2040037) (lf 134702523826218) (lf 2040037) (lf 2040037)) (node (lf 3342663) (lf 7305676349792728727578) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 83571943882776) (lf 7305703380186586021930) (lf 13221666949)) (node (lf 1433647) (lf 1144039658134208552) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 134703328747588) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1103512764549021776) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 123154631229498) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 9371810780636921724982) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288921) (lf 138000119005226) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106302) (lf 7305793433487435923464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101165338640532) (lf 126453166194790) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557171377) (lf 1144034160575987770) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181475939) (lf 16846028880) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 90169886310436) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 9371954905720602493000) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1103486374122078256) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 11409227818) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014209030) (lf 105562176487464) (lf 936853188446388286) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 1116987273641410604) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395921) (lf 1103478674856214536) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089207) (lf 101165002981384) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 981890281211904064) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184537) (lf 8412697182392592056374) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 1130493676490096662) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 936830095749414924) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 7379472332187444281368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 7527172407557188288576) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750348836) (lf 1103490771363348516) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3375413) (lf 891817189756682302) (lf 3375413) (lf 3375413))) (node (node (lf 1035927981061849222) (lf 1035927976698888232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 138001461477438) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539301) (lf 111063962566726) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 891813892295540772) (lf 1204357)) (node (lf 95668988559498) (lf 1116998268757737512) (lf 95668988559498) (lf 95668988559498)) (node (lf 59928820162573) (lf 9371972930014716657754) (lf 59928820162573) (lf 59928820162573)) (node (lf 2105553) (lf 1130525565012131902) (lf 2105553) (lf 2105553))) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 7674755369545411149892) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 9150566939844758159404) (lf 12953460911) (lf 12953460911)) (node (lf 745555) (lf 16845471756) (lf 745555) (lf 745555)) (node (lf 1007725) (lf 7231862342004387381256) (lf 1007725) (lf 1007725))) (node (node (lf 83572884127876) (lf 1144024265575612488) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956087) (lf 918839882200645690) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114603743) (lf 1130494776270176282) (lf 17114603743) (lf 17114603743)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 8043681219631762702360) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1008911876761583680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1103492970520854566) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 12349292570) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 909828290939273254) (lf 4630585349)) (node (lf 95119232770189) (lf 1035947767908483112) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 9372063005305799114848) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 1116992772475125814) (lf 385055) (lf 385055)) (node (lf 20669939748) (lf 1008906378532044854) (lf 20669939748) (lf 20669939748)) (node (lf 16577716423) (lf 1103496267310956556) (lf 16577716423) (lf 16577716423)) (node (lf 9445858999802391134396) (lf 828759097586614280) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12282224791) (lf 1026943869403299936) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287591070) (lf 981896874993221690) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556818512) (lf 16845684774) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 11409719338) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 1008889886529028120) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 918844282260521032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878750920) (lf 1130511270018580522) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490125) (lf 7305703371390492999706) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 981868290979348504) (lf 891813893100847152) (lf 319495)) (node (lf 7449485359) (lf 139646433312808) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 137998642511880) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 134706147213400) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 126453166161978) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 8412616117599299239990) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 134703328952388) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067257) (lf 7453376393276635529224) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 1144040758250029158) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 1117015860944044090) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 16846143582) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 855775198598119462) (lf 3195179) (lf 3195179))) (node (node (lf 30239321546787) (lf 1008900880973791272) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512009) (lf 9371972920119112007752) (lf 13490512009) (lf 13490512009)) (node (lf 7315693645) (lf 1130512369932877872) (lf 7315693645) (lf 7315693645)) (node (lf 3277151) (lf 11811881008) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 119856096297000) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 1103486371437723656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 909808497716707336) (lf 2023607) (lf 2023607))) (node (node (lf 936845489248239752) (lf 1035933476472012864) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136352328261784) (lf 9371927874227233570870) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224362949183415074970) (lf 134702523662358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 7453178237092054122508) (lf 3293443) (lf 3293443))) (node (node (lf 2326540) (lf 774702705905336344) (lf 2326540) (lf 2326540)) (node (lf 15235342531) (lf 8486403099391829803072) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1103496268921569316) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 936856484565352516) (lf 3506485) (lf 3506485))) (node (node (lf 22542605918217) (lf 105557411708968) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 9150611993433217990732) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 134703731900490) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457383) (lf 130855172161606) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 7231871364596804927524) (lf 286725)) (node (lf 1333091880732491784) (lf 125351036928040) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982156300426) (lf 1117004865827848268) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718383) (lf 16845832280) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 126450682626059) (lf 1071971072872398928) (lf 221195)) (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556937) (lf 1130512367248523272) (lf 123709085556937) (lf 123709085556937)) (node (lf 25233924184) (lf 6493929528659879837704) (lf 25233924184) (lf 25233924184))) (node (node (lf 10134659219) (lf 1116998270033264704) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 8486529194683838267446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160135155916) (lf 1103492969447112726) (lf 123160135155916) (lf 123160135155916)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 900803493190123544) (lf 4228112407) (lf 4228112407)) (node (lf 5167980613) (lf 918839884214009920) (lf 5167980613) (lf 5167980613)) (node (lf 61029808136231) (lf 1130534359360454692) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522871) (lf 6051225692985136201750) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3473785) (lf 7453376408669798318116) (lf 1597575)) (node (lf 59926403964965) (lf 1026930672914726952) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 1144034160576118874) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007735) (lf 1103496271069052996) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 100059450884103) (lf 8781560015069509140550) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 8486529189186280128556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 1103475376589717516) (lf 1728659) (lf 1728659)) (node (lf 2056381) (lf 7010510420318724866056) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 105560230330426) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587355) (lf 1130507970409906202) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 738672812193251350) (lf 3293455) (lf 3293455))) (node (node (lf 6644129827) (lf 9371846792941266337816) (lf 6644129827) (lf 6644129827)) (node (lf 56629748359235) (lf 9150611986836148224064) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 137999850078246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 7674728331454972461094) (lf 10000343173)) (node (lf 130303739076749) (lf 1035951066443415592) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 1144039658134257764) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 138002265997386) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 109955995090951) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 1144014369366425654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885166742) (lf 1130534357749841932) (lf 122059885166742) (lf 122059885166742)) (node (lf 69826438225983) (lf 882806691161735176) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 153937533673480) (lf 1117015862219309152) (lf 153937533673480) (lf 153937533673480)) (node (lf 21475369022) (lf 1117004865827602490) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564942032) (lf 16845881406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 13557203018) (lf 3195173) (lf 3195173))) (node (node (lf 6778363941) (lf 9150611964845915668504) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 981894677043822664) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 134701583630378) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 107763145932836) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 1143997877296545816) (lf 882802289893998640) (lf 1630343)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 16845438984) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 630578720528236552) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 136348502523962) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 16845537368) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 909801897425715208) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1144050654123114616) (lf 6107389979) (lf 6107389979)) (node (lf 5033730115) (lf 1144039658134208570) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 1103478676735262756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440941) (lf 909820593149919274) (lf 3440941) (lf 3440941))) (node (node (lf 88859811084653856798556166) (lf 1144008871808172072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 9372062992111659581512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941677) (lf 134701986283568) (lf 1941677) (lf 1941677)) (node (lf 3514795) (lf 1507416) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 8781415881189735350308) (lf 548875)) (node (lf 90068884478223274941366282) (lf 139646432919592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8486511200076538052698) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 1130511271360757822) (lf 1958125) (lf 1958125))) (node (node (lf 1269899) (lf 139646432772107) (lf 7674737351848366751806) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 918828889097732140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027432081) (lf 1130517864806744072) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 104462731952136) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 12886450348) (lf 1035927976967716918) (lf 12886450348) (lf 12886450348)) (node (lf 69825498701903) (lf 134700241453078) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 882806691430170636) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 83569997725720) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 8412697187890150195264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400238163494748198) (lf 1130500274633703462) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473723) (lf 108861718052886) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3219847) (lf 828755801064947750) (lf 1335443)) (node (lf 59926672416781) (lf 981896874993221672) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 9150612004428334268512) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007715) (lf 1130525565414785092) (lf 1007715) (lf 1007715))) (node (node (lf 918828891447050372) (lf 900819990092513334) (lf 8781650087062056714310) (lf 918828891447050372)) (node (lf 417811) (lf 9150620983040286703660) (lf 417811) (lf 417811)) (node (lf 22817734738) (lf 1130507969470382092) (lf 22817734738) (lf 22817734738)) (node (lf 2105533) (lf 747672310840082440) (lf 2105533) (lf 2105533))) (node (node (lf 10256632915856673923078) (lf 1035947770391609434) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117039) (lf 981894675969933370) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 1103492969715548186) (lf 17114587343) (lf 17114587343)) (node (lf 3227927) (lf 82473304915990) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 8265123213309972791320) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106405347334) (lf 9371981922920320254016) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040039) (lf 1130534359494672422) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 6494019610548032061466) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 83571943735320) (lf 936839987864404006) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1035953265466703912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 9372063008604333998182) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 134704133767248) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 119852807700491) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 8486367065097252634678) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568218308758) (lf 2056340) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544365527102) (lf 101164197281800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094446217) (lf 1117018060974129252) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 1035947767908483130) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 16443326538) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227943) (lf 765702106538917924) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565637) (lf 1116976278525526040) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 8486511190180933402696) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 1130534359763107882) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539285) (lf 108862791794726) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266664) (lf 8781541988576371720240) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 981879282807029804) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 1130494775062216712) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 747678911131074568) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 139647305891898) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719513) (lf 9150503894947532996662) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765696388194831515674) (lf 16442900502) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248821441) (lf 9933258764) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 1026904284635398168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 136347495776314) (lf 6644392003) (lf 6644392003)) (node (lf 1603340847750594596) (lf 1103486373316771876) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3244337) (lf 107764488765508) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 981884780365135912) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 122058542137406) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 7674638258362913259556) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1026926274868150312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 8486529214475047567450) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040730801) (lf 1130517868430622782) (lf 16040730801) (lf 16040730801))) (node (node (lf 24740152582149) (lf 900814492534374444) (lf 7674737355146901635140) (lf 24740152582149)) (node (lf 11215908654132547092496) (lf 8412697176895033917484) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206673) (lf 1130534357481406472) (lf 15101206673) (lf 15101206673)) (node (lf 1007675) (lf 6125057697579801018376) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 109960223342664) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 1144014369366818870) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321435) (lf 16442933274) (lf 15101321435) (lf 15101321435)) (node (lf 3178765) (lf 101164465717260) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 864774698452910104) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 9371927879724791709760) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 1103489671985922086) (lf 15504007335) (lf 15504007335)) (node (lf 3244351) (lf 936831191771381782) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3441021) (lf 7305703377987562766374) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1144026463994478632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132676) (lf 9371981940512506298464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 1026920777309929483) (lf 253963) (lf 253963)) (node (lf 100067571941522) (lf 900819985864540214) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967005383) (lf 1130512367516958732) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 7305676339897124077576) (lf 1941725) (lf 1941725))) (node (node (lf 10671562903) (lf 1117012563684425818) (lf 10671562903) (lf 10671562903)) (node (lf 864796144030826654) (lf 109958276907066) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018385) (lf 1130534358689366042) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522841) (lf 792718206745051162) (lf 3522841) (lf 3522841))) (node (node (lf 12013887651) (lf 9150566928849641881624) (lf 12013887651) (lf 12013887651)) (node (lf 15503794375) (lf 8043699260418551283784) (lf 15503794375) (lf 15503794375)) (node (lf 1876169) (lf 138001058709546) (lf 1876169) (lf 1876169)) (node (lf 3195211) (lf 7453250302382673575962) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 83566776221707) (lf 7305793452179133595690) (lf 13221798021)) (node (lf 3288719403) (lf 126450951569448) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1103458883646619656) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1130534362313244752) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 125351036928011) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 134701986775088) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 7674728314962298044424) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828746454143238280) (lf 1117019159478976519) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 869299194305118384) (lf 1026943867054456890) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806307) (lf 2007128) (lf 6778806307) (lf 6778806307)) (node (lf 3408169) (lf 1071946881200668708) (lf 3408169) (lf 3408169))) (node (node (lf 125355399856260) (lf 900814488306286632) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 7315742821) (lf 1130507971886301232) (lf 7315742821) (lf 7315742821)) (node (lf 3473755) (lf 107763951239216) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110511187435657) (lf 105557411561483) (lf 104465953390654) (lf 110511187435657)) (node (lf 16040452267) (lf 1144008871808286764) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1130500272620437512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783927) (lf 855765302188163080) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456905) (lf 1008911876090232843) (lf 11879456905) (lf 11879456905)) (node (lf 105565532897432) (lf 8486484158687564480566) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956933029675210) (lf 1130496975025029142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 2326554) (lf 8043555118842196099096) (lf 2326554) (lf 2326554)) (node (lf 15235326147) (lf 8043681241621995257920) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 1130512369127571492) (lf 15369789637) (lf 15369789637)) (node (lf 3391797) (lf 104463537471550) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981531652230) (lf 100062672109608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1008918473831350348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 134703329247300) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359079) (lf 114362497499206) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 936849888569327652) (lf 1335429)) (node (lf 1417261) (lf 1144019866924613672) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1035947768177016922) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105521) (lf 1130534361105285182) (lf 2105521) (lf 2105521))) (node (node (lf 95117487743109) (lf 1026915282100977708) (lf 936856480538820676) (lf 95117487743109)) (node (lf 106114751766673) (lf 9371927868729675431980) (lf 106114751766673) (lf 106114751766673)) (node (lf 680003) (lf 1103472078054785036) (lf 680003) (lf 680003)) (node (lf 25502367852) (lf 7305649318299359805448) (lf 25502367852) (lf 25502367852))) (node (node (lf 10201768082) (lf 1144024265844047944) (lf 10201768082) (lf 10201768082)) (node (lf 69823350956079) (lf 981890277923356730) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321375) (lf 1103475377529241626) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 891789697939456012) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 8265042148516679974936) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 9150593972437638709312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1130514568285077542) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 108861986488346) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 936849888703545382) (lf 2483134469)) (node (lf 103915460059277) (lf 119853881704488) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1035953265735155812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 1130525565549002822) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1144014370239397942) (lf 647199) (lf 647199)) (node (lf 2523172) (lf 1026920777309962294) (lf 2523172) (lf 2523172)) (node (lf 14966907031) (lf 1130517865075179532) (lf 14966907031) (lf 14966907031)) (node (lf 2089087) (lf 7231916385199915925512) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 1035951068658057312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9371810785588483047582) (lf 1008918473160097850) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457315920) (lf 16845717546) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 1507476) (lf 3440925) (lf 3440925))) (node (node (lf 3020234789) (lf 9150593950447406153752) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 61030211084363) (lf 1130512369530224682) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178833) (lf 7453277323980437848090) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 1008889888475185176) (lf 909828291610361904) (lf 581639)) (node (lf 3154468903) (lf 1144050653250650152) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1103464381204840456) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 138004682096728) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 7114014727) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 8486403093894271664182) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 134703463170118) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105599) (lf 7674737322161552801800) (lf 2105599) (lf 2105599))) (node (node (lf 3959676955) (lf 136348770959466) (lf 3959676955) (lf 3959676955)) (node (lf 1153027620231119024) (lf 1144037459110920250) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 16846274670) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 909818394126663718) (lf 3244331) (lf 3244331))) (node (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 9150620998433449492552) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 1103492971191943216) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 12752191550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803497552822404) (lf 123154362794024) (lf 107764488273988) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 7527172396562072010796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1130507969201946632) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 936830095480979464) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1035933476740448320) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 8412724203990356328502) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 138001058545686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 8781343810401557757964) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 9150359763266782461976) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 900825485704495168) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130517866685792292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 107762072354884) (lf 3522869) (lf 3522869))) (node (node (lf 26940786663433) (lf 109955995090984) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 9371972922318135263308) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 138002266783818) (lf 17114718439) (lf 17114718439)) (node (lf 3359083) (lf 13556711498) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 7305658340891777351716) (lf 548869)) (node (lf 1400875) (lf 126450682773544) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1144026463994724428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140203773452495) (lf 134705074077790) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 9329000488) (lf 7305793463174249873470) (lf 352267)) (node (lf 26941055115281) (lf 8043699245025388494892) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027432137) (lf 1103492968507588616) (lf 14027432137) (lf 14027432137)) (node (lf 16712130745) (lf 675614716802023432) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 1144019867797536832) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1026920777712959542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 918817891968040984) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 9150503900445091135552) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 1103475378334548006) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359035) (lf 6272586621870053474326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3506553) (lf 7674737337554715590692) (lf 1204363)) (node (lf 59926403964941) (lf 109958276907048) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849541) (lf 9372063002007264231514) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 1130517868833275972) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 100059450884107) (lf 936857580050448454) (lf 918813498284261508)) (node (lf 1466419) (lf 1026915280154820652) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 7231871349203642138632) (lf 2105589) (lf 2105589))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372719) (lf 1116998268757737530) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 1103489671180615706) (lf 14967070879) (lf 14967070879)) (node (lf 3326223) (lf 747680011448008726) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 8265060162915189489688) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 9371972915721065496640) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892581) (lf 1103503965637296166) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 7453223280784909303834) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 882796792335859750) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 123152416636968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 9372063007504822370404) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1130525565817438282) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 109960223064122) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 7527136373262611120182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254830104726) (lf 134700241944598) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544902529118) (lf 891813890416492552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84122774184073) (lf 1144037459983581280) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369008) (lf 1144026463994478650) (lf 21475369008) (lf 21475369008)) (node (lf 123709958095056) (lf 16443277380) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 13959856208) (lf 3309861) (lf 3309861))) (node (node (lf 6778298373) (lf 9371972893730832941080) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 138000118513706) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424597) (lf 108862657576996) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 1143997877564981272) (lf 7453376415266868084784) (lf 1122313)) (node (lf 7449600047) (lf 819749697295401004) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1103472077786349576) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 693635715602530312) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 136347495383051) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002698) (lf 134705073782878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018049) (lf 936823495189987336) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738740763) (lf 774702701744554008) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 126450951569466) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130500274499485732) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 93468421193770) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120685952419553286) (lf 100059450884136) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 138000521166896) (lf 15906676941) (lf 15906676941)) (node (lf 3539297) (lf 14899675230) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 828759099465662500) (lf 286739)) (node (lf 90068884532267570048622602) (lf 900825483422728232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162635) (lf 1008926170412744794) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105583) (lf 1130512370872401982) (lf 2105583) (lf 2105583))) (node (node (lf 1400971) (lf 819749699509993516) (lf 891817185730150462) (lf 1400971)) (node (lf 11215841098488869093392) (lf 9150503889449974857772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206729) (lf 134699301928968) (lf 15101206729) (lf 15101206729)) (node (lf 1040507) (lf 108860778528776) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 1008916277022687304) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 1103503964563554326) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 891813890684928012) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 1116976278525132824) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 8486484164185122619456) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012120989734) (lf 138001058676774) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506491) (lf 10067050518) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3375485) (lf 7453250308979743342630) (lf 1597587)) (node (lf 59926403915789) (lf 1026932871938015272) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9371972933313251541088) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007699) (lf 1103512763743715396) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 981884783653765174) (lf 8191291228506517274698) (lf 139275)) (node (lf 3959873587) (lf 1116987273641803820) (lf 3959873587) (lf 3959873587)) (node (lf 186922882973764) (lf 1103489670241091596) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117023) (lf 1008916274136809530) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 1130514567479771162) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 10335977498) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 8412697165899917639704) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 1116998268758081600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892553) (lf 1103478677137915946) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 828755800259641370) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 819738704125280280) (lf 1071947978161979430) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 125351439925288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 1144050653250650218) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 138002668650576) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 119856096297018) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 864791191127326774) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 134701181468708) (lf 6510288969) (lf 6510288969)) (node (lf 140203773386943) (lf 1071957875511640072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828746454143238280) (lf 1117018061242564708) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 119853881704506) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589652176) (lf 16845979722) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260711) (lf 792723704303190052) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 819749693805658152) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1008916274808094792) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288167125515646877738) (lf 134702523875376) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359067) (lf 11140792358) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 9060171816) (lf 882809992917844030) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 1026915279751823404) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1103475376321282056) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 765693309640589320) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 9371864823832450269238) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 16845553686) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 882786900220870668) (lf 3162371) (lf 3162371))) (node (node (lf 119857371897994) (lf 83569997578264) (lf 119857371897994) (lf 119857371897994)) (node (lf 13356277955) (lf 139646433312826) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1130507971080994852) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 108864000393286) (lf 3309873) (lf 3309873))) (node (node (lf 819750800901554310) (lf 1008906378532012072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 9150566957436944203852) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130534360165761072) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457381) (lf 108864805060676) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 792723700276658212) (lf 1106053)) (node (lf 95669055742090) (lf 1035933474257109032) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928551710733) (lf 1026940568922259546) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941713) (lf 134702925807678) (lf 1941713) (lf 1941713))) (node (node (lf 3020005381) (lf 918828891312324652) (lf 891820484265033796) (lf 3020005381)) (node (lf 106114751783085) (lf 8486484153190006341676) (lf 106114751783085) (lf 106114751783085)) (node (lf 8265082710607389065360) (lf 1130485979237498892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089211) (lf 6493992579054663139336) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 9372062982216054931510) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 16845586458) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 9150449835259330035736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878649893058) (lf 8412724209487914467392) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 1130511269750145062) (lf 16577847527) (lf 16577847527)) (node (lf 3277119) (lf 91269800181786) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3473789) (lf 792724799788285990) (lf 872488965)) (node (lf 97318390292645) (lf 1008926169741606952) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1117015860944126048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 100064887128118) (lf 385035) (lf 385035)) (node (lf 20669939748) (lf 918834384642457654) (lf 20669939748) (lf 20669939748)) (node (lf 14967005335) (lf 1103492968776024076) (lf 14967005335) (lf 14967005335)) (node (lf 1941693) (lf 765686709349597192) (lf 1941693) (lf 1941693))) (node (node (lf 12282175639) (lf 1144034161180262490) (lf 12282175639) (lf 12282175639)) (node (lf 1144019871287656622) (lf 1117002666804314170) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401457315920) (lf 16443015204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195163) (lf 11007066148) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 9371927857734559154200) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 8412634141893413404744) (lf 15503777987) (lf 15503777987)) (node (lf 16711983305) (lf 1130507971483648042) (lf 16711983305) (lf 16711983305)) (node (lf 3244363) (lf 7674611231267590848538) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 83572212318232) (lf 882798991359115306) (lf 73735)) (node (lf 3288719399) (lf 1117019159478976552) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1130480481410842632) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 134705073340504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 126452897726522) (lf 1695879) (lf 1695879)) (node (lf 135802102669463) (lf 8043681236124437119030) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 16443179156) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 882780299661443080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101165338640520) (lf 1117019160485757030) (lf 101165338640520) (lf 101165338640520)) (node (lf 9445602264933595545776) (lf 1035951066443415610) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181492323) (lf 2056280) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 792724803814817830) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642884) (lf 918828887084204072) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 1026930673317609544) (lf 14027399367) (lf 14027399367)) (node (lf 7315742797) (lf 1103489672657010736) (lf 7315742797) (lf 7315742797)) (node (lf 3490139) (lf 108863462883376) (lf 3490139) (lf 3490139)))) (node (node (node (lf 684626317392527492) (lf 109960223064104) (lf 891820490707484740) (lf 684626317392527492)) (node (lf 12819226791) (lf 8412580083304722071596) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 134702523547656) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 882786899952435208) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 1026926277217255488) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 1103478675795738646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 19059130380) (lf 8264916047727113371672) (lf 19059130380) (lf 19059130380)) (node (lf 13624729795) (lf 8265042170506912530496) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 1103492970386636836) (lf 15369789605) (lf 15369789605)) (node (lf 3424565) (lf 891820488291565636) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707295297670) (lf 1116992771199516712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 9371954907919625748556) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 134703463465030) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408231) (lf 13288276038) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1071957877390688292) (lf 1597573)) (node (lf 26941055131685) (lf 918844280247222312) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 9150621008329054142554) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1712305) (lf 1103490773510832196) (lf 1712305) (lf 1712305))) (node (node (lf 112709673787525) (lf 94567328989228) (lf 1071964470836396100) (lf 112709673787525)) (node (lf 12953460909) (lf 8412724198492798189612) (lf 12953460909) (lf 12953460909)) (node (lf 679955) (lf 1130493675819008012) (lf 679955) (lf 679955)) (node (lf 2105595) (lf 7674584199774221926408) (lf 2105595) (lf 2105595))) (node (node (lf 83572884127876) (lf 1026932874555457612) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956063) (lf 1008911876090232890) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862863) (lf 1130496975293464602) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211535) (lf 8781559983183671934988) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 8412616101106624823320) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 9371954901322555981888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 1103496269055787046) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 10335485978) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1071957877524906022) (lf 4630618117)) (node (lf 97318390243469) (lf 1117012562409111592) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 9150621013826612281444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 105562176487482) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 16577716375) (lf 1103503963892465676) (lf 16577716375) (lf 16577716375)) (node (lf 69826975227999) (lf 7305703361494888349704) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1253401) (lf 123152416636939) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 1026932871938015290) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556769360) (lf 16845766704) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473693) (lf 12751896638) (lf 3473693) (lf 3473693))) (node (node (lf 55528357437477) (lf 9371954879332323426328) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 9371864833728054919240) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030211084331) (lf 1103492970789290026) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244369) (lf 7453376403172240179226) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 1026904286984699928) (lf 1071957878195994672) (lf 1122439)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 1130485978969063432) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 1130534363252768862) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 9060565050) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 900819988146356278) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 134704134258768) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067233) (lf 891787498916200456) (lf 17249067233) (lf 17249067233))) (node (node (lf 6107160603) (lf 139646433312779) (lf 6107160603) (lf 6107160603)) (node (lf 1153027620096901296) (lf 1035953265466703930) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789603) (lf 1103473179177041956) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 91269397938214) (lf 3260715) (lf 3260715))) (node (node (lf 56628540137507) (lf 1035922479140667432) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455598217) (lf 9371981927318366765128) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 1130514568956166192) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 13289062470) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900803498022609030) (lf 125353386082344) (lf 936857586492899398) (lf 900803498022609030)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1103489669972656136) (lf 14027448525) (lf 14027448525)) (node (lf 206716307161176) (lf 81372987981832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 1130507970141470742) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 96766418878476) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 7527091320773662916632) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150485886046581620800) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 134701180977188) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 936857584076980294) (lf 3359031) (lf 3359031))) (node (node (lf 26940786647049) (lf 112155286781992) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1035940071595622476) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 134704134553680) (lf 16040911055) (lf 16040911055)) (node (lf 3391851) (lf 13959364688) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p36101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeba908c05b03c646740cc8db104e6086a907c699089e114c906cddf2232376a0b9c08d02e5482e88c8e3ca3ef03f407f91bf1a3d479e6ae91e723ee350a904c06d0006049a903c04721e14816076844905211dae38b882d0ed547f60228076a3ef475c0eb827700c61a6434b82cf067e07bc06680db032a063401881a7081234fc69e8d4f23ee087c1108c9ea3cf09dc03191e7034e47f46a1520390361cb28fdc81b0e4147e606087210dee1cb4097429181821c94148876f8dfa1dba8f9c17f030634428f8c007075147be04280871a3d47b602681cea3cf09dc04591e700c6357435286a10d2e193c326824923f247bc19d833f06820b3c16e91ed01be468c8f891fb022e47cc6da8cfd1ba2348c130817f010a1104045864d0c9601648cd80ed01d2380463c804308ae11640549107085e0e028f9cdd123e635aa8fdc08b232947ce10f8db48e5320ac39451f18d2e09dc19f82cf23e6010c8f851efa3f21a9435082770116479c1248063018e34e48fd81ef059e47bc900c043014947ee8fd8d3ea38701648e1519780da03048cb8708a3f7357413b808b23ce47e48fd818d032206540be80db0d4a1a841248063043e47f4900808b0d3203b48fb8d53235e353a900c261010e48043b486f10e3a33f4704805908aa0302900c261051d47fe13b806323fb0b3c0f751fb84ee018c0f782cf1b6947e635286a104ee022c8f38249003a47cc06380a4a3ef1a642e28a991a2e47d62718d5aa3e71a9435082770116479c1248697067e0b3c8f680a4a3e335ac8f7cdd103fe31e28f6c6a50d3e1a5c063917ea3d71a5c1048a0d0bde281a8f4c69713c227942f789dea3cf06bc10d51e58d2e0d341678336a3c7052c26451e184ae016c34b80c123361c841a086f7066e1d3415f81e2a36346c43a451df82fe049a8eec28d2222078a8edc82b0e91476602f8076a3af1a9435091d5849a09448e9c08f04e6473a8e8c251239f06a410d51cd90561ea28e5c0c10e42472637b87ad074d471e416871ea3031a9434f86972301463e327864300c2018c173918ea38b031c15251c381fe470606087210dee1cb409451bf831a45d28dec04d014946ee0a68076a3731cbc8dbc80b0e9d46d6093806d23671ca48d8c82b0e11075e04781d6a35f109420250fd812243f28d6c6fd0ea146ae0218076a35321048d3c8330ffd46963a880c10dfa1c920b9c69902e5075e139821683a3074400e81d6a3471a648d0c08d02dd467e0468172a33b067c0f14173821a05ca8cdc28d233303043b4919790561c728cac04b0149464e34c8451089a464671f91191c95463e34b80d301aa0cfa8c6c33f032a0644870c64d21c1462e34b9189818e032419f5187834e07ba8c2c05f00f9460e0318277034e07c28c0c0c901ea45fe1af833aa2b3197c8ac86c8a2fb007c01881ce87bf01241ef517b8cca45e63649177907a1c1c417c82f0d3945d634c9173811a05ca8b8c3a3099142fe32f90bea2df193432183bb08ca131a8b6c4650a8945ae32f86808673193432184c8866f0ce406c8336a2d31a5c13d860b22cf036c19d513f8dba17f436947858cf60bb409b82b105c91c1638287848e0744fc3c341b1836206cc32b4683895a1f2c3418703104d45668ac883ca2cb04dc17351638cc219fa8b0c16502e9457e32f9144a2bb207c8adc8330ee91c0641087010f3e0d0a8acc707103a1a0a8abc46b0c45451e34e853b228e20c28aac66f0cb21b9c177868aa2a71f8c38187a10689454632f86828f371c1c3cd514f8cce1b2a8a6c79b0689452e1a282c522931e6c3bfc83f0efd451e41987dea28b1a3c36551438cc61a023bbc777068a1c043cf5141907a44fe41f8772a27b0ae4880c69d22021dda89dc2a9057144e624d84aca26f178c35d5135855207741614817902e18e2899c48d0c451f1e41187c6a2631a5c33586d2a25f1f0c3e7c83f0f9d44b63808783058944ae8918656a2531cf4893c8230eed4496151829b01bd183630686baa24700b40178564a24314dc3f0c82110461f8288fc66706360b0a88ec01b005e0e6278ccf190452419288dc05f01ea01da871c37721c54466048845f06ee102288bc1050231445608c802d03a9444e14791118e9220ac3b4510f8d2e1b84886c30b0d75442e032867707754426405872e8b3b019422f85938776164c2ce8656a20f034406b8032a20b15cc881c69d0fda44064118834835b06ac0d68656898b19dc262806508be0eea87fc091192243f62308408a1f711a406f50f98a0610ea87bc6450ca2131a87ac44308f143ce281843ea1e3017c877c3e300f543b632c866b0d1543ae34b8b6ea1d3017c07a807aa1cf017c1f0807aa1cb20ac3de50e38122117c20050e18c86131a265c4cb0c8e13122a1c5430a821aea86fcc8909c6324286bc09106e2435a86ec45900ca0f4c1b783ba87bf017c07b83df00f5436e22d8530a1b3017c22c83d90775435e21084570801435634e8343106220cc3ce50d38d260fb42eb90d189ce1a743e790cf907e20ba866c275042d432e34985d707da1732864c6810ada207c3f5c8330fd5431e34e8767102220da862c64d0c7e17ac861c5030d75430634983ed09d942fe34086c9103a42f641f883c82db04540b650bb89b61a1285cc6630d0542de31582b6a16b1a541578311060542ce0d7827103ed) (ReplayFast.packedGroup 6 0x4ace1ad82faa5631e643d952af811608e410b5227a44e0302956c04d047606a40e750e588f6439438e52ab9b620bfc6ea52a9811e4a1a953d289068d4a9607882a4a547023c11b8218a4e70a7c12651ff834e47fa6abd2731aad4a869258718824f03fc093529f85fe082a94ec697031a4a6e136833a8eaf1d5c412522f906648ba94cc285068d4a5e18b8342a52b09a410d475790221d5c100478990661e22949d2831a2d4a4640f877590661dd4875528f853e073a38dc7990e354a36078823f05494a2e04580f1047e46f2944c8210f3d4a1e0d7827104354a1640f916a9a530f0c69452838d3202340b7d283031e05ba941c17321c11d863b080150df71f7437d528184d607ba93fc68124fb1a7440f8833106149ee3bc927990221d5a93bc64324eb1934261527399de05046325271855649a415c526fa46a0ae2936c6a50d3e05341ac51fd818e034c8fe526b82920d62934c77d0f4a20a48b546838936136434152678d2e0d3419b52658a9e14c23e8c8330fa1494e28384c69043208c41052398e4a03028fbc48f0a9d1f1641987c4a1d70aac15c479b86821e6c8fb90eaa4532c943cdc6970f360c441908bb08f371a5c58a8317159d1e1e1a1879b0f0d47de18d8ac0a3d31224311518185560ada8bfce13089e38728bac18d067d05ce0c581729ad70abc1908304907b20fc41e915e80fb1a5c8ba8d5d00fa27944f091e924a6278c32f85a713ba17542a9869913b2274434682ab0936433a03ec27f22ea479c03e8d8f03f207f46b58c7922fe031c8c0517f84fe1a7c35092070c4545d603e827f0d4a1a5c34f827b22ea45fa86fd0df18c145d613d807d04fe190c34b864d01b606440ca860b22ea48528cac25504ae36228c5c0591b9247dc0c3812e80fb09fc03e924704f62a7432186970c9a34ec03182cf067e07d40ca91758b46133254ec69703220b4419f4a99818e03348ca407d953209ec8ba918b00fa05348df8cd3018e480454e80e51935334e34b9264953b17b418786990d1a334c0fc8a9d153648a45394cd383ae21a48f08cd2953b1a64346869703f242fc53a8a9d2453059491f51bf8d2e0bcc178833680fb462c54c827b249e017c34b807700fa032c2d7860aa31745d454c81d72472462c00d91bf23de48a2932c33f05da0cea919c0610322499a8c5c1d7231646fc8f78a99247245d4914cd3d23c207f463242918d2e182c2208290a3c309ec12b805b0d2e067c8f084410c1615fc8899218a3172a6413d923922ea095c0ec805b03ae1a6434b802d004e00bc8c580db0c1610242bf818d23de073c9288d3d0d3227644f0917707de48a28c5c02f004e00b454c827b247245d412b81d900b6075c34c869706760d040e7925113b22784434919b08820fbc30584090afe48a46e05175953209ec34c869702fa0cfc16891a124612a6613f923324ca462c0be9175005e023434c8a991aba075c34f86a11a7a17146a7840908ae188a8c5c05f02fa462c00d92310296499e168813ca317017c8c54a99a4661a6454c89e114e207e40b39266a31748c40a582d1231601da933ca71061e1a3491fc2ab247d4996919817d0d32499454c89e114e207f40b38c6122ea041c62d5265a46605f46ae825703b2016c0eb86990c96190c69e85c524ce48c48ba802d0036073c9289264a46348c467752679aba075c9198d3d0b8a05f40ec864b0c8605cc93481831ab6319425e81fd24cd49a60ec86990c96190c6308d2f03fa4464933c5a523d149968f4857f24c7169488c92288beb016c391874f018217d40f45233a46607f413f888518ca49860a68ccca46735740ec86990c96190c8f489e10b4a48cc88c925d8b8a353a92dc0c1238e1d6a3acc82b0eb14816350869f22ad47ae077807694ab017c07b83e300fd1bde34c8dc1223236f2378c05b04b6030439086f70e9a1c74378876924b52216923805b1aba096c8f386990c96190c902923918ca07f492e8d4f223216946a584530b0a221452a925f1a7a47ac8bb525d80b6096c044844f01821c7439086f10dee1da43a6925d1a7a497e0478273042e086c10e819923c1497602d825b24b71a5c8ce82bf066e0d04149525980b646740f385851b79495e8fd919ca4ab03fc8fc52538b5a47a2928c1f903fa31a2902c05f00b6096c34b924f00ee031c06480ef01ee0cec8eb8c9b1aa60d040eb8083240a088469e524f808a3332926c14b00ed492e40d870ca4931a6464491191909491e8f38d3aa48b016409452438b8a3672920c699089e114c6ce91191b3147e602c91f8a47f0adc3818304a47b20fc3c3523b8d32024488c8405196a109471b523981d2319291bc2b7246b4574340523383ae34f2918c17f1a2d48be3ba82b6a33336742c28e328ed71dac04d4717905a1c5a8bbd199051d433e31c869d219e204a365d1770d951c1e383883d228948b671b84bd1ca147ee8fd874ca457016c90c52299b3a322490c80e92225489e38e882b0e2948060459200a35f115c8d751f1889e114c71946ff8f66030437f87268dfb1d243a886f10dfa1c243d891f0a44b1c84060522381821c7439086f10dee1c243d691f1a3e201c2910c81b0f59487e3a887dd0f61487602d805d1b31486e0cc821aa433067c0f252178b0a484a8d7c08b0d3246ba90ac6a50d3e1a5c327864305ce0d7c19b521386ce)) (q (ReplayFast.packedGroup 6 0x17d495492c925c24c1c53a816f23de05f406380d901a6014c0258ca7258a32c298ec5f501b2034c0d381f1199a014498dc5a703a94c6630f8a74a62f05bc2fa92a923de4c1c0be805725924b84060872310161e5c390881b0f5a29d406380d901a60ea42bf931583ea0a9415f834106454b1602b80c10e46202c3cb872110361eb438f882d0eb60f0c1b183a90afe07c40fa8199057e082c9628322a62717141fc52e184be4b82988c5070746190c32684cca5bb1c8440d87ad06c200c402b83c325ba0ea2983d2c908a635720d2d1e51c11068e0d281a325cb177c86752db8d2e4b92911c25f05fe0044009816907e2084253acd3f0bea4b6c53a4d2980ae488a37fc6ff075929d62fa91e71a8a29d42fa92a923ce43840b791ef02fa015c35286970d3e357496580c10e42345c69e835b10360bfc5948b250f5a17149884a759aba015c0b785f523ce4aa48708d4523de05f406d80cd0d324c1c69e85c525960304390881b0f5a4c4453a8d2f22321024695836106e234a41d35311a596036c06680570d3217bc6a791190812352c1b083710752461e1e18d4894eb0bfc0b785f5255247bc0be805701821c8c4058797064a0afc95486a50d2e1a848c38d390492087c53a5307a3de345c9838d3ca4ab495467a530782fa0bfc983875b105a1c7c96580c0a61344647235307841e0a1450451f1a3e238fc2258e4aa5af1c7406052c9a5b617d2870d2e704b236da2facd3b0bea356c0b78d172592438406d80d90d2e4b5c305857f02fa015c34c8085260e4c24516844d08a24b4a984c0e901d634fc30a8d52a60f03640668199033e4c22980c5991bb54b2696b85ed03fa4b2469f50e1a1c2064469d82631a894b5e870819125ae4b7e96f826504ce364a96fcdad04c6387296bcd5d25ae43840c885f502de1a649808da91c3634cc9838dc905fe4b7c22784532417482c72352dfa60e37240cf816f1a6602140be80db019a015c34c80c10e3e1c84416881b0eb61eb410885c51c8e44642048e3d06c20dc42c292df1c594c1e0b78d33010a05f406d80d901a6033402b8699043600c40cc81a90812360c72381fb0072113c51680c10afe161438e8e3d10564c1a986c21d051d4c069809292a60f1c24983530188aa4b5c870819102fa015c04280c10e421c8c40d880b0f5a1f6c98693011a8a353c36284e30a254c3e34c86971b6e370436284e318414c0606d80d9019a015c34c83e7081200c41b08371043636ec6c493010ded4c3622a92d702fa015c04280c10e42206c3d690e10322036c0668699234a4464204836106e2015c69d8d4b1a924c062c292dea34b1a648d28d44a5f717145a752d7a1c206442fa816f01b21a6407480e301d6345c6a28d5b1aba34fc64d8d53255e46bc69e91a59a9e0bfc2e284e3169d43862fa90e0945b46940f245f58bea064c6774795863628322fac64f0c86049469d92fb145a0c3c175817d0582098c2fa879501fe015c96b52cb8d32113c22992d2a4cf44440f3479582de345a2fac16f1a2e07ec0fe82c104c605f406d80d900ae1a5c0428d3f25964b340cf82ff158a0c8c3ca87971036202c3a685f503d24bac6ae4a2d945a3512904c5c51b6d46f610f8cad237a35ba888d111052528b69858d5b25f634ec0b78d1724ce28b4904825704ba34fc69e829f03ad48260b78d17010a05f406d80d9019a015c34b8d43069a34fc07493011aba182c2bf82930eda206c3a681e524324822984c21b1a794c0669f845524be1bc469e526782de345c07f808502fa07f40fd8d431a7e4b349849266a5f74c0497d930b832a3512984c2bf25960974964845523f14c1e1dd83bd00e146de4198815902a18e2516c0ff1a76036402b86a30d321a5c3508337057e46dc6a784e3260e095c12e82651a7e34f46ae92af193618546a9843b082228b2983c05701fe05f496bd2d70e631d443ee8731025d46de0be80db01b2033434c84090062086c0978d3d0e5e09748db919ca6030d0469d816f2602345a982c69713f24c0e18b89e6a60302141608263024a05f406380d900ae019c6ab81270e5e202c3a7875f25ae07f40fd8d3f259a0a9497fc19f05fe4bf610e820aa5f7049487052d58d321a5c96a831106362d4a97cc6990d2e2b245ca832116394bde0018128a5eb015c0fd803900d94bce17f8322a5e3492c3b652ef879e3862976c3d11c314bae2bf860aa5d337349518d84a5cf097c12a8dd4a5cb168c30552e38b8a391a970c2671b99461e06c80d3230d4b7e1e183a8a5bb15fc0f852db81b6036434b92d98b36182a0b7c0cd0d3205ba96bc0d9019a46740f19209a43634f28dac05724121f743a881e3001e00148da520980ae1c443989208a32711548c951fba3f6079a96ac6990d2e2bec18b8ab8a5a7353c968d1191a954b3e4058796a59b34f49518d38a59703ac30f8d52a593184c6ae52c781821c74415876905254b161a0821d05494b0e6ea82c119f14b0634b826d22e9445e88b8d42a57b1e6c5924e05828238128e3c0150182471c3794d679ace36c48e7c08f239d445e69d81fd1a7e19f488b92bca57f0b4493352bd827e35141a682faa22f4af4187867d027e193c3218ccd05f20bac0289116a5774aec69a52a383524a8a95ecd3b03f634e295dc2ff1b991e9e40d87a6a57306a412652b784d2362295ac1052465) (q (ReplayFast.packedGroup 6 0x327c6ce91991bbe07f40f28013075d327e042805701821c8440d87ad06ce327c9a483a6a6c3023c38e882b0e12015c10d81a91ac200e40ff807126930f246d24c9f86ce015c060872110361eb49a443eb811e021402b80c124ea02c413492a3255e085c10d821d0046066464f935f07d638ca9afc6a30d321a5c34f84650a62037c9aec0f90a9d0fae38f882d0de61c744158715010a015c6ba8cb500720faa64fc08500ae030438f882d0de6327c01c935d1b3a0d9c0b1535d80ae16140fd8a2c993f1c7c41686f3010a015c6bc8c9f06ce00dc0b1534f84ce02140c0805701821c8440d87ad1b8236249ae8dbd097a4d3a9aec057242d4d6693a8e2d061e193c3218dcd1c96023c9438dad26b247c41f784bd05d6344c160816515814d666e6808f250e36b418792df0302021402b80c10e42206c3d693591c7e12f42fa8d12a6b30d9c9ac935b879239729acc057074d4d5e390881b0e9a1c7441587091b9a023c9438dad061e4b7c058805725d209a40fd819b25ea086c0f1813f004600b415f82c1027a344a716c69708d238b48dac27925b138b623481810c264d447169355097a4cec6c48dc71b6233d40a081fd058246d29aad3551c66110c3088e36a6ab112c22293538c2239029a8c25904c63632716c61308d2060404280570d2e0304390881b0f5a1d3471693511b7a4cbc13a92eaa6a311a40c08085097a4cec6c4934f8bea33d299dc69704ea1664305532f80ae36646de8ddb011e09d410d81fd03320792716c69708d2015c6a78367075e0e9c2bf83c90c1609d46e345f581fe0b048fc41a59cbe06941308453010a015c0cf932f0b0a4d3c51643258bea02140c082ff064917d607180eb0be90c9672f82610d32446471e84530122015c060871d10561c541928deb240a39448d78457194e3302192c699223238b472f8e3d08a6098402b80c10e3a20ac390881b0f5a4d44031872310161e5c38f882d0eb61ef4058826b2526394499d93330afe07c40fa8199057e08442f78324a677024434c836126754d4672f8e3d08a6015c6d4858507594d3e0fe8dea9c5b1a6488c8e3d07860f1c71690d71ca14d366d48e5f0c96190c71e85a5269716145b352af84d24aba0d2cda9034a479a93ad2751ab54cbe058869704da4cbc19d53498b0a0eba1f5c72507d6058a653c221194d4d1e70a91e51c01329e6538724a68b00e403853439c1e0cec1a68df8a68302c434b8d8f9b26363c19d531f857e0cfa949c0910d32115c07c92930811462e19f82dd0999363e1a68d8e953b1cb40588697067e0afc8c58cf5153a36d293ac6430d324c7c88c9274a67f1a7c3508622a67b015c6d68e3f1bde38c40fe803b078601c299dc407081611da392c037013517ee06087250fba20342fd533988b249da99bc057233a07f46fe834d1bbd47b604884630d3247b299ac1fd22214cc6221805706ce4cc2999c05726630f1c1d45111a2224672997c34d1c11058e0b180149a93015c943821b1b5206a41318d491b0532c665880c0a65b20ac3de8476a5a71a64969531f89c6353a969c09123db102401291eca34b023c10d8023234947b634c809123da10128d2c6a50d42023c10b821b01be06a48d252c980220e9a949c02501bd47b624680dea34b03cc1284e1d811e09d410d80310d32118c2044d49818207ec01c8cb18e42492c03840b181624a4a3b0d2db1bb6185471b45f5998246bc728417d998a46bc72a40b182fa03a42fa8d3f196205f40718c9b01d6354c8d78d4f0bea4aa469e92c91aba171434c8d4501620bfc1b28b4f1a920fac2178b42816305f40718c9b01d6354c8d78d4f0bea4aa469e92c91aba17140748d3f016205bc8f78d45234a0bfc6ad819319de03fc3b08d39034e08fc8f6476180ae00e40ce8761042105f60be92929533344c70e80ff14eb0bfc0b4417da59229d40ca92d315321a6434b931f02fa352c88c917f26570bfc5a98b4f0be635720bed31f2592036406d85f5153229d40ca931d03264b4c0b792a923de05f402b869901821c7c41687370eb61ed46ae8d4b22324ca407f816905fe3512994ccff1a0e4c9e9119312a64747946da4a75a59217d453a8a9925a64aa46589322a64b4aa46da53239a7a35746a286990d2e0bfc6a58b53169e4464971c6c525c51c9e39380c083472dbc107821107ea1b040d14d119a22138c68353219a26113c683531da63a097c1308e0f25b6387298ed2a91b6e36f496d92e0a5a74b4c9649319a596357298bc81b0de94c2e37b844f1b994b4e96981950bea4aa4964930b260f4b84983530ba5a64b240b28a9902de17d495491ef02fa031c06680570d32030438f882d0e6e1d6c3da931f1a9644646ae930b1a9e488c2e283f5041e102c04c821d0156326a969cd5b15321a6427192d2a3231a648c853079b6e098470e52dd88124b741b88e0c95332a6453a85f5196347946a14a9995323512289c6c50a252a6654c9292994f102c2024a99999a2a6498c816f0bea4aa48f7930702fa015c96492e101821c7c416875b0e6e031c066931f05fe4c740b48cb10022003c653820b043a029498b83c719794c7e2fa92fda55234f254cc5f5255205bc8f792c925c24c1c0be805701821c7c416875b02ca4c746588ccd02de17d495491ef193634f469c8a99033a4bf2658cd3d1a720674111820a994f) (ReplayFast.packedGroup 6 0xcec1a68dfc9b1f49d4234864308ca192c2d280691aba037405886970b8a2d9c2c28d8e968701a493a84691aba1d2413084610882037404280b100ae1a5c0b380c10e42206c3d6874d2682067c2c2933103d24c7c7094749a4ea11a422d869f0d421d243114b4184b609946c6474980d21d2495493231b6d1d26034927508d23574230846508b6037406880b10c96190c2d2816516821d24094c6a30d42024c208843b02512d0634b8dc11c26085c14f833a82531a5c5a18b470bde2d02034d2750162193c321830f0252038407480e301d634fc3a482ff1936022c034817d21ea48ec6a78d4b1a7612f430982eb19de35748dac2c11c8b1714560417d88b6119471b40698252038c0758c9b011603a469f874905fe038405880670d32192c32183a300d243d43098e4502fa16948d784051b4210a42c2918707ca2cca87ac06304d6037a034d27508c201a2722c3a30c96190c30985a51a9e357469d85c526951d2669e92af19350fae65e92af1b85068e6e692af198901a609480eb01c603a4059927500ae116c64f8e411bc632f41b392af1b860bfc2e28163105a1eac1d380691411058e39b875b0f6a068a094c12902c60faa377c697089246d48c843eb8d324b420b1c16324ea1a5c094846107d6114c2228d5d236a0fa6048869908c210241b88361005e009434b80b10a621014309848904be021405880571b42378c713819f03fa00ec1e180710e1220ac3778749002a467407f82bf19c2342c09e81491c01058e34c92750d2e02c409484610a6214cc048840906e20d84202840b22320fac12f8181010a015c060871d0e4220ac40d87150f7a1eb41f48e210076058c69d8d971bb6391491d8221013539161e684749b2f024434c840906e2009420286a104d64a4c06f80f121e5058e09480910d3249d4230840906e244641b083eb04be02140c0805701821c8440d87ad07d2388401d871f105a1bcc0cf816287d3015c8c383a6825304a46a7436984f24b6a094d27507d604a41b486990d2e02c4220853105fe113c22183e907de2d0c6cb8e4509123952722c2791c89365e187864f0c8643d430991f11b2e36b425e82c105d62b0287ac30f0d4a193c321869f1a9612f4175879b06b62c92722c6970c1612242cc8e3686d30e8c225844526a647c2094c3eb04be060493a808500ae030438f8721105a206c39b875b0f6a1cb41b490f5034638cc25e8d0701fe04a40a08e44a1eb0da41f5825f010a060402b80c10e42206c39692750b0e4b849868d3b21ea17d471984bd1a0d4c3634b91b4a5c3015c6cb80ff0252050472e50f58d3249d434b80b10b0e14c429983eb04be02140c0805701821c7c416875b0e3a20ac3de82ff0a0e34ec0cf821107da17d46cb90f50c2247b69168d0a9c9f015c2bf8a2d03fa4c026cbce3f097a344a2fac181010a17d22c3c46508d238fa1b4c3eb04be02140c0805701821c8440d87ad0e3e20b43da875b0e6e0bfc93a85070d1a161c0d187ff06d20e9a3ffc3c91c890da63ad808500260da410885bf21a1068e17f825f03020214346869709ca488c2e281a28ed71b048674587a4ea1a5c2c3876b1c9611a48da476b87d6097c042818100ae0304390881b0f5a1c7c416875b0e6e488c97082791b2d161e8f683eb04be02140c0805701821c8440d874d0e3e20b43ad82ff24ea141c34686970ed636746ef819f03fa084410592190bb2155c2e485870ffe20cc42086c714191dae1f5825f010a060402b80c10e42206c3d6871f105a1d6c39b8207061e49d4911876b19e609f41d383c90c22393a970c3eb04be02140c0805701821c8440d87ad0e3e20b43ad873724ea488c3b58cf2a3db47b43098e4aa3db0fac12f80850302015c060872110361eb438f882d0eb61cdc93a92230ed633cc1378d97a6b60e9a679c0570d2e327c1d383af079215fc3058e5c993f116c2348e548ed7015c64f43eb830249d4042869907d60f9c048911908c21014204840b00620dc46798d3d250e387410d821904d208746cb91911b32376c710844903fa00ec91d876b26c5365e34c911908a61114718817d267a00ec950809a99e71a64230809108120dc41b0802500624464187805719e64a1c70e821b25be09a4060871d0e4220ac40d87090f5a4cf46cb93651b31365e02b83a7075e0f0c2c28d9699e71a6434b80b108c214c4299809108120dc41b0840508160f9c02b86f71b7633cc1e187a90f5a20ac40d87bd0e4211d40608dc304a647b497043eba6b20fac2278d4e87d74d64133818124ea021402b80c10e42206c3d6872d07d64aa46e0916f258736f425e8cf501fe04a40a08dc6a2df4aa41b38cf380ae0e9c1e48dc6993f0f1c1d343eba6b2099c0c09275269e0fac64f92750302021469d808f04ce015c060872110361cb438e882b0ed20c3c9a480d526ca12f467c81fd19e64c3410c4cf38e42206c3a6871d10561c2402b8031033206a40f281e30afe0b048b78cf3077a4d1267cc0572586379c67c814102594d96047872110361d3438e882b0ed21c2413380b100ae376c0fe9363043a086401681990352078c6ba82bf05824bd4681813f02794d8e133828ea693023c05886a30d321a5c34f8217043a4d242328531234a153a9a4c71d10561da41338ddb03fa0a3a64fc267010a060402b80c10e42206c3a687ad0746)))) (q (q (ReplayFast.packedGroup 6 0xd8634c91191c26015c35186a106c2001c1b280711c1a07ec6b783d50af60154945843b07352fc63628e468def11ac35186990d2e1a8466086c50a2211c41f98bf10dee4abc21d4cc19c8e37241f992af082233026a4c6f100ae01a46ab8441010a060496f80c11c4e35d4391880b0fb646646a483d10302110472cc5131cb1389e38f882d0eb61cdc0c0808523224d5c9118e26a333060422090f59b52144c6d64d499c423522713c71f105a1ed422080cb01a201a4042919107e6102c20684111c62331402780a69a931a6488c872310161f6c38f882d0f6a01a46a4935705fe0ecc5964d498302110406e80d100d202142898d491c8e4c4c6e44e218e3e20b439b871d10561c240c08069010a015c003801100e205a40fd82ff259935d603486990d2e38f46cc8e3f0d8a2d4c17f8dbd254635d40fd8a409aaf060422080dd01a2021423184671c66366413180c10e3a1c7c415882d0e2a1cdc3ad87b519460fcc003922319a736f49578217196a087404d4ca384c6032c0688085081610342088e21196a4abc0278dbd25fe02a2442c181010a015c003922300e236f40fd92a31ae91bc60428057088a0f1c378861325be328c70d81831109328e378861325be0f1c222808500ae0604442c0c10e42206c3d686fe8f6736249578ca28dff0e8c1d383ad06c20d9c9a091991c951bc61e38445010a015c3788e1b1b26060c3098d5d25be161437f471b995a4abc6db46f1888a021402b81810de24b7c060872110361eb438f882d0e6e06041e3844500d2021402b83a7075a00440b482ff23924d5a378c4630302037406883c7088a021402b83ab0182097c1318d4f1b120d9c9578217074e328c10e87b308221c6c39243ab80ae1c8440d87ad074e08461b38d4e80d302c434b927500d2084407080e901c603ac6a28d3f193609b419d808b1aa60d3422d92da84231a5c10886f1110a0eac13b92d923cd0eae44286f125520eac10880690d32383c6ea911906d243848bf8e26910b1bc434c92750d2e02c4108853100ce09ac44291e5067e0b748e080f91aae055c87a816510ad221613f821107561bc4902826b0ec202c434c92750d2e14c46cb806922fe4b4a378c3ab24ea056c03393010bda499c9a18b411a9612f491892151aae491c96585ed010a015c060871d0e4220ac40d87090e5a22141398d3f03fa1bc403692f719e922160588cd3110a34fa9a1d267075649d434b80b10c9e190c136833b067e0d3417384bd1a95499e98085ed075601a434c8e0f24ce44648bf5301a40a0eac1088d5d0c264c0498f8da11bc6095c5a1531f8c223572980c0691a894b4e98e8e26a40b11ac93a80b104224812933d2df1c4d481634c86970a624706351869f0a9d389e1d5927500d2021402b8e199c1e12f467f8e1901fe05fc0a091c0968702c402b869704f60cec19f860b06820afc2bf8599260236640fe9266875708440348b4307564c348f38d448ee3030438e87211056206c38487ad00de102600383a687572d0c1d18211010a015c3258643075635742d284531b4a2d043d6881b0e4203040b38d3f1a7616140fe8a06875748145a18699016208440349359263e112c1d583c907861ffc70c8091081209ec1b892d31c4d0eae1088b43240a01a49a193590162015c34b860b0afe184470a8da11bc64d1c19d81fd07560d043b853598c22368412b8de2a63f48145a18697016208440348057263e0f2470c827b0676182c1a0857f0c224d1c6d08de3075e07f43b8c7b305261e643b8534786c20d9c9a08e40a63f48145a18211010a015c98f80c10e3a1c84415881b0e121eb41d38361000e0d9c9a080711bbe07f46ce531f80d2059c69f931f268709ec6a2531f8d2e182c2d7861113fa07f46d04d8f84f2363a902cb430d3249d434b80b1042214c42998069240a37f61e3844500ae363c13d87bd074e0d841b393411c252d0e1d1869924ea1a5c05882110a6201a404280570c8619346fe8d9704d62d0c98f8d5d23e24d14130935301824d1c9a18e12a6a7056c34b92311a8a4d2616e833ea68f0d9c13580630162015c351869f0e42206c3d683af0afe07c4014935d21e94d1695486970c8619346db9343867e0b74264531f8c2a4d1a5a1cdfd01621a6493a8697042214c46cb8d4f00ae084493a86990d2e02c42988533078e11145a14d8f888a1a5c305857f1b1d37f610886131aba114c04280b11bfa4c7c02b8da50f5a206c390815f0181369622983a300ae36941b08367268246643ff83aca6831a64991c09108114c7e34b825304c2099496f833b1b1236841a6808f01f24b6e8c780de9b4b114c02b83a7075e0f242c28da49bfb184c6ae8dfd2393161469d4dfd80ae084493a86990d2e02c429885330c2635741e384531b1f1ef41d64b4386ce0e9c3dec7a910561ef423d4211a4ea1a7c350845b08d2188c058869701ba01a493a8465268649d4234845b0d3e1a8431180b10d2e0374034927508b6084470a833b069a3802108d27508d2116c34f86a10422188a3a4c3c700ae363a108c06924ea11845a182111c2647946fe421182ca2d0c93a84691aba1d2413083c70882037406b808500ae0d9c2e292db03e2066410891c90eb94b6e1e385af16694b46060872110361eb41e38d8f86ce0e9a5a1c06924ea1d2423080dd01621a5c5a18d8f1c26) (ReplayFast.packedGroup 6 0x357498886bf08c22fc413080c10e42206c3d6872d1a91355e1b393129a930e9c0088367025e341a5f8c36123ca4c9235fc1a51b91103e326836d06c202c434b826b067e0b7432183a308d213321b6cd4906da060469484651c1d0db66a4836125522fc49838069010a015c34c868d0d2e030438f882d0f6a371c6db8e0f1aba44642328e131c360dae2e28d57169e30941fb836b06da0c0435f840f219d371e1b092a917e24c1c042805701821c8c40587db1a9201a434c86971c4e144c6e382ff169e2d4c2e285ef169a168471e84611c65371e6e484651b7935265f8836100d2021402b83c71b8e06040bf8d291aba33fc2308e1306ce355c3db881b0f5a35226e3c36125522fc49838069010a015c0608dc70e3e20b43da8e011c3635742308e1306ce355a700c36125522fc4983808500ae0304391880b0f2e1c8440d87ad0e3e20b43ad87371b8e032c135806300d237cc17f81690022003c999820b0afe087498a4df3a55237242308dc18e42206c3d692a922de37026e3c3c717e20d84042805701821c8440d87ad1b8e4c446a4cd491be5371e042805701821c7c41687370e3a20ac38483c701960d84135806300d21a6434b8d7505fe2d4c96281690d8a38c407e800300de33a409f8d7980a6046a6bac72310161f6c034851326ad3526135806305a607d42bf83ac97e30d849548069010a015c34c868d0d2e11a423184671a522fc47078dbd1c7a38cc361c2ff04be14465a78b53018217042e386c30e3e20b439b851102d134a60c081831c352fc604280571a5203045f88d4904be37ca6a4c36125522fc46da4d2988c6334e1e383aa97e3119c234836104d6018c321864d0bfe07d416984cc84231c8440d87ad04224cca49bc6151c012216058869711090d86058869706c22216136833b069a350a3ded1fb01811bfe0c18d5a880b1a640479209125d0d861b084050c3e3852202c36100d202c434c864f0c861a5c37f87bd0c2610146a59119097a0bac9908d5d24820b0457d85f315ed101634c84410d2e02c4298806902b60e8c22991f11caa0244202929321ae1214134918725762cb23dec4410d32184c8c98e5f08a6113c98491c88dff34ec3de8361110a060404280570c264b7c060872110361eb439686ff1b4a17d46a584bd19dd1bfe02b92e126b61bfa442c0690d32192c321869701a2037422d846508d2118464f817d1b4239042d28585183a2d3461085c5062e4d3c5c7829f042d1ef61b0806901621a6434b87bd0c2622146d48da11b5a1b1407c8b53126e24e406f82ff256d22160c0808500ae0d843de861325be0304391880b0fb601a434c869717e20e8c88c8cd3110a0bfc5a792e316a5221603280b11a5239446e480f9110934a60c080690a25334e0c0808500ae030438f882d0f6a1d6c39b80690d3239549ab919101f20bfc0cf922307e6233c105840b013208740558cc497e301a405886990c96190c34b85a5239235742c2892b169a308417f86c5238237223dec18106c201a404280570d321a5c06880dd0c264b7c060871d10561c243de8d7508b239446d08e550d8a2d4c17f8dc32546086c6be801d005a4bd409f811919c11ef60c0808500ae0304391880b0fb601a432586430746169487a8181010a015c060872110361d3406e80d100d21a6434b85870b0a2d3461082ff06421b146e4921b03d1161e99c8e548a23040c08090ce86c32fc42888d9306c2021405880570d321a5c66985310c2614cc96f8e19078e1ef42c34cd380d20214232846908c2383c6ae8e130b0a0d9c9988d5719831eac651c82d0f6914462888bf1888a11242218613232114461b0846b01621a8c34c86970d3e14449324885811e09a406f4749812210122c3c057078e1bfa288c18106c2021402b846508d2118496f80c10e42206c3d685111b321d246ce4511810a060402b80c10e3e20b43da875b0e3a20ac38a846108ca037406880690a220f1c2c38e3319460fdc1f985c5000e334a288c0850302015c060871f105a1ed43ad87370e3a20ac384846908ca118403485111c66328c44283f28a2302140c0805701821c8440d87ad0e3e20b439b80690a220bfc378d2c902d11446042818100ae0304390881b0f5a4d5c9a78585254634a499881fb1af10d862358069010a015c34c86f10dee144470d8d931c1e060c88c8e130c264b7c6ae80c10e3a1c7c415882d0e121ed46ab92ed06c11bde34c84470886482a288cd490de201a4058861325be472469d8699223202140c0805701821c7c41687b500d21a5c28883d119821bdc17f8b5317e2397237bc72310161f6c38f882d0f6a060403480850dee4d5a660c0850302015c060872310161f6c38f882d0e6e01a4008816905fe39649ab45118d32446438f882d0f6a01a404286971c42144417f8b531aba2fc69898bf08a231a6488c80650e46202c3ed871f105a1ed40c08069010a02c49ab8cc10d8a144429a91c11b8d472634c86971c7a38fc3628b53126e0bfc6de91c184d2023c10b91998542037a6a4c6f100d2021402b86990d1a1a5c06880dd0882352470d8e0f030644642338e1325be3574060871d0e3e20ac41687150e6e1d6c3da8d57000e0044009836b06da05a48cc8db706021714612820d07ee1afc9725199a55e085c656821d0822026a6abd31307e636dc20892af1959)) (q (ReplayFast.packedGroup 6 0x37546ed81812232119c99d8ddf06d236c49558d8d26a2067c5a78b531c9e03042e38b4d0e3e199441685890e6e1fdc0b488330206040440a40bb88d6069434f86a10176188a204c3a30c86192c2d286990d2e37546c68def1bd608463628585184102ee05d83c700d21a6434686970bda0844187827b0c1616bc2d68bc9217e2f1a108c0bb261a02c434c86970422060469485310a6637f2108c3c7034a021402b821125ce030438e871f0e4220ac416881b0e121cdc3d683250be60bfc6c981fd081201c22f9c069010a015c34c8b2d02d2000c038806f0b72445c5a84325810a015c0d292e701821c8440d87ad0e3e20b439b820700d24aac3784211834a0c94108935104ae364a108c32501760f1c04280570d2e03041b08e1d04ea4bac1084361810a015c060872110361d3438f882d0e6e1c7441587690e1201a46c48db703fa01c4001800502d2078c1888292864b06946ea8db11c3a0c9205dc46b034a1a7c350862301760374058869708d20d84694934923e50d8623480bb01ba0e8c05886430d2e19348c58463034a021402b836125ce334c060436188c602ec95483c706c102ee23581a50d3e1a8405d862285232d046ae40bb81ba069405880570d2e11a414880bb030634a46d48deb06760cfc0fe8341057e0a548888dc8852b0374068821b042e066410e91dc852306941488207052a46541d5c25d1b190a5614880b10d2e03741d5833f057e0cec231808500ae0304390881b0e9a0a5499b8d9c852b021402b92d085230374058869707560cec1a0846301a20f1c0d2808500ae17cc10d82170352087414886c304ae358401c81ff00e21c3440d876d05291b0e06e81a500ae36346ef8d6706ce00e40fd80710e1220ac3d483a68523037406880b10d2e0cec1a085f3042e0874231805701821c8440d87ad0e9a1b0c148919b0afe07f49988d9c8d8702c434b80dd067e0afc0688d8d1ace07ec90845f380ae36c46c4825703fa4b1a2c3c2ff14010eae23180dd01a20f1c0d2808500ae161c1d5821b03520c946c98dd51ade095c0fe803919610c961e381a5010a015c9a883248b0f118c1e381a5010a015c97383248757118c1b0c1a5010a015c6d88db704b20c961d580c0834b01a405886990d2e09fc1b0806304d6069422083250b0e1d848c98d5d089e0dac07c80df127217cc4974587864a110413583a3089611441b592930c2a47c21b5c6990d2e39447208d970a610c9622086990d2e111422484430dee464429883691b2e38ca0d2c36104d602c41b581a506c209ac954806304fe01a40588699064a161c3b08d5d1a7a354c07c929301be497449745879aa611646a5417d82fa161c36187ff14ea24dc2074a759c2a116470749378d321a5c17f86c516a51ffe2c38e5508b238fa361cdc308b236f22c3c45d08ce38da192c1a506c209ac04280b10d2e0e8c192830f067e479415f89371aba161c07f934504c247e2288c5110181161e192836101621a5c135833f05ba06949548069010a015c6858cf52526098468380c11aae1446651871e864b06941b0826b255201a404280b100ae1a6434b85110c264c1c060871f0e4220b440d87b50f5a1b0c2c38a75064a14c46cb8dc10ffe0d9c6ab8cf28b0f021402b8361255209ac0d285110c264c1c060806300d202c434c86971aea0bfc5a988cf0d8a037c07c8e548a2306941b092a9010a015c2888587260e03045f88e1508b6386a5f8c71f105a1ed40d2858706c24aa403480851be60c9422d8461193e355c720458788d211747284511834a0d8413592a900d2021405880570a224c1c060871f105a1ed42c386c39b6e38546ae92931aae384a2c3c08500ae030428381a500d21a6434b8d7505fe2d4c36285868a23021434c868d0d2e118c22e8e411c2a1b0c6e1436d85fe14420d2c36104d602c40d2836b83024d4a0d2c1a506d60d84058869704d60cfc16e82bf23ca0db49548cfd1aba0da46a541a586d60d84058869706da021402b8699078e2fc46a48d8f1aba06941308531018214cc8724d8fa3ca363c7044d4986d60e8c1b080b10d2e09ac19f82dd0c86193428384cc86d70db41b0826b00c601a404280b100ae1a646a4931d01821c8440d872d06d64c346e38d5d1c36383c88c935f080a384a6e3c26b2552018c03480b10d321a5c207853125c2365c6e382ff169e233c2e2935f1c65371e02b92c2881f1a6471e8dc91cbe446417f92fb1c8d0dae042805706da0d841358d49263a030438f882d0f6a4aa403486990d1a1a5c309840f1b6e3574707911906d6384a6a4c36d06c24aa403480850162015c34c8697078e3524309930701821c7c41687b514ea36dc6ae8e1b1aae14c46cb8e1294eb1c8440d87ad0e3e20b43da873706c24aa403480850162015c34c8697064a14c46cb83a71b82004453a432580d2021472f8dc9064a355c7234d8f878e02c402b86990d2e14c42998d8e9a930db41b0826b2552018c034808500ae1a64309930701821c7c41687b5081e36dc6ae8d571c26024496e440f86c24aa403486990d2e35743628b5305fe34f21b6c36104d64aa4058869706da0c3c19f91e526a60afc16e840f0d7e357467ec08500ae36d413080c10e42206c3968cfd1c0a049a35fc4671bf1103e1b6836101621a5c135833f05ba0afc18793532552021402b83c7081e) (q (ReplayFast.packedGroup 6 0xb7468580ff02fe47e2081c101002209540588697000609ec19f82bf06760d0402b93348023000c13d810101761844007c0b10d2e0cfc15f833b0682015c6e1808f250e075c10d8da1043a06640fe825723b9000e08080bb034a01a404280570d320c0400192a921c2030438f882d0e6e1d6c3da8103051a00440078e151aba383c88c8e13080a171498983f70026102c106821d044232b407980aa801f05f48708301010a1a6417f8b4f119e05a499f800f01fe082c10e8221043e48ec1929329126e171420784bd1c650046146810301760c0404280570202069400192a921c2030438f882d0f6a1c74415871500d21a640088e151aba355c7098091235e115c6538cac80230a340818301010a015c08081a500064aa487080c10e42206c3d6871f105a1d6c39b80690d321a5c17f8b4f16a6233c0b48011001e082c10e8221043e4cfc19285ef075d0c966748cc51b0a01442c3428d80064aa46da8003255236dc1808101034a438403486a50d3e0a3496a835b25f10a369548085057e0b4c92a410381760c0404280570202069400192a921c2030438f882d0eb61cdc34b8279051a0c940818e14864b02ec03480850d320bfc4678169001e082c10e8221043e18446708cbd1afa4c3402880cb01490a3613c92a90d2e370c081c45d25b1000e05d8301020201a404280570d32040c96f80c10e3a1c7c390882b105a206c38487690e6e1d6c3da874d064a0a340018e151c1e364c6ae911903fa384c90c93130afe0d9486e8e0c800701a405d820702fa4b7c18080850d320bfc5a78169001e082c110923b0006490c6d640038602021403482ff02d2000c07e869911961a5c5a980b100ae07f48ce921900da0afc2e3813f027a2a62146c32501760c04042805702064b7c060871d10561c24080828d1c2a383c6c98db703fa0d8486e8e0d00764bbc0384361811e15fc289428d9a760c94180808500ae040c96f80c10e3a20ac3b48101034a01a434c869703fa4cfc69e808f051a15fc1b08a410b8f1a642f78b4f062e0a4a1b0c10103fa021402b80c10e3a20ac38491911c7e0d8486e80711c620f3c72e428d811e030438e882b0ed21ef451682bf03324b5410c821d05190c96180808500ae040c96f80c10e42206c3a6871f105a1d6c39b871d10561c2408081a507464cfc19285c705fe364c6ae81fd0b0a48622e3c6430c9616940d28069010a1a6434b8b4f16a6233c0b48b4d001e17bc1058ce9267a08741108053198a161e07980a4864b040c96f83010202021402b83251b2636dc6ae81fd011e1614289ca2d0332086410e9176864b040c180808500ae4b7c060872110361eb408083251b5a36246d283ab81ba4d82192c0690206190c32583a30b4a0c04042805725be0304390881b0e9a1c744158769020207f4192808f22ee0a4c10e92d504320afc0cc81e2864b0e8c34c86971b9a49642c28b4d06423082180c1811a89040e0818611020202ec03486991b42171c70a41038c22040405d8da11b863854131808f04ea086c10b81810332087408141018176069403480b10d321a5c6f181010b0e37bc8f38d8d064a376c1d58459081236c42e28b4f184a28f418081fb1ba20f5c5e2806b136646fc6119269056d102613991a4864b479c6c68def0d4a1a6432586430d420e8c2c285a5183a2d3451d81fb064a081c2e282091bbe2a5c8d7824c864b36c41398d6682030694034808500ae37540c085871bde099c060871f0e421c8c416881b10161cdc3ad87b50e5a1f6c1928ddb0756040495493271b6104066ea8def030201a46c681010a2637aa192c1a51baa060404280570b0e37bc13380c10e42206c3d680bb00d210249548db1064a0f246f344099bde378c204845b1b49161e0d280bb0c22378a05dc1a500d21a6432786430176110405f84450892110c37b91910dde2d0c1d58587223212f47098d9d0be638b22c3c449088a110c8c880690d3236647078e3303fa38742c38d3c8be70bac68382ff05822ae22e3c1fd0b0d0eae34c920c817711ac0d2869f0d4202ec311436d83fa491a1b0c08500ae030438f882d0f6a01a401a8007000a00dc1f98103198a102c10e80ac8207021402b80c10e42206c3a6806903fa466c0f182bf25a9040625e8cf8817702ec0588697020209ec19f8103261a0b3c35f4103834a040c1b08b43232a095c99d8d9886c302c434b827b067e0afc042805708d2119c6cc8e3d03fa095c0c1925f0182495c6de41039bb6119c99d836916860eac6d8410181760694034808500ae1a6434686970b8e0404954930d21c211a423184671a5238cc71e8e0f06da36f2080c0bb020206040bf8d291c1e12f467f41018176171c2f981a5010a015c34b81011c1e364c99d81fd04ae36dc0cf8e4f0c16033c0649177043a08848de41018176171c2f681a500d2021402b86990d1a1a5c12c80c10e3e20b439b836105fe2d3c5a98169001e040c08086c3169a155c33285890de346dc3fb46c38b32393c6cc4361834a021402b80bb0b8e0964060872110361d342f986c31b7a0d840328599077a0f341dd836f1b751b0e34b82752676182c2bf932e8be701a4042805701a2037423484671a523664707826303fa030438e87211056206c3b4874d22ee0a4c10e92d5042e0afc8ce8dbc8b8f17b40d28069010a015c34c868d0d2e) (ReplayFast.packedGroup 6 0x1a7c00886a30d321a5c350843b01761a94350824d0d3234f417f8d5b09c62cec5368099193502ee23492648023345c6a28d4f0176004406c80cd02ce086c1fb817c82cf00440d2861302cd08462e292bc82cf193c32182eb02ce34f417f8d5d0b8a1e6c5928ccd24da47f20d2c0110326184c05d80d9019a05f409483f7043504a669e8d5b09c624dc0d240bd8d461a8421d8d3d05fe0d8434c8ac115720fb455b40bb9a8a187c6a786130c86192c2d2864f01760bac09492af1aba02f469d82c1064a0bfc67a40bd817a068e17f8e4482cf000c63882ff05b904a6321864b0b4a357469d86a10d4610ec09483f106d502ee008861301b20334352864f0c861a7c0c98211052a02ec10d816705c60d640b4d1f5051902ee0b48dc88023000c008808f04d2086c05d8c6107ee004404782690436008c00180bb18c203d406f86131a6a346c6978d25255e1a8c327864b0c861a5c35085a51a5616140d182eb19d60b041b58b1108761b1422d8d32834702ec0018c610022023c134821b02ce348a05dc011011e09a410d8003017631f41fb8011040e02ec38d92a31ade00f46c9805b0c2645fc6ae8e13010a023c134821b0332383c1b38585034633fc07f80150de620b43d592128347190c0018c7d0022023c134821b005a008c32783aa817702143098011011e09a410d8023042e087495792a30302068c1f4829101750fde07a8023003a0fae1ed807a8177000c05d8c8887d303e422c80de8523004404782690436008c0d1801d01ea037c1d9807a8177000c64a844f18da016c05d416781ea059a0d1c181010a184c96f8011011e09a410d8023255e193c32191f105220bac1f4836d034636746838e411972039c2fa41a38d421a8c957843b011e09a410b821d0436190c32585a5243a066410381a307d634ec094c6a10d4610ec34b82c11a16325c6818411025216141908c0287d74abc103869706d60fc43d983eb1b410dae34c836b15e90fc634b85851c6e32d41f5c41115d617bc577436b961a0fb457441a3810a344c72a81a325d238fc07f836a87d302140c086430c9a0a4426642fd85fa1daa148c6430c2647c490e8011011e09a410d802d0046085c10e92af2546193c93b836d05220eae07a816705c604f40a38ccc86db03e422d80de8423190c32585a500061a6434b8c6d192a321486f821119210dae1b3803d0822039c04d8015262e1c62148c003017632220b3c023003a493205dc00318da32346348c5704c600f420880e7012b489c04d40118c96190c04a86131a2e06040bf8d291c26364c6db8d5d19fe12f42e285a51c1e00442c2816716cd02568f782910c26345c69e8d450c9e190c17580bb0d2e0bfc04a8d9d1a0e392c02d819f01fe0b045628ac10bde1cc40f440958c9e190c17580bb05fe0b7407a809506c334ec1608cee8163138c68882c11b51025617f8699114a22a455c8ac107de02c42e283f101fe36b40cf85f5025e1cbc40586f90ebe00541058035012a08740528cc4864b0b046818d1301624d2a16ec00318da317c8da8c94817b373434c864b0c861a3434b8dbd0b4a02f455f8af516222c3417e84e50d82170c2de90ce85230a4468b41a5834a397a14ac2ff0d2e0a542e28b6f0d8a4d3214ace5f09c60692148cd4f0c86184c3258d3d052212f42d282951b26383c6ae85850b8a00440b28b66852b0bfc321864b0b4a35742e28b671a7616146a542919a9e356c2718d45034b24dc6ae417d800631920b4cdcd0c96190c6de85a5017a4c3a081c14700ed02ee05d825f04ba364a05dc0bb1b6d02fe94e92c1069a0b9a058c0bf1a25000e05891a30006345a080d2e721c236c205fc5c519e902f66e685851b1102ee1318d8880d34734384400f81824cb438e4003800603a469f8885001d00466c98d5d0d32192c32185a51c1e161460e400f800603a469f80b100d2000c07480e301d6003c30f86990c96190c34b8de31c2a39541f582ff126e2d3c5a98e510b8a17bc7208b4d223211841b585a4801f003c30a800301d234fa007c00301d6038c07480e100d202c434c8de31c2a32f41f5826f05fe022c46580df08d2119c93b400380d202c40d28003088202fc080800f1aba479c081817d08a64904204930b03fa05a2007c611034a02ec0018101001e110405e8069010a1a646f1930d1b4207f48f08a01041228f2007c5ed088202c4008931f001d040600180690d321a5c08082912656000c148869922fe357488c84531a950a4630881010006110405d80690d32193c3218e15261a0bfc6d082911c6e4464720844d23da48b416082eb15710a460018441261a02ec22584511c820fa4728428da5aa4be2080c00302024c620bec00301761a6472a8453089e352c88c8e408207483c6f74101800634f42208e1d26764d52008cde31b6209d48d24003834a01a40808003002235748f3829102060db40b4c05700ce1a6432586430d2e28045208a3d0bde08242e292631475040e0d28003020202ec058800f0206102469e410381760404001800f034a00448f38291010a015c22d81030dfe0302081c0b10d2e000c06e833f057e0cec1a080bb0202003c22c845b034a00448f382910e42206c54e810307563662081c05703fa0a52007cdc304e6003a008c003020202ec058869704f60cfc00882550206184415f80851b42))))) (q (q (q (ReplayFast.packedGroup 6 0x2a604580a883df018c0f744038122100a203c091080d07de03181f683e7018c0f941f180c607c20fac06303e9086e047821a842b023c10a4217811e085a10cc08f0431161e34b86d88afb1a5c36b45138d2e1b4a27ec6970da113ee34b86d489ef1a6427b44f98d3213e227ac69909f5139634c84f4877701941dd413d80c204f203cc05f00f101fe02f807e814f022c05340a581160292055c08b0155117632d857c80f7017c03d440f8cb21a2a0b6c08d02d905ae046816a82e302340b844098d3213f203bc3e700ed1016001924887ef052495a43f1808e43a21f7c0f7240d0fa603190b287b3000c64a43ab800632421c7c00319190dae0018c8886d3000c6424361800632021aec00318e90d560018c70864b000c63642dd800631a214ac00318b50a460018c56851b000c63042898dbe1aea107c5e70d7506963bc819990221d9a0cbc30b049105ce2f5824882df010c030832482d307e414741278302016c1608126822f14c425084fa817f0d74356835480ef0044327864300ee05cc05f4077802209b434b918d022e0044321864f00ee0b9c07a918f020633320b3c0472235040e0228102822f040403bc01104da1a5c1a6833b019a034c0638077002209b434b834d0676031c06980cd257e1a8c327864b0d4219340be8167008646ac946807b029a06e408b8033014e0e3c243843482cf00441368697069a0cec0638167054901de94a801d02fa498403b41678d4a1a84127804724c2446a0b1c0150df61d42008c01102de468c0084129805e0e7a080c00318f103062dc82f68023004468b40b3834e09e4031859b03e102c6018839e802335146a78011016205f492780f700c643ba058c0b1267e0044058817d00c60a24059845d0182493c07b86990c861a5c326807b00ee123c29881350991030613c845d01ee1a7c352835b2552018c16e808b0086037c0cb816900c604cc03b40b380220a2413c80b10d4a05f40c092a9020247bc03186a30d424c3406880cb08d20b7469e828d0086059c38f8721105a206c39b875b0f5a488c059807b03e20f840d38435080902ce144828d00c615fc05983bd00f502ce14883a91a9502c66a28d4f0c2600440be80c125fa0bfc05980f525524c1c13580630d32190c3268d5d0b8a2d3c0b1882d0f2620241b085f7016215fc0f8801d00ee04dc1fb84c88183187c00892a923de04a4309817d01ea06049838063052a0bfc0cc80c108ca0fac1ed85a1003e0eea060d1f10182017446e85c51c7d066617f80f504d6018c38f8723105a202c3ad879706c20a9410e820f253e06640ce81f1034a011c2e28d8486c30bfc07a818104d6018c1a0829f25e64c5415f81a5003a4a0217ec3b509910a56954930704d6018c6e68dc3089e0a546de83f70b4207c214ac0f500ba0d9c060872110361eb41d392a900c60ef41df807b009236ea148c44b088638da094cd451a9e004430992a902510a3602e8d4a8513119c1b440118022345a108c08f219900460088d44834709d430540bb80be011c03d40b185fe0842008cd4f01760364066869f0d4a00441ad80b10c9e190c144819305d6068c10b8295047634ec69f8d5d19de34e416081f9260a0a34272868d0d2e0bf491441a38c9e190c1758d3b1a7a357467782c103450a26148836a8177353c34f801101624d440c0808500061a8c34c8697017634fc14883611a7631946ae805f008603bc6a183ab0a62153c144800318ca010c02f86430c9a0c9426443ab80b64b2c04780dd08b6085c6a9821d047603b469c81f922ed0bf62e185bd15660bf45694361a6a206040428d3b1aba4b2c64d805b01ca03042fa872119de206c25e87ad242e352a148c01105220d840be4291852a0354064817d1ab6138c1488ccd008a46ea14ac08f0d4a1a848e8821681771a7c00880b10d4209f41b5817d00be02ec04580ef01be02f622d8622817734ec0089351052902c66a780110176023c13a821b0046007434b80b1018e036c30581a502f902c635086a5011e09d410b821b035209440cc8023003a02c423480df01de05f2058cd3f02fa03bc06f845d08ce487469d808503024d440b3872110361d3434f86a506b6193c32180bd05d60a3427180b11b0607e40f140bd9ab6138c19282908177353c34b80bb01b6036430580c701a602f4105817c85130f6403d40bd8c9e190c05d80d3018e036c34b80d90c160a240c982eb0c2202f2144c01102fa0b74105c043034b16bc03d40bb9a9e34ec34f86a500220d6c05d845d26a2021434c869700b60dac298829501e634f417f819f081205f41d583e9034a0fc4144828b04161d7440d874d0f2a078a1f4c64f0c86112c1f783e91a9510260088d3e880b092405443f1964a0fb42448b1a87d32c9425e82eb0f3506960cf82ff00b6060404281a48757010c02f864f0c860a34175813723d50a5602d8181010a1a94350824d1a7a0bfc0cf8d3f052a326c11080e514e2082c1f7925a86d700440be82dd06c347d4021805f0d3e1a941ad864f0c860a4414682eb064b052c8f542dd8d4a1a841268d3d05fe34fc8fa82958d3229b41108c9a817702ec69d41a5834a0302148c6a50c9e190c34f82e306ae0a3205dc01102fa4d4405d80ef00b606040428d3d05fe067c0b381a58e3e20b43ad820b043a48020b3cd53088603040768d3e8177) (ReplayFast.packedGroup 6 0x51c25e8e8b1fca3f7c07184db06ce112c8e54d89811a3e6a6c2c271035e07c26c1c26b198108be8ad86d3045e0af26bec68f0bb217bc8bd4d758bb20824417923d060506de0da81b70cad33060d381f087f3112c1b383af19820fe240dc36f10350eb62c283ac9adf100c9918d6b8a0232126b3c0e901d640526b0c6650d9135767b883cd1ed920f641e881c9ab7128c25d837b0cad350e0308d429aaf154c2b8480380aa200a6a9c411081a3bba6a7c38707da426a6a5c7c7100135262a88557160d24de49b83a69a8b0bd42074d4380ca132a69fc46709f90fce27183f29a7b014408f4d3b84da0a9269cc72d0da917e62e285f89a67023c13980de8d1b0d94346870a9a53146c19b429d853a0c2c2f580a1049902b622e85e70bd202b2692c0dd019607c400e807a9a17117c6854d23831a09cc19a40a981e202a268bd1270f3d344e0ee90389a2315442b648478e5a211a091c6e70d750476091801b0239342e1bb83ba9a0f1cc40bc4d038e8a200267fc5e10d750e8634786d0872f0e5c00f83a099fb1b8c35d48d9810a020c63a88d899f31c8436a4cf58a1614e25f8c5d517e133ce3e287eb0ad618cc2554307862e0c1a677c13719d719ec2664ce98cf60b92670c6ed0a89334e37491f6999b141c3634cc585520c6c1624cbd8da21c6c2e74cb9820e05aa65ac78b195b449c8754ca78cf604dc1724c9f8c6e0ae264dc67b026e131a64bc50b09d53256139833a9923207c33f4c8d904212b4314867e9913157c2ae8032990b128427b48d9810a021c46c4c818532466263ec60501bd31e6944834498eb1e3c38e817898e319cc27d4c6d8e361b42634d23d0e71319634a882f055648f41844c618a4a13ea46cc8d918bf0aac1844bf18112021c5f84c5ba4fa19fa0bbc085010605da62bc45b092a037a5f8c5530b9d2d9e24d84ec96a709cc8ba45878ce6161a3d8c05b0f6248848d69225001607925a1c01b039d2d0635b86b908692ba628084f48de31bc42c54a9d809e029a54cc74926460dc487943a9875201a40384a758e521c52538c65b03a928b601d83c3075224de034806e91bb237483483cf20c523761e183c920c9232e02180a6914b148c25084e4910b062c086816a89e317ac21e416d89e205b22a6c6730a25151e2a686ab0a8d0d4613682a506a244da41fc0f50092439a41dc4a109fe1454272483982b204f241bc0e7007e106404d411582d6468408a84e4906b00e40384451906a111c22890a0906b42bc22290a29067090435d48318a36151216bc2cd05ae0de61bd83790cad20b62818434905711641dd48238c0613f240dc3d507752066030819101bd205e33986df0a3613ea40ac7130de611ea3d1c0510f45204e0c9813c90230644136834d05a20cd23fcc0450ff109be13782a4824f1d749018126901f037424b480d8dc2144a405c19506690db6136819506d91ffe0ca87fe90130d8c1d3480386e60e7216fc2df05b2195a3ffc27b21f51ff615583028ff703dc8784727856e456c3ce83428c37116424b46178c36185c35d4245848a090c35d434f869e1aea003c7430e4e1c249588071000e0e9a3fcc14d23b11f6e3ed83348feb492c03847ef88ce1fb61b783ba8fcb1b043b947e3808e47623eec337066a19cc3edc27b09f91f5e1b183a88f9719cc27e424b82fe03fc922424784961adc12347c186de0f541ce47bd8d9e09ec19e47bb8f9e139a3dcc0f3085e02a23dac36f07390dd634e874106890dce1ba83730cad1ece8d985f48f5b1b6c87647a98dbe19cc28d84fc8f4b1dfc3b9412f8e9e442409747a3820a052408c479b81e60292174c67b05d50b86170864905d11e6690f83a88f2f03fc0974095810602523cac05b14591b2e34786ca8b2701942c946fd80ba1bf2262c4c5098d16761bb859c8f27021c94f479181124c4a3c1c68f217d1df602891148417017c10543eb80ca0faa392c0830e491dae34a923e8ed31a546b547678006437a3b0c68f22b11d7e347914e8eb71a6487f407180ae01c2036c05700d901be02b806e80e7015c03945d18d2217422e6c6910b99173e34885ce8b971a442e545c98d221722275c69309d5139e34984e683c7016c0f1409b8106026a106c08704190ea602e83a887eb02241fa43a780ba0e9a1d7c05d075d0eb602e83ac83d3016c0f441e580b607920f3c05b03cd04be02c812e82570164095412d80b204b21f9c08907e50fe604483f88d8f1a3c36343038d2a0c0a276c69309d913a634984e886131a5418443078d2a0c1a182c69506091b2634786c88d9b1a3c366410380c2040a3a8c823102d1d3641187f88e8f208c3c1474590461fb2369c8330da51cee419873a8d7f206c35f474390564b5a3a0c7a50f451cde3d287908e6b1e943be47318f4a1d0a397c7a50e691cb63f287e28e471f943eb47218fca1f2a38fc7e50f751c763f287408e372044401470d90221fea37fc8110f711bee40887ee8d8320fc36046f9907e1ff237bc83f0fe91bd63cc880e8de71e643e046ef8fba203236cc7dd0e8d1a36416868c8daf20b43a2469d90761a7236ac8390d391b4e418869c8da320dc34e46c3906a1a7231cc8190c711b064098638802b1be400a46bf8dea0052346c6f300291a2e139821a8beb03fc02c91de8be703bc02191d88b8f1a5c89f440181221002056c08b0159)) (q (ReplayFast.packedGroup 6 0x59468a48d3819e03340488697067e0042459c08b011e02340b2809910223be410f8ef6915f022c04688871bc602640df8ef491471344433c6d50d861c84646485b8bb2248242bc4d32271214601382f30032046406191d9028e215c454885105560ae43bd87211e46234c048849b115e20ec45188b290af009c17980190232030c8ec814710b6215c15482b90ef61c8443380911e4620ec467849b11a712b40a08e6890cf215c45188d290b7009c17980190232033c01481ef018647640a3886710b624e4791894702ca228c4934947811a399c0a08dbc9273051c067802903de0bcc42d80c300324764068802b12721ea428d84cb0a8e16641eb83ba9273051c06780cd011e023419f8939128e3caa49cc08d1b820b046d289389b8339d40a08f749b4b059479949479e520bfc790485b855e023442d82b902ca1dcc7908f33247a0b04182486785e636940138019023213fc4338ddf019e033419f8dc1128d219e06780cd1146377c19f88671b830c8479f48a389a63d22162c14711d222ec1628165126a0abc048808d05721dcc85e8ddf094225942048321114536ee2568db18572364e39a87cc91573bdc1148fac9023022c047808d1dea3e8c1108fa4858b2044162888b037a1daa408c2c51176033c014808d115607bc44581bd102122ae10e80190052073a162c8bb019e006401488a106160b14190896503de222c45581d50bd2364c6d848ab8116023c046824f0bd2253c0e188119f420b047c247059b8e0b047c142c58616022c047888b0ed606ec0e1824f0bd2253a0a3c0cf019a022c013808f027a051c16287051156370419f8ddf1b762044179888b126a05943b581bb037a091c4504dbb9156033c0668147058a1c146e0833f0dc2377c33988ed117624d41578165060a1e3c3918dbb0c5219a427489590a0e17f427e4dbb828e1c1416280cd115623b445d82af019e370419f8ddf1b7624d26e4c03700d922f637084fa91571c146e448a38a0e1d7a449c6e302bd1c161628147004e033409e808d11461c140b28893115622f436d815f02923cba6e3c08d1f2d22f645d83111209224e1628147117a1b9c3708892917b051c0668027027a0b14451870502ca0c3c43888bb0642259433988bd0a2536c6185808b0032023c014910f120f29c412748bd8bda22ec15780cf0116023c01485c703ee25644ae8557117a241c450830b1b33179412649078bb2082418485cb12031c6c3c648bd811e023414f888b117a07747d448bd914208244ae48a3804e033409e8da51bbe1aac4558871112722ec190896490e30bcc0af4705926a22bc6cc831102be0bcc47943598da21bec2b542c5917a051c06680270e0a0b1418786ab027a0d646e882ab1202241c4388db10642228c6e3889290e305944384db18d2a223c6d8869d0e6e0c246e3c20912c1241e1878dc692031ae4355835a9127023c0468f9886b322f40a38705058a0c3c3558695115619cc6ef85130b8e0d642f68165120e0c4448088fd1bce224a6f7c71b0b95241e047808d111e22dc1048f98917b0b1438281471b2637bc455c907117a0c5c455490786220c844834def81161c1435a86b9011e0934162830f0d56371e33986130a25258645b832112c121c649c88711b8d24e649c8321115d21c6048883b10e20c8426889469bd7006401481d49bcf155c2ec82091bab31b42e54d938d721ad4045808f24e50b1606680cf028e1c146e48dd5067e364c1624de382ca24ba162c2ab1bbe049434a86d30d3a1e0439b830502ca0b144574ddf812202346edc4a10a4a102244dc6950da5226604888991076226a6c9c1470e0a37240928d930d721ad4045808f1b6249cc4474dd5804e033409e8f3f1ba31ae4355926a858b198c1624d758d2a35d26e0c027019a37026e6d15b2301372606680cf066a009c6e0c13d1e7e05247ee4dbb824a36ea382c0cd1b4a051c09280cf1b3a370445782af06b23724187833f1b9a363c33187049b9b1b846db4dc99b4a22bc79f83211272205c6c78dbd1b8f023c17f8f6686b3051c457812506b223ca6e1d12d108537066ce8147011a05947974dbd811a3e7a382c2c50cfe1c144144dbb82ca0c14896878a9b6f146c2a44db18bb222da6d6c2ab227936a628584e89b330c446cc4da5812202346d0c4a109e9367601380190241366647983210dc224e26cbc03700de4a843924d938cc60abc15c87a50589363e2688926928313444a0487189a222ca1acc663055e0c448a5415f8cda103a0a3c15f028e1bac066815f028e033c1ac8871067d3636185829f06bd21c66c6887111a536363d4851b0a8e152430a8d898d720d7a438c8ed11d213447f2435982be051c438801900520d641858891039e06f47e148ed8cda1b9c207415f804e033409e80cf11da23a4179833502be230a476c8a91097198c2c8c2a924dd0c662ed927e82bf009c066813d029222a40488011019e00a432c866d10e207bc15a8f3f063623b436d913109f612dc32b859111b6077479c4147918622a40668091019e0cd400880d1011a051c474866d081e1aac37286db11a623b408b831b1fda13e428588ce828f230c4548027019a04f40678335012202340a38fdd0942102418d852511d9051e7ee8311119e36240af884b0122022c0408319063623b440b88d31e023f842718f3d1fce) (q (ReplayFast.packedGroup 6 0x16b4489453d83c2019403188f70a7a3f32516c5b3073914f62dc844501d614f40328061115a3c8433684c9094212642d98063004a005c01181d512220e7472281c3200a0d8c51648f783c214f4031805f002e008c2dc85b303aa24440e18e949163070c47b485fa00e07fc81a453d80ca018c02f83c507a23aa20f0cef91a8614f417881e10cda019403084c90cda2134706885f0b6616b478388b11c8e24f2783c66d109a38342dc85ad10be16cc26788ad1226391e2928499002e008c0ea85b900c6009400b839d1c8a133c49d81c307124012722c6691222242c15481c30aa21a4c3f2c7e5056d383643e84cf10db16e443b485f90be16b42678f2890bf16b42dc8e4683c33be429e82f1027e350c78385b903c11f9e0fc81fb1d811ef645b82b683c3018c02f8017004616cc0ea81e11d5a4134804861f0c2200e47069037209e07fc074825b1dde01b20f0c017004616cc0ea85ad00be07843de81fb1c891ef602f8ea1205607f442f41e180ca21b444181e10f7a18447b8861f0fce3cc48344f7180ca017c77585851dbd3cc600b802303aa019407487e72052383497a8eefa5e20a3a3f3c877004a005c1e18585073a427a3dec0d300ca01847ca90a70582161484887bd216114f629e8f310fcd213606b80d300ca018477785308fcf213402f87e71c8b3b9c031805f1d5a005c011861f0b663b040ea81f91d411f9e426801700461f9c0fd81fd10be3914815485f802e008c30f85b303aa405a3f3c5b310bd14f62d98f071df20bd4336805f002e008c0ea8f711f063f24749806300c207ec43e88730a7a1f7c3f3915b0e820ae41a282a7061e0baa7c1c5b91e413dc600b8f3b80423cd408f8f269e6b018c7e74f079df2018c010801705e63c1c799811f1ebd217e4268063002e008c0ea885f03864022799c021002e047c7938f3190ba133c2dc88589e4f018c0308f2700c6017c0a08e6c9e0f3be417782f31e0e395672a85b11e573c8442e84cf10b13c8626b84d31219395672a8f2109a63ca645881dd12793c86269887c9e13017c7494f079df20bcc01080171e03047c7a44e55909a39544274ef99a86035c069806500c2057c36d85310cda3bbe25084c89ceb018473a8fe51d5f05047c54e7580be3a2a097c12f03d1399e0108017023d397e18d875f068639763a088489cb3456c15c4e5583ba2182728cd9321d5393e0fe81fb201d392e43b8e47915a07744894e458b660752483c6b3120d390686c867b06f11bf637e81e49c7f45241a24e3d8ca219540dc4e3786c60f041d34e33833638c613281e48feb1fd43df47b7808603bc03c47a78f4e1eda716d1070775389e23383ba90471b744114e218cea144a70dc10b02411e5e0bf8796915f128c1bf8656914b14041fe88a48ec703bc03d45f780ba161404485c5033e1d8c0f285f70ea51d8e45786f5841a1d8c2fbc6f50bed22be14388af0bed386663c86848917122c2a54e1588c60dfc2014db78dbe36da709c15b07ce13e23eac71b0fa9383e37c87729c1b07140de887e9c13018c0f8802901bd38162fe867109f9380633d86569b9b176c6e64dfd8dda44326fcc045230937ce1c48de78aa615aa6f1c67b098d36ee314862b1b7522f633a832b1179374625084e51a1613326e6c3870ad5371e33d84c28253006c0944dc186360d126ded02d2076171481f4da58a0e14ea6cec30f0b8f19c42e34d99861e144a69cc2291e11252e0df8572913305947d7489186ce471a447cd390a71216e281894a90a312142a746398c721c1639084aa86a7177c42d42c5858a009c00c81211e790b160a38851058a0d4c44888a9111e033c01481ef0e0a22624a5c5e312953456331927e91330abc33188989a0f207c340489990d60064014808d1b3a32342688899039e05946e38f3503f23cc2646c2b912c31cd4414867e913f175c44f47059152033c1a6802903de223c6ce870492a7449c15c49478bda144a4a0c08b0032023c01481d5049d1c164a38f3f05fe1c1249cc08b011e093412385e91bd5234e2b688b78df61de2448c353112222a6185808b011e0a7c6cc435390a20b141a988a9116e450c40f86d30d22238a17ec67705f922de2ec88e2916702641f68f06915f1bbc91c4811a24e46021a9c3531b3a251a1a9c353028e214416280cf005207bc1048811069a22dc4578d9d0e09221e683869c8e0b02343828f3e902308241a98851058a033c01481ef043a006445989611022074c45b88871b8e07742d3895291670824457c695116e378c33184ff0a02250449085df18b521ee0fd81f91d5d21e6880918086a72144162821d11a600640148879039e0d4c45786eb10f617844408938915f082444381bd116e198c4a0867f1157373440f43538116023c0468353116622bc455896181160234111821f1df122be1a48d9d115e251a459c34906a6087400c8029039e204449c8d9d115f0bfc79f4879915e0d4c35b8961043a006401481cf11660594408894b10f122060de81c5110121e60de8878929702440458489087522be376821d11a60064014887b1b3a25842708947041217842f181d3129622bc49049619b3a251c10480cf019a0244046892f09f2145c19f89611e7d251e0478f3a9273023c7e0487b812200640478029011a1aec31f8a7109ea24e4497887b037a08246b14939811a) (ReplayFast.packedGroup 6 0x30ba545c5d51515455e2ea9156a13700c400f909aa50f155c2f785c8a5030e2c858527781f20a928abc38b0aa61a44361874521612fe613f9156951b2fe42ee85db15192fe655385df17f12a2e2ec85d71515426e1bf8371213549d622e85b5073149ce7ca88aca4db0134053526b86360dd2934c4d123d933ae2508ceaa4cf0c6c8ef52478716491a932c6370961498e2eb85d517e549862eb85d517f5497e3308680a4bb36ec911525b83760ada92cc15b1909495e22b84630c4549560e18d10a49f115c201524d81260942317c77b0e6a1c8434e862f0961492633a84faa48f1a7436a87350e4247228f6cdbb23d94916238841ea4870ddc22f8402a483118c3054d078936341a91fc1c324771a44918c5530baa48b6881856ca45744b4634cc6902ed486634b9218a45343ac15c82a91579489e1548ac0a447472c33f521fa64611fc21f521b8c52451290cc6730cad485e1858122a42b20043a28de698e31b7463851178db6445a909cf95123548467ca891691df3e54477520f9f2a2452906c0f700f5433601790cca417196437286baa413128c0195207826e132a902c66706361b22900c37f264547f66408622a3f71b8427e51f98cee1692683c6910aae19848db8d068e071c0c3fe51f78d2a36b28fac7210fe147ce2318275043600c49915191a322210a8f8c4d109aa2f3a8f7d1410d91467e0c5919ea3db19fc40f90e5a2b61f1487251eb8c6e12b28f2c72d0a7d47867838684a3bf1ddc89d51878d1e461a7d1c6d30d86207c8938fa30d014776457932299f333e42584d5d9aba39ca8e8c773056d47360e191cb9e66207a8d1c4a50cad1e4e2ea855323461e4a8e4cc9f0961471e252813919d546fe8df8c36a38744ec8e0cd17068d46fe2858c22a37b17545cb4cfd8cb233f28ddc01f03a946d6374854aa36718ec35d51af88fe118c86f51ad876a43ba091c659024546ae02882508fc31f8434251a598be1c0c8c051a39a06173a41ec83d0cfd46762ab85ef0ba1466e18b8b62a333035401951958552401485c5193872a073422e5191904245aa8c7c29f21bd4636361918ba24e44ea8c3c6d3250945fe26784d117b145ee26784d117c145d632f90c8a2df12cc8accd930579453e2678f48a2970324063821b005a05aa88bc66b09f543ee5ab85ef16b935666aa85351ab132f634885d51979439664f84ac997b154c65e4f8385ee380a2fbc2550bed20e60c988389c3b178487d49078d5e241a6f9c4a1193536362ea90e48f2717546f943ad88a60eb212fc25f0f251e46227879089e7063c2794d57831e3e0a69ac6eb1b1934be2ea8d569a570c6c3af4d1f81e6029a105c0ef04150fae07a83ea8e4b038c392475b80061d6a68dc0850d32022469791191a56021c68f92a91a36387469a864b0c86445a886c6e1221942fe2ca90be9c0b1b940af489f8bbe227a3b1c6dd1c09010e0218762a27f0bcc476416d831e05b2898c6db226144b6042808718bd445e2c285a511b1445634a86d0a22314542a2510d865638820dfc1bf0bba3442883c26b03e924de016801b03a91dc63b88001001a24da406c673101943fe00d802f073943ee2f18396a1eb069c0f9400581d20012878c65505cd1bf607980aa800b001437e50ef8ce6128429284c2a1db149464250e780a20482872c38b1aad287e1c58389143d04b68dc812c9197066c13181e2889303bc46540e781ce112404a50e18ac600ca86fc6eb0c45418e2cc8e2690bf217c0fe906289e711842798530a1af043491950cd803e046285fc6450c7a192c32881b1216709ac0f84e37809e029223ac3cb0832039c2228e3724421efc2698474a163176c2b5485d90ba019403084d110c6132c28381e09c63161471850af893612aa850c7010d09426e0e7845ca00f401c0f050778dba1aea834c3171fb941962188616a0c707ec809504f81a600840b54c5b8bb2316a81fc8290d0940ee0cd81e2a06b1cd415e502da05a3b1c1e79076a05b0f241e08ec4a00f141c6a15005a2ba0ae27f6c3d120fd3f9e2ee81c51fc70af42b9c8b70ae53f8612e922a9fbb20f48b54fc187823afa19cc06500c20ce203bc07706d525864b090ea9f5b3f8c1e38fde9f4b07ec80e4f959e563e527d1c62b05713e868ad913a9f2b3e540328f429f2b3e541e48f489f2f169432884c89f2b017c73447af8f5e48848849225001249127c5c5530baa15b27c2c6510c8a13227c1c4f322e53dc67b881fb03fe413430f90369ee3402481581fd0c3e405a799d15b05793cc61e1907a9e57008400b812099ff196c67f4833886620ca794c65f0d8d3c8618b915e9e1305fc8e14f07a45e207a77cc1c323013b8694886849d2b07142ee85729cef383476343a98eee43aa002c013000a0ea24a5c5dd1295395608f8f3c9c8f0f1c1e68f769c8b39e41df8e769c1b0f1c1e6907690e3075429ec5e90d7507862d981e110e214f400b802303aa3cd4516c1fb1f9107860f0886c90e314f478441e18a7a078443883bd00ca017c01280171dbe0efc5168ed690e301941e38ff68a7b383429e86e710e2455472a8f328a7b14f472285b91e553916030805f05e2055a29ec5b90a791c9e15487268a7b14f40f080d501a6019402f8017004616cc0ea8e45078a0f447638ee11d3a1a1c344884d03f23afc30983352261391645681dd11ef)))) (q (q (ReplayFast.packedGroup 6 0x1a543488b6ea01717849f04d39a0a234e480553f38d324fca9fcc31706094fde06180cf05494fd617182e905f54fce9df8e00a7e309a410b4e018942380208bc11709f14fbe84d840286ab03741aa53ed84120c0a8e2c0d9238909be9d7826e86ab032c152407d83ae01f41108354a7d706a410c418b8316043409e53e98192037424b8622a7cf06348b953e5841246925a1c02d16854f8e26884d5165d4f8600e803124e94f7e14f8250a7bb113422853db8dd60a7c12493d98d160d6a9ddc5c504194d069a0801086fb0df4200411180c204449045331a662136c9dd47778eee0ada9ebc13722ca33a49eac27703e14f4e13d860aa7a311941dd53c5a78a2ac2662c66719894f3e5b88311162d4f3618b83449f5b3eb474553bb95b2134457053b38b0a295a9d0ca29099e2922981ca29149211c45195003a7424eca55ac31715693aee17d82e905ed3a660de91a493d34eec98189e89c9f3aec74c8e4f200508060de8200a79706f48c053c9832a132a9e3c0c9018e0cea6bec3171af94f16627820916e1468e33d91a2a787134453f53bf85624efa9c9c06301aa4e4a3dcc04f0f714f0654284cf15454ebe06480cb0c153aee9d78ebaa77f0acc01953bd88b6125a9ddc31b064227ea9dccf9510ed4ede13c81f0a2d345a400853b58d8e1b343328b69062e2eaa9d9cb2706422b42099c13302b143ee87d8b58a7632db42f78b688957175c25553af83fe07e475153ad8cf612941598656a7472d6c2678b36a06740cc9d153ab826e326c26584a3077504ce17d82f7026605428b2c67b22c94ea609b82e0a74f19ec32a82e2a74b4e945bf84cf17394e9626a84d116ed4e8e5f284cf187540ce26a84d117a53aee8198e4f1d750dce15a83728ee301743b853a186360c5c561539f9726142c5ce48438e8e210a9cec1090216195a9cdc4a307011c0e8c083170e052aee15582a9157522ae455916aa733195c9cbc10f09914e5652481dd18654e4e03080d306760b829c8d1911e5143e64db84d717912a6600b802500be01941cf83e487f743e454c83fb21f925ce26a84d912e54e3e26a84d913414e361c490b68ae715cc15b538b8992204c2615301838a4c0244acf95112917262a985c8a713141c695538784da0cf29bfc38b26fd4e1628d876290631b7c4184f199e32408a9a7d34f105d4e0e72e86c8a7031b94428537f87122ef22bec51f0af91c1e2838706a1c31bac1ad47d58b921f5427550c18d2243023dec7bd0ad915862b090e0907b197c41e537d87ce139a9bdc5e3087d4de62ee85d5155d4dde36e84faa6eb1b7428953738dba388290ad21512a544de36e9136a6e3364c25847bb8f761fa23f2c2a90fc94b560e292d4a5e7070c979536f8c5213a28f5c4d30d8644f43e391eaa6db34ac8a0929e92a7154c2e546cb92a61b2a95bc1c3256d4dae178840ea16f1a4485b5369838a4ad29b3c6930d22305a6f7c6d10aa637ba9b2c3451a2f345c15c5363857a4d868ad8732a6bf07742c5535d91a60ada546c1bd14491fc626787f095172a2c546535b85ea057a6c6c691220636329acc04b023d4d5e1548db0a6ab128c90c52c9a5921a729a9c4610e914d462518656a69f1f3c2744db19b62215a9a6c6d310821b1a9a5c68f0d22313a9a4c6d310821b329a3c46108054d1626c91eca68713a499fc50709f512ae24d83ed099e0e1423884ab083e1bfc3e4533d870a42ba890d1210cfd4cee24d84e885d304dc1745313803a00c41cc4da98d224c4a550c49b1b512a2655085d70bb22a22550cbf50bbe2a825e8c631056d26f65e889bca673134426a84d913394cde51481bd15092f4626984d717a14cd658184cf15c14cce1428342a663135456c49bd937a133c4d148599f2a2162997d17d08b94cb632f86630cc22c42995c46108c64af2994c55f03714c9e18784faa64b1a4c3488c22a43f487c21e421584d20852860c82f0f9e430283bc65b0bc241da990c37108054c7e8a082b8a63b18a42765319a632175c2ec8a8ea6332abc2ef8c04a62f06f415b5315835a073a989c68f0d263092988c1bd253d4c3e369930d8f3a0d1a985d2ff02f54c2611482bca60f0dc420352bd8db64af2982c8670c4a18c46465301a59a45aa3dec62b0f794bfe39e8731224e1a7431882b8a57707142ee92baa5fb07140e189daa5f719e42b18656a5f307140e189e2a5ef01ac0a252ef8ca2191c97752f3838a2762977c1eb0b49254e361862b12a5300e32f866118054bb60de8a42a5d720043a6858aa137178484d518f8bca463a380c7010d014ba6330927ea5cf17b413f8622a5cb44848a852a7a54e45428d4d28723524b72971c5dd0da51fc61c48de70e0b1c143f849d3838a070c4e950b7a206379a7aac735216d1e7e22b8f548e8b1d143cf52e180aa0e7296ec5ef0cca1b1a7aac4890e913d467a58f550b0a3d4296dc4d115f94b0628192c0a5b3123c2a352d79b6212ca96ac1c313c94b4e3bc86fb1a214b4615486690d814b3640f915b056e18d486452cb916e0af2964c74125314b1e2508dc6a58b06f415e52c38f9a1cbc0a252c18912151295fc677076a130a95ec66b09f94aee2a888d3253d4ade15492b5a56a1de415b52b58aa61bec2b652af88d64aae2f68622a547071494fc2a9056d4a760e2868f206b40d434e52958da21c6c9435293a4d2) (q (ReplayFast.packedGroup 6 0x32bc70f92430e4a104471154b9827e52de17d8d408bf309842fc54b581e610c49de54b3822605aa9aec0f726b92ad618d8ab4a963274c50a54af81ea52b6024807aa95703d403f5265a4ca44f2860c5d721811f9633187e4919f1a4c34a88ce9cbb397469554a98a0213e208bc69901a20334048808d022d529e045808f0d521ab412754a5844608847a754a38656205a68bc2ab1a2d22462258890a61f1a54987527ba4f6460219ac0cf019a0b1419a54a189421022a4fc1c3239645aa95bc031005e0ad267ec5e519f91b2e2ea92b6894f00bc2538ae90d961392144c69705115276127949b81e2029aa4cc5250f954e0e18b93832799525e35886a70a9d525629682c528514a869508724a9270f1c6b95491898e1194264548f87b61322917d22f0c6a15baa46c3b30991522e2ed87bca91303ac0748de08343066c0d082b6a90f35ec30f8d64a5fb198c91a929ea5db4bf49768a9ea90b04dc0a854838c6a0adaa40c1c30ed551fe32d804703aa06a40e886b30d5e010c1f8824ca8fb18ec31f84c880d301a41d34cf38bba33caa3dc3cf07a238920f2c25703c951e605082509ab335646a85477885e2a72a3ac55106b151ce1ea8df4a61303ac984546180565182a38c51d0a9142de2ea90b6a8df19646dc8d951c46387c71785c50b0a3122a36c6030f5131f63318c7ca8d714b441153a3a7c64e8aa34c6590cb64f040e2917fa2fe30b2a33d17f1795519602487b4a8c7196c3da4135826a0542a30c6b10cb61abc00c809108760e7aa2fc39718fd1dc607487708cf319e417547d58bae0fb43ea545d85560824184545b838622aa9afc66926bd080693d8200a04f0aa433481dd262e162c37b87729aaf041c6ab4d998bda3662679c1c50f7932466798c909d3f3a7c1e49026a8b305943b5545783861ef24ddc9b90baa26ea8d1d1a300655156339852f09f5214e0ee885282ff05fc74153018cbe177498047a7865602fa35ac67b026e13221b6d2bd06da44c21fac50b1e510e3635a86b904990d961b283f50f4e0e323ddc49b0aa60e2c85883ed0f75444e19082af06052eb611480e5222520b6244882c83cf098c0f34acd975a2c8c1908acca16b09d410d493b8cd2077449d4787a16a0c443c3536f8a1642f43e7936f0d8d397672e8dc08f330f041b1819f08a61e62a29c1c3037a2992a25c0392895514601c806ea89f00b408c544d8ab64372a25c1ff00d90a36941828c806f00dc03750db855e0c12365c18f02d50dce34786ca84e300c4017837283df064c86d41af835e09c40f747959852134461f4013801a004c3ca50bfa17e360c22e41978bca065aa24c27903e94b3609b81568f7b4b3431387bca59b4b34340544781d23bbc0385445888611daa21c65109ee13d41bf9346a5874b0c25954418caa1924263497789b213444bb543f9546134c4be48458e1a2112a1ec4a509914f862a986fb0e364f842b650e186160a7c870400584ae00126e1c6671b861d7a930d2611886176c602401586ca010400a4cb180ae32c2a1dc5a1103550e6047827101bd0e9e2258367074d04360868d5688af03cc22b8425014e007c200543786560be29fec5e5221d4cfe187933ea7bb03a403850758e3a05d27b9c2f720e93d6e18888b892c7114c0cd879891730aac1824853855e0b0a427c87d1172258c6a185070ce619ec795884f10ca134441e832110a53cae030805f0042005c780c12102a1258e43e88b90042005c09f84df1e0122e6795866d0cf619cc33b89571172258c06a80d300ca018c472833f21d60c843b98f5b1ee642f42c28d609d470be479e49438ce60194030893d89421494266490d8d2a0aac36048d19d461614763487d90fa23444a18f950b72243249dc2af06220b0a468cf95121a16d449d93dd127a1984340881f22b63be446851a78baa1fac8d38d1127c3254c0dd820704914f767ca85af12194e062d193b682c7066c0b188caa6d7141c9ee530d8a064e022e4c5d50b91254e2ea8952a0ef1a5c83b51938bd6464a6f3c5d51bcd38c627f93fc8f5f1a3c9f046e58cde1b949b5443980b21eba21bc4390d6a10da3ccc5850f3238c2984c3cd007601ba784c0851e1147061169308845f4704875422d8d3608b4117930ca6131b4c361879d224e4c241a354358a6e211c8a2535d808a01e299ec6710c12144a6a4cd49162650cc247848915be2bac26a8685103e1f146db84ff267a2bda6a4d43313ea12242d685b315d62c345838d490bb6070c9ae82ab158150ce3d49431902e1b3c2a3542fa2c250b689490ea98fb31e434046038c0631f21fec3fd09c950ae28f8822a8530cbc19680de9a2f345c9e6429784a2093c14b821aa84f142c3af542580924612a11c08b012210f2a10c08d012213d2a0fcd0b105610d2a0ec13909924f4426351a3a77e468a674c65519d1506e15583170eed50665bd85ef16f946660679198a82f19ec26454158ca619141725413893612c299ac457092d4cc69989334a8230c443bb540f8c02086aa06c2b322e54f3e9e78bb2a07340e40fd8ec2a8171d2400854098abe402a9a8c67b26a1501e9d78622a80b093c12882990435500e0e781a722c950061048c64a3df0c5c8f791808463082411853ff8a0e15229fec5151909383e10493cb1c1e172a03ec35d00fa0a429fcc2ab27f14fee28a8548a7c3) (ReplayFast.packedGroup 6 0x179495c538d8baa4e329f9c65b23264fcaa6cd4291976180a2cdc59b2891181e30384fca9ab198491b437188c20dc20b8c16b02e2063c2724a1f943e535451754d78126088469c54d5943e0e1451254d3887e140499184368fb71f6c27d54d182920fdca2a813ca32f0f5c30d43f3889a0fca448c0891121097e02b81fd04ae465a093c19f024e097a2b5c6c30c5a15aa904c10b2411533e28c854708b2132a480c5cb12020c0aa66c5db0bae311268fc04b1a3d532e02580a6a6eb19cc9ba54c98bbe176c54a54c797de177c54d54c58386524415e54bb808e4612a5cc1950b8d52de0e182ab246d43262f186e921852fb62ed85d517d937be2ea8dee984b18b48644be78d5610fa495d493184a198460685c7292628dca498661181a52e4a5b85d30cc6524c5788c2506660cc4493887d125619742ee85db15262f9c36e946b190244cc05e54b9a92619846069457296f169c6055493984a24ac3d45491916e15baa38c6ad0d7251c2a3ec051008e0552495c92b184b197c3308c21184a169c32f8c1b0cbe29042ea862b03864ad2495c5fd125551b62f5824704a21ae48f9843a925b10fc21d837186e24c8a495c661181a19843318af50a36205c199892b125a51b4a31c4950a8d269e4d384d11355514614d81f0a5d74a1c2ab92eaa8970a7c1ab4ee99dd23bac3628ed0a88b2d3c1e68edea87f394425953cf8bd211728a0d1410ebd4c1e880931085c7194c32282e2885310a498353c98582078a9ddc6cf27a5001e02b80068feb00ec1e687f4902b0f4429a88150de901a603480708db307ec0cd80390dea072436c8710a68f019406f802b077506c60d881f09a4b01ec69281288faf11141df87d69dcf09ac70447b186de3b9a25dc4bb03e1004e3d88013075d4bee2318d6ea5df0ac497792faa67307f49ee41e7858204b40f34809877e202297ac2c111954a360db821aa36303a4a25519b8b4207c286cc191279104be1bc83ba80130024005812ea13b2f842678c36851f095410f828e8ff71fec86c500b87b6168469283ba9f03017c07a80de8deb03ac0384169843e05a2130c2610de91fee00f87fa9de732d445c4ee787aa418a05ec6dd01be180c05e8822969f2d3c76b83c721392d3e1df83c31dcd26f63488b4e8ff34ce44de45a38ff2168c13c84671c4a0ccc3054a918bba176c5484ef1974a13445cb4b11a3362e92566cacd16d60c445884eaf96162e9c1888b649d17394c56583211641394e18d8317157938ce566831b062e2afa25dc4b5097606c2712c5a3289136e67f28eaf1d15365e80193ce973f2e7c2688bb29aa705047914d4d9af635c420c8c9c9a6312842634d2792ee50fa661c13b1bc532ee36e9454969f1a4c34a8b4e995f354c7bd4ca199423e0420a8ef2994310642068ef09933134c61b47f98b4609e423387f90dba182a3fac0eb0fea04aa41bc443001d1fe613c85a308ce51543054759806206cc805839e820f041c6318ccb05421fe46a047158206335a385c045024104a600f83ba820f0a7c32c8d4105f604a403381070e1604d40a8470b8292332a094cc9919421d6410e8d3101d604a401c806f0e161c5c41b8d97020e102c358863f1a9a351c1b8871499571964a5b4ca1853e1964a5c47598252196c32c821d077a187c30985bb0afe1d6465d8e531942367c2d08e3507923932650c0e3077a00e432d81fb033638cc3a591db0e2e1b5c384872503924bd42058387027e0e5c08e8cda8eb3196432d83bd0b76184c094829f01d60f441e38759194232ac09f82fb1c0532ae32c865b0b764bd46d185a11c7132861e883cd077a196c10e870b0e2e1c9420583971c511d662bf8759198632cc09f85a1194207ec97a91b11c65241e02a839e8f67038c6cb47598cb20bec655471588064d1c20380db02d613da094c299053e04a40718d37251a3262094c65b0cb2179430f81290f660ef430985bb0e2a08fc6b88d7b28c6524a38ac7151af60f446bf4715877a1ac410e82372976389421f8db91c5e0f1c1308e1f195e168492187151b2a388c3ac819f27751ece09487b31a6e351c11b89070cb6196414f821d00aa0e7c2058c992972365a686c05302411ece11f8d368253187c14c829f043a04a22fac12b1aed04d6025812082571034a2241298076196469b8d51251a0f3464c88370e32492ca5c806e8163196c00e80b0820f196c49b8d3728fa00bc00d865b020e04a41ce8487025603ac6a8412b8cb6041c00d802f073a04d432c829f298a0bec1de82f7057e04fc082947d01fa04aa083d47d053e1964a6282f7057e04d417d813f020e0414a4887b31a1a349c68085f522121c3c30f947b28a152460758d318c3e3542686c29f0cb2531417b82bf05f604fc09a810528fa03f43d983cf025751443848729025633b23d9c29f0cb2531417b82bf05f604fc09a8107020a51f469894911a1a1ecca2854c5826a0414a3e806702ae0472a60c13109995246a3e802f0036196c1de839d0c3e38a41e68e4c9f0719647c14135a8fa019c01080270c7618fc14f94c1026a04c4a488c80a983196417d8cd6a8fb006c150829f2982318c1f5813128f9530e32c82f718ed53068ec94bc9a9b10446a654bf9b0a360c12754bd8cb20bec63b49078062007c4835463809e518aa5dc6b10cb60e5c02a843b06e20e72657c46b087e))) (q (ReplayFast.packedGroup 6 0x42e60af87f91fc940162ea8be116da3dce1c4943e990b19f42dd4c3ba526175464282ab16dd211e61d90eb16b62dc45b68b690a72211c96e4c3b8ee61dec85e872d0a7230cc61b92dd18752fde9348bf69bc71ae435b944308b932168028684973717545d88baf164a516c50c4b1b8686128435c8c85110a378a577ca050baa2822572c6b917091da6a168174897f46f45cd445fa4d22dc21a1c17106161ae45c284bf0ed2117c572834324ce51021a1c6b9170a1ab416685b30b6a0aa415c8735068620a45b8903321712b9635c86ad16360b342d985b5164e4e948f6445f8ed212fc18586b902e21adc5728aef0642117c2838dc3a28243aa5c4c507024a370a577c6b9170a1ab45c482cd0b6616d45d9903323d92b963b484bf06161ae45c283370d6e0c4422f85070a2a2b942da85b320663dca572d4e11a55117e2508c8509ca056c442876b098e43dc26581bb06ee117c88583d508b92b1ea808d2a8ed305c425f8769158e49a42d98ac2958f05c425f87690d722e1456392690b662c5a563c30b02e212fc3b485331a2e16cc2da8ad1266247b255bcaef156e2b1a3b4c6b90d5a2b9435c86ad059a16cc5818485a3da16d499842cd87fe20ec28a8545090a0b3225fd1df097e1da492c85d51a2e2b0292ccd1715792c8628a92c08ed312fc8ef82a906860ae225fd1df0d722e14250830b097e13dc2838b21055249642ea8b2506421da292cc2a91d161da698f875e897f477c25f830b0ed22c8656585d5159d1da618587691642175459247698cce22140ad86b907fe128435686b706421da439b88490ebe1b2428385ed09ca0b3426584870c460f54120843ea3bf1ae41858b8523be2ec65d385d51761477e35c8b85061649642ea8e8b23be2c2a92cc6b9170a2dbc9b28b14970b1284292949321d912fe35686b30d720c2c0b884a124b2542c2ea8b85097e51065a38aef26cb0aa41889364a4b30c2c0b886b928822b1c58d82a906420ae43b990bd247a1d7c3b4850724b151060b89441156f345c55b4ae5a7f62b92a20d4b50a0e39721a1c31b0cce128435c86b30d4a1ab435b877322b642f43bf879d1a561b2466283430a0e17b4092827f09ca188ca2084cb07ae1672a85c4a117fa12fe29294992a1612faa87c4a12842148c2938c80898b2d145c38d1718110b3625084c5190905c60b885b305994e8e1648336859b05c416695112a1e16d428a93a2aa230b340b885d72a22543c2da851521395446185950f0a0e145429285b5274a41a4819550f89421ae464284e5110a132c263837708be16d4885550d88aa0982166d1ed0599542e70a84e4859b175c5b6950b0bae0b345f0550b8b6a05c2a68cd9305753abe18b883c897f128429290ed0ce613ec90c818d29650b361c2943e82e3176c2eb840b0d721acc35286ad29a2145429181711b42543425f84032a1622bc0af82cd256d3a2e7458eaeaa1b176ca6885150d7205c46d085d708161284921950b0cda1322a84cbd924d22f2a9e4c84f109913ce1f1862282e3534429385230a4a145428385db09421ae4185815b09e622140b894b3005e54249e491b8aa1730ac9348c42aa0f032410d8246a793176c2eb95072791542635986a50cda16e42c984c8aa0f2e8c9fc9505a0ea1e3aa68c40b296b128435c8c8509ca221492184caa92719cca3bc885098d4f262ed8b65185e43ac3bd871d0e5a05ec20d853aa3732d549348b629fc31924320864f0caa4a32181d0db0606092c8dc8fe09a7f14b469f44f582e213d2863c665218d4bee08294d086ff0dfc97d45f984c64f22253c44f0bf10ffe1ff84a68463176411844918922151a404c445101151ae2999492a8c31504a5a407da3ae01f2416c5e3105900de0718036832f0a7c0cb543980c650e284ac5e52129122e281848aa7bf19cca3553db811651829dac0f328ed4da62ea9186a56b1a3c93552758bca4f6a90acf2927690a5e1858296a35f1794a0250f18baa4ad26a2c6e31a8936362ed8d8ca14f178493a50978bb24da22fbc4530bed380634c8e00a12b0c2c9ef48518a06214276ec5d52429122e376848a9dab178c8d74ed3829a4d72323c64721e117ee0c486c50bf52d3e7698b4f07920f141e08ed49da7425c76983cf07963b72769d09507a23b4a84bd0a7212d39de73b907eaa0709dc0fa4c918d2a43523f0c38b09a2324226fc4df0fc214e286bd4db04a13746336852521da445c86b8dd0aa03211c29c48538cd2214aa7fc5fd221953f62948822a9f7179414f94db27bd1f5e95887d6a53317b49c84745837e1d1494c54518f0a0bb4a2893a883d7134c29c41b983d606e29a7c165269d14f632d853ca207135c7be4dcd8aa2176c8818dcca5134a249e652c18dd24b02a7cc3311c41511605083faa14f5114853544b86161baca2554f78a9e0f7c0a854f58ada22dc8c054f382ca309a5d6c1f9175953c633b84c8a18f155c2f7858a822b045427c42358132431c11a54ef8ac6086aa76c10f0569131644284c4a9d72d0c87354e9a56e0de2337c66f05e21b8c20742e585ca0b9c13b81b0a9cf09dc0fb5149a2920b0aa3ec32114e5500e09b917d28fa4efca0154e58eaa080aa41c1c3290537ce2928df2a9071b4434e86fb0e6a520aa71c5dd038a1fac8ad9483a90615b2a70c84929bf1d049e654dd85e2057aa6dc1d103aa) (q (ReplayFast.packedGroup 6 0x1f4c0e0851b0a3204dc35c86ad0a9e19ec35986a50fba264466989a714ea0eec2ad93ad143929d62648f85094a287687393ce934f00bc00f8120932319ec68684a5275a513426447dd8fba26445b091870bae122459f4991a93e2bbc8c347dd941a2dbc5b285d528ad1f4e18582fb0fa61f6608e8f3c81ff19ec07f47d386161ae4a3887c18f820acc3854059802e008402f80588e1704dc0a9870b25991f06653916504ee36dc19d472b925649ba387d3d11f09170e2e181c08d8f43d413e45c3802a05c418585070b861b1c4c884d909ae2e4c2dc8b748d8f1c944c184d909ae211c593468d82ca1c3a2e1c30b002a170c35694dd0c8e05c43468b9309aa123c5ba468d89361a3435685c329ba0c2c00a851b0c8e05c46d48507091e12240b2934f09d21f4c3ec87c70e621b1c26a8b87070a12c2363cb7302f21074258468d8d5a170ca6e830b002a1cac32345c382e2146c6d4850706161a343e08ab3163a0df433382a909361dcc85e87cf0d82139c36385c316491f063e0872515911f061908dc28e572c9c26a848f16311c960b2871789361c3e2748cad0fa51a365698b29172a126c0b284e923161f4a323c6b90d5a153a1bed13b156508f633e82f6802b1ae435680150a9d0676871837d099105560f58b92826304dc33d806300ca0354264833b0caa0ba207fc4c919d209dc32340fd80aa15ec3e040598242055200ac17128e2468400a8f9e806f34a43ee4015806e005478a89bb002a1ab402c815702b204c409a4015806e02144dd813f02e2005402b8f031e92115c11e8243048204d49da8ffd1fa63f247ed80fd1fe2067401c868d236100564dd80370029016622488510085005609f81710e1e092c884801500b20534732823d04863adc0ce8ea080b33bb411e82431ece06747a940158e1e03fc02c8085002a05347a440159cca115c12193b51dca3a8400a8ed6806f26ec0b8821d006e3f92387c70f02920534743470f9e5a052c73f40379e9204fc0a4814d1f1e3a4c125872b22121c5c3878725006e102c1de88a31fe210541e18ffd21c63fda451d11d1a19149e0718dc883d7394489c41c18d721ab42a441718d5a1ae49fd81c115ca05c40f589a715ca149c8fb8b5c8a4f117c34a88a28a471a54188837483d729d455b868f0d72128427b81c1061605c4361912703d643ac59341eb8616128435c942102e20704572850716224f2458d868f0da6210469587df0a4e148c35686b703d6133c59e8a1d1586263c59b846b026e0bf490a85ed23f92cf63478317269217b48a38bf919212c6e34786c3224e43ac5ad4b118d1e2c443478dac956f05c48c34a7582e22adc8c381c115ca29d422f8b5c94eb056c0b88a74956f056c0e08ae502e22adc5b88a758d2a29d255bc15b02e22ada588c88f16b52ade3478a75a0ea1b5250ec53b16b5269e8fb8b70918b29d404d41e7830a079a0e0c59d15ca07022cec66d094238c428a947683830c2c0b881c10b39211e2dc8b188b3b1ab435c91f70942211c36886d5227a1bec390863524ca1674a6e88c5167a4a041c28b550b6e2cba462d13d0c6e1b5439084ad23d6133c2dc8984908f4bfc3478631168e2d7415c81750ef618bc0bd815b0e5a10646d284f68b3b4bfc34e86d5227a1cd439082a9057a499455b817503760e0c1c5815b1bc648a2262cb81070a2dda1bbc637227907061858171043a0702172c65305c90d0ea59912b02d507062d681c0863f0aac18ec1c321e10b3618b8a0883831ab435c82cd0b7222941ff866d09420eec26184c90a0e22146d083e70f5e070426287af105e1a7485e87350686520c18e91a90b662e8a18ed0eb164507061f38377081616743d786d30d3a1b5489e92ff06e61f7c42087350e4218dc31582ab063a0c7c36382bd095a070487d84cf0a762314073817a8b3b1ebc262c6d5227a1c8431b82ab095a2ce42678b5c86ef1ebc1bb8a2b1496133c447437786ee46a46d68a0886ef36b45034343942e287496e8a1882e30ddc2dc837716361454283834315ca05c4250830b0b3a211c26284d9134e04dc17e8c0311be2c442688b8096231a0440e90bd1e422fda46fc4d11679211e262926917022cf47578bf68b3b0ddc24385b50b3a1ae458d85270a461454283834315ca19ec250942106161ab435b88470baa2e6c58893911fba17b418b862311be3202588d2691871211e2da84870a0e1ab435b88470bda188c4268c80908f4e44949459d86ee2c6c29385230a2a2b9425086b928420c2c35686b70b3a4f2442384871902188c2d785ed162217543ca91b91de2311c332938296232b946278b6d1a2e2eba4cfc2fb1e79211e2da83768b3b0ddc58d85150a0e2b942d7884686ef2c6c29185150a0e0d0c572867b09421ae4a10830b0d5a1adc9e4899f29ba04dc2648bcb1b420f9c1bb8d0b0b3a0a9c32993bf0b32100c9f980a32a1e188c2358b59176240146238c2d162236eca1a4bb1a2fe175484e4b5986162d649d2903320d24f8a5acc30b16b22ec497284be96b347840dd8c3b048e3abc972820723722cbc3c98b588b3b128435986a50b392f2e29385230cf6128435986a529660de42c9499f933e2c6c28a830b0d5a42e42d982fa933f2c6c28a899f137704747a4499f933e133c26b89ba933f267c2698bcb0baa2f3a4cfc99f0baa268204ac0e50129) (ReplayFast.packedGroup 6 0x1f7c2758b5108be33d426785af166d151624d869322b61f1436982bd227212c42678569166e16ac5b144eda1d61dec8ad871d0f3a05d40b293cd184e43ac8ad879d09d736741a244e7a1d64d8425fc4dd25ed112e339836f1a7e0eea20dc41708360aac34a801502e21ab487587730f9e48f4225927124de18a432e892b02ca44f41828c5f09d213b418785070b8213ec61c444ba1d61cd441490ba882f49a420b4109826e054c385802d094a042417e93d6882f0054185844b082e2ddc1858015083616ac5cc8661055649ba20bc44b002a106c0b890eb0e6a20a420b8165178216ac92f8c0c882f105c20d82ab02e21caa20bc41b21d61dcc91e82ab060a0c3c9fc8c5f0ef61c743e7844b0d2a0054356913d02f2024c27384bf082e2d9a273cbd30ce613ec28384eb0b822f3a25fc41b21d61dcc91e82ab060a0c3c9fc87cf002a1ab425f8bf7093619cc9a144bf8d720e4c27883e7263a49ba225c41b055600540b8830b0d5a112c5cb8c0b02ca43ac3b987cf247a0c147ad93f9061e2bf4617867b09f6141c99d444b802a0c2c22584bf083600540b890eb0ef61cd438e882924be139c8b08c0c89cf106c8758773247a112c2ea801502e2139c0b285af1781139e15593f9060a0c3c2e38c38889747dc20dc01506ef49a41b9d1ed27c616bc2da8b5716aa280c8e6925e828705140a1817502f614fc07580390f2e106c4624309a8da188a0e0cb3f0bae2d820cec4fb0e5a141c29c417f890e10fa07fc499074633ba03cc7df0f3a0d1499f8538806f0bdc0a94015806e170c07f8311055e1ae46db801502e201e415c8773247a436c68b94f282db1cd4414914281ff1ab435c85c3002a36dc01b807916e244ec3b98549217a4e2203cc84b006f1ab435c85490b8601e40b88015006e2b0c55c86b91b6e2b146d4850723223ca40b6881f22b6327c07f416da2d62b1207fc5070fa205b436940378d5a1ae46db8037062e0704283906915f205940bf93f8802b01e40b886b90d5a03fc00a8db7158a00de2a4850705562bec0b2869521d61dcc3e7923d09d6317c89e85c11629005607f80790b8605c418580150d5a51c401b8817033a29040b28cb51eb5067618885ad0b6606743c0893b184231040b29480833b0abc72c401581fe00540e0851b0b6616e45b28b39141a070c94f877924f21c340ce85ad16d5067633481dd0aa216341e4820281ff1ae435693ff0b86397403c85c301fe0c5c4f383170b722ad42d685b3157e287455e417f8f1e1cdc3918849243613a207fc0790b8605c407f8ab909360dcc8a690bd0f9e1b340b6c4e70b7a2b02098c15126b501e60b68079270a1ae43568549002a01e42d68647091e0c2424183770cf605c418586b90a3a1c940bf81310f82315c0ce81ed0c020b243e98f968613247426a8964833b141c2478489090616b462b8c8103da180413e82070b4e067426a8c4f1812309c62383ed0f2506765e48bdb177e1eec5f1407980f205b40bfc6b919a600543568137023a152428d888506ee05c4797816521f105b61bb80ff9a2e170a03cc67b06161ae43568db70a92153ca67851d092a01e455b833b0992195417594391dce151203cc171002a533c33d86b90d5a153c244819d092a152428e850719a636dc184811d02da0ddc2e1830b019e035414c80ff00f2132432a82eb192a1ffc22587711aa601fc73d8e6f02fe39e47388e6d0bee3a023b8c7710b6605944cd89b3271a26ba225c0150d721ab42a7849519a636dc1bb81710ff6047403f87dc80f31ae4356854f092a15246698db7023a1acc352882b003e356c03c844b0fba1fee0b289b68ee3059483489b4889704743b882c91e7903fe14c825302e2005435c86ad0a9e12542a48cd3061205b41bb85c304ee01fc225815f282a03fc6dc85bb21ba4f3c0b281bb0e4a22ac4da444b8d72334c356854f092a01fc2a4851d299e50e433d8489033a047416587d31e7e0c5417f8e6f1eca3d8c7b08d5308951dc618b8f3e8897112c1e48770861319ec35c86ad0a9e334c3fd830909911fee41587fb134e0542184c6b919a61ab42a494dd0cf61954252899082db19ec35c86ad0612132c2648655094a191c247816d29ba26464c88a750b7505b633d83090992132c0b6811d1e5d15160318c571982022c12343098d721ab4184854e8977095c076930903fa3bba184c4bb02e219ec2a2851d2342146c559837706161acc352848f156e20ac14c8d5b054e3e6c9d1861104fa081c65a8308897705c433d85450a3a468455986ad0d6e12ec14c82790c461f4c1658f9a89771a94359867b0976151255bc495091e4d1a2a2c6b90d5a1514263848f094620aa559c6b90d5a11648b64a758d721ab42a785190fa63e1453a93cf07de05424c8cd0d29ed1c96283851b13221c944db499189b250bc613437782e21ab435c801506ee53742a4851b1b52141c2dc85b30b5a26444b4898b1312261450ec551071253124c8c4d7165a2ccc4fe8b3109361544a4181c3298a176c15e838316561dcc41687cf26f91f766a98e688fa71acc35284b507ae356c2c9437782e21ae435681c10a0e146c6d4854f0fa62d445b68489168a175c1bb90d28fa71f4c09b81c10a361ae4356854f0d661a944c8815129ee1f7450e86531f0a156c7204a1d8d721ab42a787dd279e03dc66980ba9323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78438b806300be244c330823d0592049c38081ff03f23a92093c0d31f2a030411e88c705920bc490888770e2e244c92f88250e1a19840f081bd027e0354030805f00460c5c48d86dd1c4217b4309920f0436155c2c5904f03f207ec43d8e89024e3a1211ec0c11f2a1c5c0318061047a0c3c175867512360c5c463423d81a6030417892111f2a1c5c4898c7924bd078606980c105e23e540f085a7122248ec48a41e19f2a484448991cb24bd03067ca871701aa031400b8023018222b443b81e1112a073c15281bd050a0b020f0cf95018222b411e89171f2a078443b42c180c601847c88727058240020f0c0d30d121a1c38b8f9500ca01840128017002a3e146a184c90a0e078428d90c512364db40dd81c3214e2442397c6e910a21cba3c9c5eb04a11cbe247872e8f1f176c3f0472f8b6a2a62060c0c101a508f611e80d28e330194030941680b3018402c40d381a639d4030871900b2218a38ccd430a0e01940308f8524d221f428d805900ca018c0108017023e21947b78f590e3221842c2939081a7034c3d69392867b1cbc80d40d38e2e035406985b90f5a0cf43c785ad0f260c6c90947939f2a018c4898d1310ed1e3e2dc92728ee33af47e08ec08e5f161480f47258dd2123c311471791de16bc47d8717120616d443988b129aa0aac45f472383fe3ab238cc06500c64a648fc47178b7223ba387c6610cc627ca385d40f0b7518be31782b90c6218dc67c46d58f4a0b1a366c33319751976a6c942926e9191e6f385c99a061722300c5c520b917e635386b306bd17de8f380108ba3087c78245c3a9a212ca275c04709d601ec0648cc1034e4c6a2e0c08301123bea2a2c67b09923e1432686550a774d448d144eb808e069c2da81d488bf011c0ea410b8216439a20ed0e71a1a117220dc4331539097602681d4841b1254311419f833e0974106441387b6402c2d080311a4a03240f8412d830a0b0409685f886fb15440e1856e86cb1c3c87b42ff89aa4f0a145d4a51dd90a0e0438255244908be4f784d113ed05fe21d8e37086905c60b88bfb0bbe2aa20b8c5dd0bb62a3a0aad37915521764621414383864b4c77c409b86624cf200ac015083605c404d814316b650bc6084143883605c404d815508261ab41b280850286307c4988b510d2a05741be8a3f0ef21dec39a915b0e361cb434e879d045e345c1a282830516309c18782ff0ce6144c27d85ed0a0e308c29c853b0aae175c2e884cf106d050e24d836502ca1a4c20d809b0d721adc0a1877b0e6a1c74390869d02f644e42588093099e0e0c20e8b3702fe2d120a1c15506ca059420d809b141600540b884130d5a44ec15c82bd15860a9c0dd81c30cf646e422f87cd0f8a1d0439887df068a0d1c0bd830f04fe024c0a1824709a63614174898e88bf126c35b8857227212c44c784cf070604dc59b845d1f0a43dc5b6911907ae141c8698b4116890d960aa841b02e2026c35681750e7a1ce4398871d224e1f1c3e7923d0f4244ec1a2830f06fa1a4c99d8aa10d3a141c1b28ac32492117a1b2d18106ca317a1bed0eb16a1050e29c8cf50a0e13ec5b8409b82aa0c2c35c86ad0d6e08741be809b09d503968a48344813750bc24d81430d2615143bd873522b61c74390869d0f3a05ec0ba913909620d1c04980e5099e0e0c01f841d02be026c3d987192406092c2e085c30292053474145c39e46052c73445c1823a261c7348a55087d151689d82bd0b8204742a245c1857a53744f381c30b6648a22a2c969038626242db914f1309050e349813f023a3cf417a82bf23d6215c26987cd0f8a1cbc39887350fbe050c15e44eb86fa05540b886ad082613aca6e815f0a8a1704875915b0f3a0d1418885b915ad17062dc8b2c8a8b133c8a7814d1d26151455c8b4d1402470c0ee81ff1f9e43d47e44545899e43aca1f877b079a4792275c6ad0cda04742dc914f165a266c8758d1709a6456c03c8bc886fb05c400a86ad082605541be8c0d169228dc87587730efe24ec57894dd023a26b426285b917810df6a178b5714060df42d98b54898b135c7a4437d8aa253141c485b9165d0556209841b002a05c418586b90d6e055458f8b8b173a2e640b2837d172e16dc875849b0ee61dec3e7871d0e422d9c0bc84b107ce024c1c1843d09890df62a88a13038646043bc86fb0b7215bc1c48b7682ab05c41858413083605545c98b8f163a0df45c68a110aa2070c8c087790df616e42b7838916e90df60aa81710616106c2d98b9282ab0c2c0aa84cf06fa50bc423437d883600540b8830b0d5a2c9c0b2950511720c3c275867b06f913ae185841b164e0594a8288b9061e00540b886ad20062e7c339837d89d61c5a0aac21d061605c420d86ad0a8a1ccc3ef837d057e1704a6e8155164d170634991390f9a1c8439887350daa43ac15e814313050df60f5837d0b7b364c89c45458f8a44e2284c6b90d6e24b2274c7890fa20c1431b84e889db063c8d044eb8a0e4e7c27d8bb288270c2c20d85ad09d62c9c0b88b9302ca00545ce84ed1766104c1858b270d2a319436a882f0e464dbc64b85c5175d13b6185841b0b5a13ac5938171172605941558695082620bc91e8d9d0609104e5d785d50b4e2e921b2c49b22724cec5b384b1099e14242e084130ad201041b244eb802a106c0b885ad09da2d6c5a885450f3a) (ReplayFast.packedGroup 6 0x205c28d848b0e5d24ee3b9877f223d24ce4f486c892631764a00492d91f60922494c663055213646464923870a2ff248dd40d05d5245e07894ca869f36141a7491580661e5c9a84903894a240a489c3310c0a4dca488c20928ba384c2e6454b8bd237f228ac83b2486145223ec47d0a950d3e0f8826b04910d261a4834e90331254241881892170654298490989a22a22481c67b283923ee936824c86cb15741b248f7891a11fc06f48ef8ca64f5a472d1232739235e33a83330a4213ea464c5d707da4a52463cd0b1b8d23162ed85d517fd22fe89193ac916313444dc48ad89fe1aea0e9c031003e074a431c69510c522769e58a38912b49a454f488982a6055c022920c910b2214a504883861653ea03ec07700f921fe0b290c08903120424980de90fb53345fe487b8662037a16dc65505b61332439c015049d1c16439870517ad0976124825d049921de08391c490e71c142eb8bb690e3197c285912090df065406f486d861e4d0200bc139002d145628a92c6846b177c11a48658d1e1a4462248638d222d82430c32901bd13a619094270a160594274884090bb126c9b890ea90b7145469848598bb6461a427c8212285075637481d4909b17549f0484789b225821afc6ed06bd06b612681ad04b920f60db8218906f0a8c899482f861e43823ffc2a929a91fee54085d917ad0d8e28f83628fc30c3c3eac67318c11f4e10489528df31fa437c8952882b14b406f4411882a1f4c208840d1e191f4e83c84191e2110567899083082a41ea19ac32b066a1cba303c6730a5a181a3e8d3e728aa45ca3e6c191099915f637085210afa0d6a3e0c5c70b7515f615186e10af919769ef865c8afb1024301857c821b0434264454581e202aa00bc0170a8914ee00b853a8f77005ca0147b3802e48222b0c0170ac1197600b865c817b005c05e47a5802e52523cbc01719110db600b836c8e5f005ca144603802e180a393c017277d1c6600b8d328e2f005c64045c3802e315a254c0170ffd102600b912481bf005c06f4033802e00ca200c4010b8619ac32c86970e2e14042508525222e1d8c2548409248643ba38bcb85080112a60c6816b09520d0a2e1c4010b861b062808b848b87100438b95090a4a1d8c02f87050d8620842e18061216e2f822e1c05f0b86345436045c3a2c62ee42e18bcc8e2f16dc20047058bb617545dd47018bd6443a360c7f91be64cc2343c52511791a0e2f592168b870e2c3c786270c521c1485845b789fe36da2d8c1c30aa20aa496891d08803017c200942f178628840e188790baa2f12200cb3113fa070c91d8b3486c7005c42d84890bc61b742908c810c4651143014339a4d22f02182c21b216a09cc289423d80be36b20eac5030912153a08dc5dd0baa2a0a06bc5031b6d03160b287d481830c3c182406586160d7a031c41d1dd901869bf8bd880bf1a543488b3480b314942634025a2a614fa011c5e321e5008634990d0802f01947ca886d00ca3e5401288f7004a018c00b80c100ca44fc010811f0046018402f85b10b6e25240e18e6b1e4a05047a94025818a01940128e050afe16e402c40c580c6005c0608065227e3cea031c065018244fc34340599f2a030403282ef1c9500968038064804701948038023002e01940ea85a91f2a00942db8912804b0194011801703aa16dc00b80c100ca016406286e7047a140c05382f31cce3bb406b802509fe10047ca82ef023606ec0318877115a242415481dd0b8610547ae411b8182019401080170046016417981d50232046c03285a91f2a03048aa8f270b6e392a02cc0590042005c72a411b80ca005c01181d50b6e2162069c36312c50196360921102361b043808f9509b2231c03280d3102e246c32f896081a713647ca80c1061e0cac48d865f107a141c19c86831215019633d80c100ca018c0308d430992213432a80d28e031b0479588588d833cac360872f10c621748f646c18e5e213c09f86c105f21c0443e84d324d223940f589328e031cbc4a1884d06711b0601080170d8204fc72a46c18e5e21f402c926910c51a260fc8c6a8237018402f8021002e3c04010801702363a8a19cc06500c233aa11ec0170046073c060830b0672005c0118a7110e1049e7ab8e7103f63d3a069c32b05d5030606980c1024e399c11e4127824e017c7498f491e6a28b406080211a79034e06980c10d0f16e442c4417a3b61c2499c41e184560dd2069c0c105f6034a093c12703c2222211ec06100be1f720f0c5b92771049e069867d01820bea06ac7dd1e910306343823d01a6030417880d5111221fc441925f0cc2154440e886f0d2a0aac36084990e31035606080d305e2035433d806300c21c6432a82eb061e1a1c4a681c30e2e0784093862b0eed03560f08023002e030434381d51f2a1c5c06a806300c2497c33088290e821a2433d87190942195449482eb0d260c3c93f93330e02174c44e827f082e086c124468983c2198409341e18d0e08f406980c105e225244ab81e1103e456c77c88d6824f030409380d305e2019402f855103861a241be856d0706176c1f28487124652dc46446898fe61bec39a88251df2497c47246878b6a049a0f0c06500c21a148b5895b0996146c0f042c18bae49fa11ec5af024d0786268887c824f3e5443b81e1038624442d380c101a60bc49088f9510ee)) (q (ReplayFast.packedGroup 6 0x19cc9cb92189cab063c06f4e51837a4bf252fd13b14bd392e1148f1c937f13444df4e47912e532c064821a915b1ba44564e45907e501ca564e418c3e10da2a2c0ab275e1512719c4d509b22692709c4d50ff538366c28e4e9c0b1bb44564a618bb617745304def8bb617744eb4de78cbe1a3c545927e9bc7197c347916b24fe207c51792e30bb6275a517c9dd0bbe28ba6ead03920313726818900d03f63ae210cd4090431370e18793729b7b18445a74dad8be6295421b4da58a02350a6d0cb4507da2d4269fc6131a7d21ee199887a9b3b250c1c641678be6059c1264d93936a0fb44d54d5b946602644f14d5390be3aa40fc8ebe89bf25b426f8a429a871a5c89b4d3f8c2203ec3014d3397f630641f68c428df31be47c54891841235d46cc889081530134054478f94061e3c4ff4d259a4a219a0dbc697036e0c12694c6e1065a4cf2692c95b24fd0a662f280c9053209cc496824d0862188a2a2c5450dfa188a689c4a12431008624d80209a0f09fc926406198760182640c099168926ce13b89b296bb320462141f783ee539c5ae4cf989a630b2677c6950d222db2657c813195d084610881d70a2533ae3fc8f48995f48cc27d418da34206340c784fa8f6700cc3d98105098d32b61458f4c994f02940788c9e9923146c9d54a91952232424adc6610cc6256a650c30f0d5613ea64fd3af0419325e96e85ef234e2102648cbfd0bbe2aaa491c92315a53236a648be899132f845de83ed178d32065b18209155131e69ae854e98cb4ec45b843818caa0e02630cd1525b5315ea3384d522fd227e347934c912f5274124435386a6227c44b4c3b870a0e245fd4c399142082447448ad8d3222b24b1c68f12c5045e1ff8501022e00ca4dfc4d9137d2c964e484d3186526a69968680902b178422e4677808a43a2300c66703ba20522d2c6011b79158633b85610b4925fe4bf81dd13511f9e3f38b24986b063c2654c2f8a3a14642044bc5978a39a25b7cb6f14b130961e78e6897f32fe47344c219c8e3dec1e18f7e981b391473e4bff994232bc7bc4bf99e820f0c7a14bf79cd607e47364bdb92e6135c4be48238e924d4c4114bd7a4a20c925e5c5e10abe11725e2cf3703f63ce2580d02d16012f0e75483c11d4d1f9e3f38eab079e41123f3c3d107963a9a391c7230fce3a840fe90168e4740dc391900897833a8481583c720512ede7b881fb079a408a5d8c05307392eb67af81fd1ed52e7e2bd8b4e9733095c5cc442388464cd2592cead208e0f3482640bd865a02f2300c60103fa2c92300d0510c02417a5cdcb9b1d560f147544b9b87920f448244b95972a3ab25ccc0e903fa01b614992f100d92e5682383c3209517262e48f8a970b0f3c1e488dd03fe4082590ce7716423cc47654b8197023b2c1e28ec697030f247f64b7781ee01fa1c0c65307012dbe51983ed147d2c06580907c96b308244484b219c1a0efc7624b019d9a0f0c84047558eaa081242dc67b026e216a1b1c48906c646d2567c3ff0e4d2b06330865f12c129d633a9376845f212c1178acf14ea352458a916b10521d049e68ac094eb212c1178649a4d22c02117c22f109629d40ea864916b103ae22380ea94eb29d42f0822f0cb619f400a82f716de2c8424490c9258204041fd8b758b6a010a5b7c84b0d222dbc7d185d715aa2dce26a91ec96df16d453a4b5d84f2144a53ac84b16ba1a4453a8fa30baa2c2c9388abc94eb035c1174485a3022ae2117c22f109619f4242422f90961a4433e8a7525b61754a41822e94eb212c3488685103e1b4c2ea8a7496cb0aac6834b5d90422d663488fa2904317542eb8ae68ad71a0440f88210fd615aa144c4ff05112d360a48059894219cc02c4b498d2a34525a3c04304a12cf631984b09673023c045824e965b155c2f7935e928317944a04b2b8bae2e0a594c49b25a12c967648ecf0b8a3ac258fc043107e094258dc51b25b12c661c190b69623141c9604affa2b62bee0e1929e95df441ca24862295cb07d4a24827726e928860fe8a20906f0edc2dd47a78bca03241508fe104911b5e38b8248882b14bc20a41c98dae0722324c5d90bae29822adc2ed0f4d0d962ad83648a2f178c41b42db8c920b6a1b1c51706c50836374820c956718945594009816e00223acc1a70eb1008e244802295af19cc69f43ff8a020ffa569c40117b5235e36f88d68b8302142e04acd84ae2eb2562c695269d22463488dd482c7016c0b1405d80ba224212fc0e904bd20562f792ea81d703ac40a4ab7861649d255ac6911bdd2ace34d8c24953309fca6b4009816a00223acc01d0eb105a612a81688f4b0cac3d2400583fa001243cc69510f12a0e17f93c08fe317543f8452d901a14b4397423f8d521ab412440a9847e02a2428c6ed10a129f615492d694eb49a457e4a67a4d230aa516c159020a055a510c257288d1f2e29787ca9427198c3308b0493d3498c61548fb8616179447d8196939738cc56649b789260a8c03a80fa93671b74a2a860326e926b634a8691141115f6367857c932313644e3498389b2272a4b1c69109a230e24b0c4d11869256e2688afe916313644584957805e128c9c545fb88aa17ea4a9c95314ca175453349538bb21774583494d8e5e4f4a3fdc7fb14fa175c54147fb8bb2177c5dd411b82361fea4a4c0f30499250e079926c8917) (q (ReplayFast.packedGroup 6 0x21961038edc8a5301241ce43fd8a520ff2431c64323650d3e1a78e3890b300c48dd47c183a20422382c165154115ae2b5822e8c930c2c2f5829f090e21c22b5c8590ad61c14324881e8e0b1a1434091f10b5e256a324c56b22b644ec324456b8ad6212c6a48b148ad74da42b5870522d6207c3c4915b0c924bf457d81bb032e081c8898a088ad71c142b58489231e17b441787828e0b45ac40f915b0d1e1b4c2b3913b12a51bb658893908daf1a3c3498a408ad715ac24881bb0f7a175497e8aea8ad712440dd948a8a2b0c3c53a44918a2a02742b5849124d22fca248c6d70a2a02742b586ed17fa19d446b891f122650ac06f8bfd16e612443e046ed821202742b58515170602748b59289167d145628a862b0ad602743764515821208bc2b5809d0e0a14549b38fa28e0b15ac04e85d716e61c14247886328663112431c5d724e22d8240cc015061906de0db94048fff0e2c258456b8ad61ffc40c88598baa18aa40cd26917e91ffe36b856b0ffe027431585d5180e2484489867511ae2dcca1587c101be124628d84908fff45ac40f87c522b61c3c8c347c188022efa387c2bd0ad247222b5c5db071615aa36bc109045d15ae2b586270c4a0d62315cfa30c4a18c493743638a060d8a2b1c02f120506e62b181b88a2f1bac28b4303855e0c0a2fdc5d912210d0e94183428afb1a44464426784ce17ea27cc29f11f50d3e1e18e2884c319cc8fd416d98c2219a084c16d0212098418cc32b21c10986084816d032e425427c8261040e0d3c2f685fd156a26b43878319146113e6084816d032e081c13081c309f217b42fe86f928ae176c46287ff15d513e627c810884c319f4084816d013a098427c85fd1426027443186ed24fd13e684a834f9152463c079865c84c322a418582610bfa15f496c85ba84c322a414f85e5231e0834241848f0e5e1f020b6c109013a09840b694ff15161b5c4d68cf325d2277a0b6c261013a05b41a784f882db05b4a2b44f999e627445a489ce89bf0aa415589e682db13e40b68a6084c3042404e881904c222f4283832b29fe18ac26f94510ab518ae545886324fe1a7431586610e6a4c5c5524261813a09841a78a05169227c2130c09d04c2198c5738a6528a62af42ef887884c30274545927f1cda098240cce750211098634a8a6e83b7076c13041099032042442c8a3522ae296a42cc8b7247e301a40cc109013a2ff4a6688651f451e3e6478de503fe35fa084d187103204242ed916b103e456c32f885921d61e3a42cd45b0386237c92e4819821202748c386eda4d227a2084d16b103e456c08486ed1032216432f889709b2211c91181c313fd225e875898690b3216440cc1090dda0274938934513111bb684a84491152065c14f85e50dda438418782730f0617b43118d1f10320542438d18f0bda21321fac3f5255e21c2084c09d0212225c5488cf328ae279244bc109013a225a45bc5db28ad225e980885913ae1b5e54594568213027444b86d723da264426a810915a51b5e484809d1bc627945298a3513f20e2c36b88b71d29242644b8909013a33cc0e18ab3152234545354909912e02745858e511555225e04e8de68daf27949518a5289f32bec53044cd84f60cfa1a7cdef145d0b9695b88ae85c7023404884f885b713fc888414f9c0212840a742d98b420b6a04ec5a7013906de0258e46829f0b64266409d9212005456f867b0bd2196c04e814f0dba1b349ef90770a0a12846ef81b70dad02764848015281217a456f814f12261b343d4821b235e225c045809c829f2424a0489630cfa053c17d8adf002a17a432d91af0116112408082e3279e25cc4c542e3802a0d3c33d82e505c60644345929b0491027604e86029317196c9e7804f0a7525ce3d38a9c92c716d456f8137121200542f48e77279e2c7c4518150921325cc4b1867d121216d43fc490992124c124b9c5e10cb6053c64889630b6a47b47098973271e1a44560927f102e18ac330830f1aea4d144c54c91861a22b24b1c5b5029e32444b18adf1be63916282830d20ed242648491ec9923258c56f8675285632424b1c5b512c52b066d48fa292c739148f68ac11212258a722cadf0dd2178409b8e7708ba228c722815092c7258c93f4ab7903e1f14259491b81ba459a477c85f1aa63a72444d19f12350b96328864b05c919de2f7855716b1053e2da814e82130bb4084414f95be054c886861311122b7c33b867d0b4e1fe4176814e91132b7ca51815391120a7c33b8e1311de2b7c0a98888951339ac5444889956e19f456f8677111247c43fc8a8327c60bb41558d75061e02fa444cadf0cee384c44488efa30e38ca444c6ed05da0d7c35c88890a9d054e17681528cef169c4774157a73a10720a9c13702a619dc0ab48ef937639f473d8adf0bc25024477845c9cfb2b7c17689ba9cf7228c7a44e79a6262f2a444c137111106e615881b8829f502437585e1026e4f5c32982b308ba107405f814f065639161ef8e44944749a45114e77826e0d921afc2ed06bd054e09b8152986b30d48b94ab7a8122ada56fc84b23da13542da805f1f462b542eb8ade9ceb146c40b93df28c60cd2516c3e102b228b46864e71a6e244ea737c0f504a139b6340881f22b64c5c318927e9cd7136c3fd48b3837a22ca733c5e904a1149e950852681cf09940734e59894a) (ReplayFast.packedGroup 6 0x48741b0828d06ba0a441ec8453007e0c0404a403d815a4aa49418d1b0d4a1a64327864b0c86193420585e9043a1a841c98391163e0a3416e832500b605f4128829100ee00f421091f30eb60e3c1ec818301cd05f6954832500b6023c34c840b08520284217823900220dac1c7835d088603b412b92ab07b2418c254836907560d9c1f981830a2102b632591930d4a17a40cc824f015a05cc41f817c83331a9435185e90af606645ba817c8333093430f843e82bb1d0439883471a0e05ea02ecb6900ba2eac0ae9365161d057662481db1802175c0d2821d0332313402e8bab0d2a255446c815d18660dd4987869d061e0c4c18a873514ea141c8a3847108da11cc5ee91770b6a3be461f41db83323134a1786c1183d0696556805d1756295c61c8c488333017468b8baa82bb0574187805d17562da418b8817189905765b490eb0ee648f445c815b02ca38c460f4097a8161aea02ecb6900ba2c3c04b8c4d0642199c375815d0332295c2f4865b055e1a54185821d285e307c34c8e050a7a30cc280913b180244f43b985d7217a1dfc91e875f0d920b0c889850d03b5025e02e8b0f02ba06642f4865b221e0c2c157913b0ef21dcc3bd86ff247a1c74a178c1f051214046198c01012e056c2928c490b6a52842eb8bdd07ce0e149224199987e31244b985d50aa653d20b0c963227505765568c490bb21a4402e918d161d03063908b3c80bb2da402e8c0101822ab42ef8695220203045568b6905562eea060c0c105da34d2060cb690556017460090eb0ee61dec91e871d0e5a025c0ad8165183e38c46198b250a7e275ca1f409781822fca02ec35714ae1ae435b8b6918920d4455682090bb20ca41a5883d034a06f49e58c6105020a1c8d287790ee6154c2ac815b02ca05740b081990e3648f461f8c1f046617342da83ff0bf6024c04b83e727a210f402e8ae9072a386c7b1435796d231241a88aad06520d2c52b86eb06ae08240de8c61234a154c0b28c3f183e1a64548435786a22ab4194834b18922da461983571392295c5ee8c610aa616d461f43578dd62da41ab8a5704fe06921a8c32921c10d2e62485ed06962ab4a25918f0912121c61989c917b90d2e5b485d910f206f452b4329864e0ca4195883d18922da44ac85e311ee1dac5568209196a145c86f834d069636cc6da83510a02307c8d08898996b2da46248aad041231344ac93af27a612a4231817f196a14042818c1f234230cc2858fb88ed70ca44ac832711ee0c3c5b4829d032e463c06f81bb0952118c3b58cb582b60594a548c1e907b2da4103883d061e32d43fe483d8cf6178c37592a91bce0a6c13a90df0912121c6198bdd13920d5c9d3944b0d4a1acc41e49c996d20bb452b84e71391379e870821697e705e404c90e115592eee98b8a568d43196c22e86a10cad2ee62d98400976b0ef422e8dbd0aba418a56ac5b50b4e2fcc3fd927c8fcb017c24881bb176a2eec5dc84d90936155c4cc87e5240e2b526f1cbef070a2f1a6a9c85d14152e6e5cd8d5b1dd92e6e5e087231aa62e6c1e281f91ed1374651981bd151d370e00c8027124a04845ff486f88b621ba656c5011ba10a2e1458cac9b130074a2743c79b120f1c74883c51d250f1e1e383c91ffd36267fa8e8f07a23fda6bed2c512e135d697c8a51037a2aa26a4c5a7275d245632d891499d31a747aa927e9087199c16188430ebd1b5615481dd0daa4c42100c1dd26220a14100407989a6439403c4c918f8a456c38786d298c317647074c458642214a5acc5d916b130e614281a5837a08c40d293ca97832f04610ce9f07a20f1474e4c0d9d2e404c1e4901697eb175c9434235846a2dfa5f9c68122d619845ef4be7839a072c0194b83a8fa29a20d5c1ab29d9227e332889e96934074765903d20fe42140fd93b2967f16d42f08b1508ba0f7c41f8622962b0fbc1f8862295d731c4292935295cf2f745f285ef17c12b7e2d385b51a152b3612b81f9207529de32b8577126d1aa63548be683cb066c56681f903c9274e4e994b1037a29da1f0c3e12849183e02a804f28091836307860c958b022c048843a800b16140024ac1983e2be40ee8a3e9523196c54844759fb23bfc7ea84751fad2ace75b90590786415a537cb8514de0f0475e4aa5915e493a550c5e5154106be0d79107048d2a862f98e6f00fd203e064880e9523179c8614a6f9aa6404a535d503289244c2532ce691e8e0f1c7a146159ede39cc1e18f6c86db18541b64a618d56362252dcc3912b928c650d8a5d1416295c4f18d7d14b108d65428285046928be9ea93b7226127fe7a08f4907823d0a0dbc5e921ce06da4f4c5e91b0a07c485f80c912590a5e2f4801d039a028c14b49e58bd2157c0e5845c8d071a6428086828eb3178485f875903e1275e20c817a935b23dc21d47058e0a44bc89c46778bb219da4c8c68f0d26306a4c5c8f726f5261e1c883950e4d23160d388c492e7070c52b4967a47a17b46e187fc92c744a40bd495b8bba4a72490c50715890456280811481f7028407d428b9dda0a2c1148f6085c30ca409d82e0923f07140e18966922330846064909915e101a481c5dd038a48b247dc137221a0cac3c293a919d24e0435a48df81ee10fa464c33311ed23169db8d830c4522de49b90e68c8f0f9c1c18646912f0064015839d284521c606c80db0c15)))) (q (q (ReplayFast.packedGroup 6 0x1ae42a0835b015708cc31140998dd20264054c6110a9d02660bf8507036e16cc0a983350a3601f461785e109da4d4c2d3805d193e02ac28e851901be02642ab80a9042a082454780c5153502666028c2316da2abc04c81651df902a698c85570b96200440391270e9a1cdc05482159b4229cc6408f1e815311cc8c087fd218e06ec18781d9043209f203ec507036e146428d8153066a01f42f086e902fe169c2d98545046a09bc05483710b6a08542bd857722fa0eec21e421582fe16cc98c805d04de0feca0482151462372444f93c486e316cc2da86e901ea52ac59f807b1a760dc211ac17f0bc21ba42d3851b0b66146403e85b50c46327c9e98235017652b403f807b013a11741b8ce77008a365c79f42358b66054c19a817f0b4e01f41b8809d0b6a0e6499b8234873305fc04e86e90bc2188c28d85190c1609e42d985450b6a0e643f788a317350e662f08bb486e3146c28c817f02a60cd42d3807d0b6616d46d481bb168645f487385270776299203ec153066a05fc9a985e10cb61ba43088519092a150430f807d061a150a19ac51b0a3214742f08717066a169c64f43358a32147438b801502fe178432d86e901be24b420282750a82188a0a9c1b702fe4d4c28385e10cb600a40478019004e00ac04580c30b66146c2da807b02a60054439803f0a860e642d38dc31c5a4e445a7891c82a705fc9a985b30a3616d40a980191b5200a42d381cf013a25644b2892512ba143448241538186023c27c808b003200a40e78153126a24944ae888b1166228214dc5d710f106de14d80d1019a030c00c80290bda05fc2f0865b0dd216cc28d81b70c46169c2a08335080a073c04e41b78b4e16cc2f6851b003200a40bf8335013a4a3c11793f706e200540138029036e3cf219ac95912ca17bc4ae429b8bda0cd405485b30b6a146428e8717053617842d3805d0906147c25e93d110360d94997451f9f9616147ef44838b4e05fc1fd429b8bda0a6c2d982f706e30dc417d43fb84d61d621b8c5a70b6a17843748563026e39dc20e8b3f02a10a6e617833483270fc45cf40a98b6a02a428e85190e2d02a60bf809d07e202a40c985a70c3e15ec8be93d10f5208bc0bf809d0cfa4d4c2e694eb290a0bea0c9c5a702fe02748be93d106e20a8c14d83f10c3e15eca758b4f0ff60fec0c980d502a2461c4d243fb8a32037a1b8c51f0a42102219ac5ed02fe4d4c2f086e90c4608342d384830a820fec03e835706e202749f5833504c3147432d85e10b6a1ba4311820d090605fc9a9854100fa169c1ab85fb013a15ec58a85df27d6170c13e94eb21ea09842fb918717f21fea2fbce331e91177e5a185410a0e0c3c4378349064e53ac0ac88391b723f7458089a480fb1784311865b0c9617dc0088b3f032a01f420286fc86e317b42f0820d0dd216cc311848307f6169c2a0817f06ae4c642ef81bb27d6190c19ac52106e20cd436385c28c8721e463245df8bc21ba42f686230b4e0fec2a08357041a05fc2d980ab09da01746db8c6508e617bc6028c2314b22abc0b28099037a3bd2239ca5d184e2ac49e281651d310fee37485ed0bc2188c2a08db70bda178437485b30b4e0fec117805d05ee188c2a08483041a16d40bf865b15ce14742e184050bf611cc05585ed1f96161482d8f0f0bbe356c05d81f9067917ee1bd917d1055177e5808f0f02fa356a1fdc5ed0bc21ba43118541090608340bf865b07f61474202c015012e1c6449643fb8bda178437485b50c461504241820d02fe4d4c32d83fb08e6101452a8e77167d11ce13b8819012d1016055830d0d7601f404b43fb8bda178410686e90c46120c23943718a42244c2e1417f8a061224418817e8487426c87e417fa582122428185e10cb61ba412185a707f622b435d88630c9a192c327803d0d420dc40bf43fba582169c24486e90a0600540bf85e107f60e4423080a5003e0b6c99143fb8dd2122496085e105b60fea121c2430af6008a121c5df0a06090c20245df8a06178432d86e90d7600f420245cd88222c843fd9187177d156659b8be1150a28a42a5c55718c114b624193ee8a4f16d456a82348a2321e446d437b905643741bd845c8a1b17bc33285d70afa45e418b8b5088e7147406f443d969e018a11ac2351451018e5de8a850132178421e8062846b017c11a8bbc88db2cdca2c8bc6887b006c0178b43214d108633d93f4880b12242f1857b0b4e4dec0268ca687e727dc5148b8114f90f66a2989cf038a27c21d5d2d514a606f455543939aea35a216ec91f05b905fe2f1843b02fe0e460789406871f141c6b5436b83761be21abc65b0a95067670c8685061e0674413435192261b3447b434b92261b742f1862311923882194c1dd1f950c96281920a862b23447674313862e1e0a180c3cf07a2404486e901485bb25e40de896c855f140c248429193c629645058d7527c90a365ff828b151d0a2600a8e6684c30bb43dd424f8a5a098200bc027005a005a119c469277508c6216839683b72464268890e834b0aa449d913a82fb16ec30f817c833308a429341458e6605120bec57b1c9d040636d866b257a202c28940e7846220443b240ad9be646b43fc40959226037a01fc01100fa47fc080403d8d461a6420585e9043a02b4954803d039608dc2bd823b0d1642d4278843f25be0f9c88c83ef080a) (ReplayFast.packedGroup 6 0x350a080c613226209b4080451985524db418d8e5f03f2210a286c38922dd138e2eb869118da432a260c8dd0ee1044609b81ab0222195a15ac2a9056912be2a88902894f113420385b3131216e4227844089074cac201444d931e120c4c4844d094d02569ef86cd0129129e3de85d51319120e4c7803f06ed11ce00a85050a7911562a88afb0386234a228c441080e113e1c480c183860af4a6280c10ef511064d0898508820b2c18f8406888316cc220444d8386101a220c9a3080e11044d28401007e49a44ce4441a4d2267401f82cb0baa154c0e1917488371fac0e1922e880f25a434a82ab227a101c20d896c887b16e40b0441f838a177443c441b8baa25ba203c03f080d105e1c292d6880f16cc4b8926912d510160dd809c87fb16f489d40178036005a0d7d0f5035d0fee1f08dac87db14041fe4303a3b21a5c9d785af23090a660ec8bb683cf079c181414f8cf6053a13dc27b05310e6626c8cf886f70ef45ed437389360594346933f1de508ae114822b261505860b08a0f07320dec5154161866645544f5839914560dcc0b080930b664254165895b13a90e665dc833286f7345c4fe43738376017c81a8a27066617541b443718b6607421b4c5b305950cd601f82ca866728a41998a2b066a1002199ca2906660b2c19ac03f14450cce514865f00be289c2ea927e807b1a7c01e415d83760572177c039082e2b3216dcbe524d22f4a16ac2cb007e2b642d9926915c10b2e5988ad30596345c5bc42cb85aa0b2c8c087730efe455416a8ad315b6289462285ad17a90b2e1658ad305b62b6c19081bb032e081c3fe918b0f150b6e0dd82ef144a16b40de8a81053e42540cb80431c190b56569927117b10b2e5468a80858717bc8f742c1a72a2c0a130c26121c2169c2d9805d160619a452481dd05520c3c15ac2c31f421e02137c57b08364252130c5a704c216d43308b730b222b62130c5b516e62f3212fd4bb1541096e1998716841308248758b5912ce1dca11ac7d31b324fb210cc7b700fe509446f421583060dcc2dc8b5a8307060c9f191ec83072d6c2d9821516b64f8c10a8b5b0d0a207c5aa81831e6508562d68b2f16aa280c50e8b56836f070c14294e30ea9060e0e18a0282ff456425740a99832070c51f4063838625c201fc17f0cb6178401f88ad0dd20b6c41d80150a5900fe0bf85b500c600fc0c1809d037602a45b98be2815322ac5b98b34807f00fc8f6806280fb1a2c496403f80fa060c0bf8063007e169c2da869101520b041d184d50fc902a6314865f0cc2300ca35887f16d5018e2d9817f0b6a169c02e8063015206dc10a8be116260e14611849b1ce108562eb82151bc60e141f68a290c022b8210ac21515822be48638fa10fed06de05480630b66169c02e85b5036e28a451f8a59070a08520dbc0a90b66018c2d3803f0b6a01f40bf81b6842b0fb4a098d4b17e906de1d181b717c20e1490389cd09ae01ac96141b78bae01742be8de30c5d061e2f78b2d108a4812054c17f0b662fbc24d85a700ba018c60285ef0aae28cc332932501522bb40ee82a90de102a62d9817f007e16d45de8bef074601f490389ab09ae02a2031c5b300fa05fc03180c5181102a60f58b4480c702a4103806303060e142d98c2710ba2dc2031c5b30b6a01f40bf85e10dd22f942a38549092a184430f86b909fa24b432286fd00c502a62d985a700ba00fc2da80a9030701f4062c1830f5102a66278c2717ca155c2eb838507da173c40088050f8e1c7c85783c5083d00fe03e80a9007e187c2a3403f836e16d42d38d0b0b66031403e817f0bc2196c3748623041a0dec4158577006200bc00f84a3014e00fc0c38c9b21ce054426082b50cad061e2a486b91a1600fc866818726a23a8a0c3d0cd030e3cf20dbc07d0305061e17c82c9256502a603e817f015211043a481870c2211449b58443215102a603e80a9030718442a3410b8b4e02cca0493b6815302a42d985a7021616d403e817f0f3e187c10a818320ce32245b781b71b0a217c2bd88dc836f41b483590530b8a308c27182191f75060e10a8057018a187c0db879f0216169c2d9807d02fe3fcc7fc8ffb01122dbc0c1825b03fe07f491c8fc71f9a1bbc8c18d851fd23f4436284a68433467c26541b7836e3a3a085c07d042a086405486110c3e061c08581b781d23f5a0c3c187089a11548524187a146113c856410b821605fc04e8219015208d410a807d036e15ec308861f1fde00ec0c381831ff108d6041808912863c6a0c3c13f04be08d4132906c8307060c0c38f9d233e3e3211ac057027e1d0c12f870911ba01ba085c17f013a15dc06283690b4e196c7e690f51fbe0b2c16a865702163d0a10cc17f080e269c7a14215818a3a3a0dbc5b3018a16d403e817f0a8e1e7c30f81b7013a15ec10c82351db63b7c26a8214846b3fcc10a8b011fee132c1e787a31eed086626c8ff6836f06dc10c8edb1dbe135c64442199fe632240358b6e836f268c4d581b712e20e1476d906703fe424c2bd9024842b266c4d083ed133106de6c989cc82a70e148b740c58b6a17842d380c501760fbc1f89433193d0316054861100fa1ba459f86450bc2169c2da837b0ca2130a054c07d0a8d02662bd838117cd01f60a986e90a36169c03e8c2f018a026405482608133054c03e8c2f0b4e0264062c5e10dd2)) (q (ReplayFast.packedGroup 6 0x16d49ef83bb0062007c2f0844b0aba11740e780150d2e14f4366802f01262b7c070c16b1bb61412049c173012a169c2f086cd12264f7c36e85b511ee024c22583bb1a1600c400f855d086e117405081ce812716cc0b980950b4e038405080930316064c02e89e314b2282c2ab8208831705cc04a80e101e216cc2da855b023a33aa049c6cd02e6169c2d9809501c203c448986dd0bc223dc31185ed014216d402180930316064c2ad87f923d9064e32d8173012a038436e809f0d2e206467f851d0856064c1c087268327244c0b985a70dba178436688f7012a038407886230cb616cc9ef88190a3a064c33a86970b6a0284108809f27ea08cc8e38dc7122a38f40dd925d27561fe20c9ccc117964eda0c5c1db0cea1b740c58aa314e60dcc2738a9b1be625f20c5c9130d9a23dc0de818b042a133c8b78383169d062e4b193ca8243354c51f40e182e6244c36688f70bc24f7c0c985b302e6244c36688f7031603849ef85b50d2e196c1c183950af615d49d68121033a090c1458f8114c90a2e33a86dd04220a2a121ca73150650fa0c5c0e102e6244c36688f727be1b7433a86970cb6062c7c087170c264fc4289949909fa090c21b83950af615d44c3853b26520b3c7d6418b82e6244c36688f727be1b742da86750d2e196c0c583950af615d414493ad0422048414582ff1e91076e2ac805c833b1c5c14440e182e6244c36688f70bc24f7c0708193a9a610dc0c587172135038632d817312261b3447b840b012a03849ef86750d2e0e542ba8987275a38048ee81211e863d1c22284770f7e48841d38f448317178448986750d2e196ca69843f086e1ae4457909b1fc209320b9c1731bbe022c9ef86dd03160cac88686110c2614241ad418b9bbe16d433a818b032647c477088e283271b7433a8ddf0316064c4798d8f033a249a0c9c6751bbe062c2d3819311fa2d9446141938cea377c0c586dd0b6a064c9f1819d042906be00a940483271b741b9418b8b661b7449a837311d105ce6ef85b5032616cc2d3818b02e6251449a8925095624620c9c5b306a6005449c827f018600642da808b0bc200a4a0288a927be125c01580270dba19d42d386131c5a144c1878193123223c40ed90a08317238c4ae840510f105ce467809d037649fc3308510827b1a7489e873505560af450581bd14e5048e34b865b275a19d439380330cae069c9fa82eb096e22f208dc56b1161043e5d68e7e8037006c2d985ad023623b41798407021e455408e81230d0604f44f88a3907fa4d5c26b8a43261a058209ec3890879048e2dc88ed03a20bcc20391550cb2058426b83890bc633947a989f107fa28e42808cad06920eac50283211ee9046e47682f3023a101c08d8f7d09ae10f208dc8ed05e6043c8aa866d023a19641c183e1052a16b408d817305e6101c091813c82e7062c4528d6b1036204c89185f6827b28e44f68fe70552276496b80150bd6134c1928a368247126c42e8e7113cd046e47682f307c2101c08e80d4821f23b41798407023a16cc2dc8161072e287c881401b8b5a006a052c397073a013c3c9401b8b7219b447682f322aa006c1f481f321ea07d4883801d005a00c46c480c901b203748c2813d0776132426584990942141c05281af05160354253868d12e9029605280a7002a05ca00dc66d11da0bcc8aa86590b9612e408e8475052a0cfc00d857902364e2c264810f0bbd046e026928b22aa23b4179866d023a0a5432c8655094a1734091830b014a1e6c0638911027a046a091c8ed05e6047414a86e70246173c919835a8b9f23b4179811d09965184488811b81aa110200dc33f22aa23b4179866d023a11d4093801b27161264250811b0996035428384a70d1a173a08dc12701e223b437382f322aa32bc6d4829f0b66187c71b8b4f0596046ca41401b81e2006c14f80a4867f23b4179811d08ea0cfc5e285b306e117de252939886e30a7c0e8433f91da0bcc336811d08ea049c19f84cb098619541b8433f91da19b42bc915505e604744ab86010af60cfc5a188130bed0cfe373866d0aee23b4179915512ae196400a8939049a0d6c5f38273032a396419f460191da0bcc8aa893710264b842fb45798af217940e845f781aa17dc22043718cb219b4373915511da0bcc08e82950bbe1294919835b06160dc22efca77271517362bd880288eb52aca1287b729762ddc23a89ff088111d623a81f91e6d12e647682f3023a04a433685cd0972455447682f3052a19642ef813d01b617eea7483ba8bbf0a5432c802d005e043c32b85b30ac9173606a88ed05e645542e582950b9a19b432c85de8bef3d046128f488bbf342c2ef809329d220ac5ff843712fd177e25390eb0ef61c74a7493d11a6205e40b285cf936207744c045cd8cda23b4179881b06de034423285cd01fa2f122e6cd8900a61eca2e5c8ed05e6047479c412980fe461406581288ae7070c2ed838b0ae50b1e15486690efe1bdc96882c70b1a126409291708b8717cc3f182508b232e545e183cf0792410a2bec57d2156427c1e18eea8afb15f484c83c91db115f61e083cf1dc5151600d801f080613d22a1c4a906b5150687582148a5b180c06f851304da188a093c12717ee07fc0fe8f4a8a4f3e9476545219c9e2c840b0447588ea3f6a097cad7025d031628d80c48a3f07e474d451d8866) (q (ReplayFast.packedGroup 6 0x1f9c14c8e7e805f27344d585d70c5e26ac1c58385138a16d44d14017807e2714031803f138a005c4d58d8d1399005e226801712fa27342ec91f6802f140c00b800d132e0c2c2f5811d005e1a647028357006500be0068997002e26d40b2802f06ae37f4019c9c500c6333a017d2831991005e22689cd007e27142a985d5037653d2009c6950556243431c90cf0ee615a48c0400d8682002e17d87d8800300040058089010e32f2005c295001a24fc00986850016207a009c4d10529003614a800b103e45ac16f895e80171e241824001852a000400588d90b4e254494282d9010a021c3c4830711a9002e14a866102ee1a02000c001052a0b641a0822f001300fc07040018002207c3c4832680030a5416c8341045e1a04342866111b20b7c000867d0159000614a82d9068208bc340866111b219f4057800d017202d405b8085010e00cc00081b9002600248cd800b1f5e3ecc16982fb075e3e1c09f843880170a5416c8341045e00bc353801680130a5416c8341045e1a0433082bf0112021c005919f005e1a9c00b91191f260024817400b852a0b641a0822f057e002c05b80850112020c0438ef71f6a3ea4214911908ae07a47d88fb31f6e1f5c3a94013852a0b641a0822f0d02198446c8675010a022404380d901ba0cc430481ed111202047da4001852a0b641a0822f0cea4aa4000801301b20cc44444013a33e4aa410d8fe1005a4f9c1754001a55200cc14a82d9068208bc340866111b20afc009821729de000488c91f323f1000610e800b000202dc04280890b823e9c7d5823903d23ef43a581f90391004e14a82d9068208bc340866111b20afc05780b9016a02dc042808901ba0cc413486090b0e02047d38fbd1f5600240fc8f89002612f47df4033852a0b641a0822f0d02198446c8675006601340d492a927d6473c85a868b0476036406e88890b82020688c920123f1013636e804c802f467c00b8c34809b0a54340866111b21a5c04280890106021c303802f1a3a3bdc7da824522fa4c8a017c29505b20d0411786810cc2236430386750d2e0224043919f0fa2044ca1e802f094a44641da8dbf0b2500ce14a82d9068208bc340866111b219d4355809b239e0634358829505b20d0411786810cc2236433a8697010202140448083010e3bdc7da804d085600cc48442df852a0b641a0822f0b6e205c46b8db723420abc8e982fe85b30a540bb833f05b20e541a442d9852a0d4c0bb82d90ad60b7c8b5832b12bd0d4e19f829506a60e041cac29502ee45ac19f82d912a20caea7f832a8703070c0e2829502ee45ac16c888d063221a219fc177067e0a521a9c56b02ee0d2645a86630d020a5219fc5a70657497c46c4327a25a2352192c5a7072105de40f873b02ed0c1689688e085bf3e2c6818bf085b3021404382d905be23d401f88f9038621d216fd26905290b668d288c0852b021404481770e721f3c91e8b67052a44b44664295852a05dc8c5873c852b0b7c14a922b11d50a5691585b7042a0a5436d866b24560b6446088a700f20c1216fc2d9010a021c16f88e111fe31a418342df85be1a3c0428083225a0c9446a85d5110d0c9614a8089010e05dc39f871b233a16a446c42df852a022404382de860b537442a42ff810a021c7cc42f38e360e8216fc78d0e3646742d688d8852b0214041829485b30214041801b052b239c63a912c851b12440dd86271806176c916428b85da23ea121c17114662e1c9648a8e846f1fe47014209864e21820edc5010e0102f6197829f0bca02f20d6c5e323d1064e0d68248824700542f293df0245062e95c825082e708dc9ec4033a6a61d242318032824f0ac433d8015012a0c14150825c80670ac41598033076e0b642b041238e2e0942090c8ab1675042e26e888e81c3024c9ef86750316011499080e101f31494442893c81c3024c0228173012a038407c80f3021618448868e44821715ec14440e181261b7434b8473012601142bd809d0706178436e86970cb6038431185b30aea4eb408581230ab60f846bc81208247024c7224121824e0482070c09302e64f7c36684091c8901160c5809301c22bac0ed937302e616cc02286cd0aee048c02680471a7d038602289130b4e073c0c9818b0126178436e86970cb60cac40c8cff01c2188c2bb8233029e1412070c6970dba0cac40c8cff02e6024c02286cd27be1c5c9f78b4301c1076e2ae939a808b16d40b980930316244c2d381cf0326178422e85b3008a0cac36e867517960c149ef855d0806027404a86cd0d2e206467f81db127a14120edc81900ba04dc09c92331f96076c311833d0e2e03c42088dd083b717b4309824903b63f0c5908dd10be61042022c6dd0cea2f2c18293df0bc211742ae84030ca616cc04e89130b4e073c9b982e905d64fd42f6861302720c640ed8797169e01142f9828c839f07c46608bca8327064c30893728327062c33a86cd032605ac09c91c7127a13b20c9c173031616d40c9809501f203dc33a81cf026e04e491986110dba1a5c32d84fd096e195c58085771c9e05820e7c5b50126062c33a865b0d2e064c5528ddb137a169c2b185b50b660d940c58173012616d40c985e10cb64d5422e921917ce06ec24c82bd0ef61cd439084ad0d3a2a2498c41938dba19d434b865b0caa194c308851305be13220c5c6dd0b4e) (ReplayFast.packedGroup 6 0x2d22087c5b50b4e27940f988150aba16cc04182f701ba010c04e817302223f2c328805d0bd2043c0d78623122e073c0ee8d5d15c1073e6ae8160835f1aac36e861d09ca393c28389f71436397452e410f8b6a169c4f281f3102a15742d9808305ee0374021809d02e604447e5805d1582043c36e861d047e393c1038a59146629742f784e282e7347c79e41118c26418c290410f902a00fc06e864b0bd2196c31182410a0a1aea06ec5e913ca06ba04bc2210169020e01f85e90cb622a418586eb0106076c06e810f022208242828096822317a414f817321be04446a4410f8bd20a7c0b990df0106043c14e80a123e642542bd8436821f076c45480dd0412438206ec5e9053e05cc86f85ed03b616d408885a70b66020c375830b007e196c06e80cb08ce0cfc01e82970d7601ec13789e5039e42d40cb81bb05b60bb43fc8dbd021d0b6ea258b21061e11b43c182da867f24b485a8339803a029c0c541738b6a0a7c185803f0bd20ce44f28173101e0cfc065821b125905ce19c89e5053e1bac18585e90cb600f4832909502e6093219fc5b5053e0c2c01f85e9092e4384192c0f323a9076e870832504e6473c0ed918f06722794192803f0b6a0c2c2f4865b212a11743259065101e086a19cc57b276a4252198c043212909d613a92570c150c96088829f061617a40cb824d064a49b48c490e0864b17a414f865b0616093401e906521be076e08885a710e2133487040838b6a1bac2f4865b06161a6435d808302220a7c0ed838d09f20ce419241db8dd617a432d830b0d321aec870827b01060cc2087c11d021d0446375833f0faa0cfc32d81db115200249fe8697053e0cb42da8673066216cc0cb838d1a6a0be40e681cb0aee010c5a6811102a10cfe454865d007e196c9fe829f061617a4282829d0142062c34590e086730a7c6ce819686631a2c8e78e78865f49ec101423ba7be196400a8da504750cae29787cd28a90c9e61b8aa301ce0852087c10f02c10c1e05d94ad10290c1634b931486030cb4302880c85ff140c01e8356851b0bfc0ea828d060a0c048b5868509aa2efc8ab8be2860b0bfc01f868509aa0b2a146c5af06020bfc01f86810cc21a148b58c4118962dac2ea898306021a04330916b05fe00fc62086290c4a216c05a828d12424b02180c2ff007e1a1458d84d508010bfe17f86850d0219848b5867d206616bc4b042ff8d0a1a0433080e105fe135420085af185230c491f8a4485ff1344342426799d21894318923682af196c0ab40018002099a003c001000d058e000816285bf0004658400f8002003a16cc0010d7d0aee0009176852b46640f842858716070c2ed85730c6a18dc2b891f50ffd08c60de93e4844316f415d40bf988e30b42748b6280cf159c11881d10b5a4bcc0338a3b0462019c4ec85dd1a221fcc39a91811401019e03386bd003608c49fb91c506aa02dc05f836d0db619ac30c852d01ea2f0205fc0670462006c1aa86bd016e02fc1de86db08960eec018801f145e0fac80482991d4102fe033801b04621af405b83bd0db619ac2b385ad0c32187c0e893f706aa471429680f101ea30842258d0b086e4b2c110406784624bcc03380bf0bba06de9658d10817f02fc35e8231036e4bcc28680b6836f1af405b87ad05e225d426e80c5152502fe35e823113b24bcc2b381d100ce154405b85ad14d6298c57f8669017e07743fb858d07924022097c6db0cd61a5c32c812e80cf16b400d82310d7a02dc2b38b8f152e07140e88a3b036e0a14033901706023032134d4b90ec5091619790e08463088c1188659048a005428e42458d7a088c1b180b7071209140608a36848b1af405b8389099e3fc2118c6bd044609a412280db016e159c118829507123d0214ac5e5134e487ca6986b906da22dc12842318d7a088c1348245018e16b405b83bd0db61a5c2b3844b002a33f411890ff1a1a52b453242698ace022c0488941125e1ae458c84f0848b088c2b393df04771b6c11d87170bca1b6c33586970cb20324302852d226209cc00a9065049908ee38b85e511ee037c07d8623014251b4284804729b508e69ef8697197617ec86c4223818a1a5c00a850519f908865f68d1104420e1c5f542219a5e344460e4217803635120f6c4d725ad02de05a80b703da10042dc8c23183248fc51f420f8df6495451f41ed8b6a2ee45e3418d8bb20aac44840b7831a07245a580b7022507a60e18a1083930aac0dcd2690e55063601f85b5067105de0e8849081734a7c24240b78386280205ac0b50172309a05ac0b5183649a405b4113a4d20af44959234817f077457f81c329c902e62d980b5183502de01f8c12816b02d452085b9089e2f2205acc2724d224ac31586810d3602be648881e815b02b411182291b5d02b66b182211ac9026e69c8a990446403a044c2d31c49021e0c5845e810b070c62140838a02083a040cc291486077457e4063854602fa026c45b1ca900ce62385b7185900be6718c590282331a006c9cd001a25f42ec86910d3a1cd46be400d805e005c4e68691001a265c18585eb006606ec15e877b0e6a1c8434e85d5138a196c01e85b50dd61aec3fc8501227226d2019c9cd0d2200cc4e285d50d3a1cd403182bc806700344cb830b005e047400b803d0dd633fc2da8197212a169c22087f9154210c421984071b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f400480810ce60b1401393df0c220112013c07d0b6a01f404082c5013a009c339865b27be01dc2f3867d0dc21a5c0668b41086e10d432e80450c26026404f8a6106b60a9c17c86cf01fe02f440a80cf8376497204cc0270ce601f432d93df00ee02042f380cd086a10dc5a082c5013a19f437086970b4e19740228613013e29841ad82f90d9e02f404c867f103e456c06780ff24b6205207fc65b0ca215743cb85932981033e32d86550ca60c1440a40cd80fa0204162809d004e0e0c05e85a701322adc33f40bd937a19f48f893311506176468a409d8dc2140c245851b08f90266331866116e62b72040c07d007e01f401385a7001216d44de8d25151247b203ec09d010201f404e80990ad6284c2b5811b0cfe029640f915b245101f604e807d01030a3418c881f22b649a497682bc80fb02042488027013a026403e856b058a1af41de80b70d2619cc9ef865d008a26dc2f680a1014a00f443340a58cfa1e542688a9f185608542a58a428103009c04e8301013201f40fa82c50ad6473c0e8893721ce1974249829d231e141487093fd0d9e35640408cd0813b2c6c03e40998b5e01f204bd2e1014901f6642807d012e171c16285fd1a5219c424887c1239e0c2c2f2829f231e252405e409780fa321416285fd0ce21b84303804480fb53fc64240778d2e0b949914059835a1242022c6e10a26145c39740278a4a011402c88bd0ad6009c2db849103764bf458392db10424c1202cc6e10a021c04171863f0c760fb427b84fb0e5e452c14e4045804e1b040bb403da32a254a013c65b0dc21a1ca4c80590a4a2214360809d1c2a06ac689400b804e020c005857b007e00f4022822e807b009c01f80830b4e16cc005803d01fe01740dd90f505ee3f2c0888ac315da0a6c58940278b66020c00581bb0b4e009c87a82f7045e3f2c02e8111162e2b44a0d8ac2804f020c2d9803d0016072c0e681bb0b4e009c03b83e700fa01743d780990ef21cd48ad871b0d3a1e7406680971812175c6274097819e2fd404b8b86819f4f345d740cd96da2dc45fa8b44813346045b68b71168a2fd42eb82f280fb06ec8e58092804f009c01580cd019e0a5419d807d021e0a9c210407d80ba23a44b2895d012e241203bc03f010616cc01e800b037616d42d38077054e0acc04c83a3021e01f46048be52066105a03ec05d056e1de4386807d15ce17bc6028c3722f6054a087cf07012501f633285890aae2ebca0d8b6c80ef169c01e800b0af6072c00a89e90aee07342da85b3010617a432d853b08421a7c8b4807d162a01da03ed3c700f9024e14689a8807b024c00581bb021e00f42bd85770396073432d8015022e0a9c29d808b0122390449c41179e0e0a3207fc57b0089024e2d9800b021e00f42bd8577039607340dd85b5007e196c0498b3701fe01145b840ff842a23a435e93ad0a76045c15384cf04422d42049c5a70b6601740878083001615ec0dd85b5007e46043bc87730e1a42f40498b7f175e286c5ce855709ce265c09986650bde4b7448685890a0e03fa099c03f008a2eca04bc6650585024e2d9800b037646048ad879d0556043c01e8577039607342da803f0cb6024c9d68117279a40cc04b410f8b66020c00581bb0b6a169c01f865b21ea0bdc7e5822f00ba0444568801515860aac3bb8d971b4a043c560411183ba0aa450d94111415043e087832926620882087d3a10441037615094788017002c0a8802d0bd2169c06e810f179604440b9883f002a21cc0da94bf0106157c01485b50b6600fc20e8f490ff205f4099819c82fb246c75d815882e7094412386ad0d72084c311924108750446087811082a3043c00a91ae821f002c051808b02a220543cb85b5021e169c2b14151802a002c2198575021e022c4c380830b6a010c2d980dd007a169c2f48cff0c3a08fc6c284210d1632540c8802d083a05444cf410f801600f432d810f002a4192087c5b301ba020c1178d97066e16d4021800b007a169c2f4865b021e441c30e824110661aec21582f720e241cc6ea906f0fea3b0a087c5a70bd2043c6c2823f15dd043e2d980dd010608bc6cb85a700ba0cdc01f85b5043a08bc087903326624e949d081872139043e768872320c24104848805702c229744fb8a1b1492095c074846f158e143c15d40dd81ba1b74005803d0b6a169c2f4865b002a19cc9ef8239021e2ce405090650a59043e2f4801516724f7c36e8289033a184c3e540dd801600fc04940cb8a5629d2012c6dd1c42096c311400b8b6a00942d98083001604dc06583651029032e0129409007e038400a80dd0b4e17a48d793b50195037604185a70b66009430e823f1b0a002ca0480dd102a194c34582e881bb00942f4861d0d5a0944a0494a70d3e196c2ba804f153a1e9c29d40cb87222a72012c5b301060bdc2f4803f0b4e16d406580dd004a52bc0218288819736142cd81f5220e08fc9f440258b6a00fc04e85b30b4e03740658fcb0582043c1c180250dba112c1f981118c3e0a22087cfcb00ba07740be8ae115da11c42934025813a00fc2d985a7058216d4041816113ee286c9818a5d0636133c01240cb81ba16d42d3804f153a4ed4a4d80cb1c9e206c7d6816081bb169c2d9809d00ba16d40418567043a279440a81f30aba0bdc7e580dd008605cc088810f1a160cf459083150db2) (ReplayFast.packedGroup 6 0x4e61e8805f0272054c3df924b02e604fc9848177199605246764177945a37d20b9c3d100be00f431d863f098e130c0b98dcf19ae51cc0828d3d0076047c6b44173807a1a9c359865905f60be4168835a827300f41e886a70d5e188c31d86590c7e37a468781731c0e130c17c8089057e04e46738da71a7a0bbc6c041739c0e0524673416d98ba31dca5e8161829231620a9c535088e196c23d8479077a0f441e5840b28bd054604c92fd03c6024c8ae81a0827704ec0a88c6703fa357a0a8c1ff0d1104ee01e8c731aca07ec6c540f5807a196c35986af034e03d2056c03d015a32a464e821f1949047e0ff93dc822300f46b280e90cb24ce40378d5f027e05046b482f905a633c2087c03d18e60f3c6eb410799a2079477640ff80be1354a3440e381c637b2069cc7f1906319c0698c6a81c700f46eb8dd91aca034c6c5407b807a03a40718ca8808301ec63f804118cd03d612e81d0814b196c1e987b480ab015401e865b0d661abc0e8885914e20e7c217818a80f700ec01c8d70807b03d403d863d020e043c052803d01ea03fc09d813700f61ac432d86a70cb20ee41da84bd00be0a7c2a481d10c3e10243fc8d7f110221ac9ed82991b45043e01e80ff026e01ec35886a70cb2043c1da84bd295615243fc8c8e821f03d403d863d020f184c8fc40ff81ea00f4052807b0c761904173834d0cf103d603d863f0b4253c401e80a50cb60b4c07a83711ad103d601e82d301ea04fc052865b0cb203fc14f82371aea040e0ea87c081ff16bc03d40f5807a0764052827f0cb61964081813701ea03fa081c07b0b4218fca7840ff801a101c3ab828c81eb0a7c16e40cd8cb619640e88392807b029403d865b0cb2041c15181d1058a19742d7861f00be525c69b8d7509aa0eac32d86591aea1a3c32d803d019902be6cb856b1d150296052810710ee196417b865b03a235a46ba89d307b202649c383ab063637c2052c8770c76190432c80a504da09ac9fa40a5820e0d549fb8f8118c6041c93b8cab0c7e01ec09b82fd00be196c0e8827f0cb234dc6a88d7513a60f4404c92a70755021632d88b119e625da03dc08501ea01ec08386b10cb618ec32c863f0c3e20fc30985bb03a20f6c264810319ae052c0b782fb26f61f0402e8d751ea1023e6ba8cce810b021465581070cb6196415181d1014a009c32e8d75011e296c6b140a58cb2196c08381d101fe041c32d81d11a6e041c04280a50cb60eac04282bf00f6318c0878fcb05c202ba087c1070cb60b7426c82bf00f618ec320834d05d604ec6d180af820e196c16e84d90cbe1f041a081fb015e4e443b0818904c6232c3a792cf108e0c8a057c1fb0072099481d875323b64ac438486b10cb61964357861f0b762b141de8409075a1bd41d98e34814b196432d81d105f235a46ba83d912520b72042c65b020e02bc0e88085058a0a8c32e8659014a03fe6ba8d36814b15ac996865b014a1a02057c08500f6041c13f861f015d014e02987b481d731ac6418585192502be32d865903a20bdca618fcb1bfe35a46ba83d9007207ec4e98f83013203ac72f83aa810b01ec08386b10cb6190431f916505d20744176826d27ee4714952927706aa1ad440d898b0cb619642488d7518a23534121407b820e0214135863b0c7e42cc07a801d005201ec88d81f5054a04dc3c2948d041102166c1826b020e196c0fa81f1003a00b404282d3015e047c06a82dd1a6d02be04282d31e01021666b92cd023d017e057805f010a043c07f915516f5043e087805f01fe2cca087c05f010a16cc20082cb02c23be48ad879d279a16b45ef40af810a16b402f8add015e2dec08882cb021e2f7c0b0813385520c6c0e1877680bf02bc02f8665026602140b085b30596070c91f8b7d23de2cd2099c0850b660b2c0b0805f0afe17bca0c8b350386506a02fc08506d2043c5f1805f0baa1b4437d925502c1046e0ee81a4822f0c6c07241118b660212087cbb9010903fe2d68084815f006c042c08501fe02bc19a40ff810a043c07f805f02220a3440f86d3022e17649348a7e822f49a45e74111810a0b543318681103e456c52f93110665043e07f800b059503fe04280af80be15ac057828c810b02145428161037a2cdc43c85d917c102160058be10596175411e8b3680f301e407f801b0ace10041c48099186e45ec52c808522dd03fe03c86e1013219cc2dc8a59050a30143608c2306e62db203cc56701fe01e42dc84010712030408784cf148d043e1c492d71ee6489a07fc07901fe1a6c2b38099175e2c4c36e913b19221dcc3ce8345061e171c3ea805d18460204594407981fe1a6c04c86730d7a043c61b8baf19221b743ce87df00f20d14006830f09f6141c29c84cf1be602dca178b6c821f1b6c2b386730b7210041c480c1148e286403c94dd12dd03fe07f810f03862f44a41410f85720aac50440ff8ef21cd437d869d0c5a1a542b681c314110276387862a8133027404c837701c34a4414640d78cfa0adc97e8735266240fa067c09d01c20262066c56b02d902f69ef8024813f2cac5d1409d81ae12440dd809d007e2a2c133409d804e00fc04e8819128102762f28099122619cca1588d70e2e037c10684952861026e06784908133009c11740818aa2155c621407d8b621a6c22a40779a72026c2e88f0a804f009c041807c804f)) (q (ReplayFast.packedGroup 6 0xf9430880298002063c046804b005e003c2d783bd007a1a9c32c86af0c460f74249804d04fa00a404c94f9065a51bca6182f7007603346e78fcb043a2882014c04b007a1a9c3578623091e000422d800f005e0ef431d863f0a621324270802900ae00b46d78dcb1b0e00162298004805b012c01e86a70d5e188c1ee800f005a388c6ee8e491c86366c0fe879880af00bc66e83f71bed00b601e86a70d5e188c02583dd001e0ef41b383a70f564ac465187130f2237b47178dab00764ce2014c00f005e320c6438c6f192603ac2e283f8801f00b402b804b001e124c017863b0d4e18fc19585af03ee00a44d98480805b015c025800f090e123c000802f0d6218ec31f84c903de16bc0f9802d0062493c27a406f8cb619640574057807a1acc357804b0b5e361407a8249001e123c017863b0c7e132435a82d31c060214066400f805e012c1de80010a0e00f432d86b30d4e1abc31185af016617b49db8aef1b0a092400e803100da319c6bd8d651ae6359c6b18d6900ae111412a82d3059e33c46b681850506003c910840b073e20246b8406d8cb61964037402f80960004283803d0cb61acc35386590d5e00bc2d783d70c4617b403680b31b0a319c124806f9aea0264076406d805e00f432086b30d4e1964036835b0842530a036c04b07ae1a9c01e86af0c4616bc1198000805f012c1eb802e80a70bdc6f8402f80960ef4000803d0d4e1abc31194890b5e0f541d8802f1c523794726803b00a635fc09c811f0fea1c44721876f051e08cc87e8dc50faa09d2029c03d1bca012c2d783bd0cb61a9c35781d1118a08745108da2805f012c1ea865b005e00ec02088b719b500be025803d07aa16bca4486a70d5e014c32d806f0e121ca403681d1126e231410e80a521ce00f40178cd519be12ec668406d80da012c1d8803d0d4e1abc31185ed0b5e0004283865b0d661964044823321fa1f5413a82491aea03b69c883aa811301b40298001199e33c40a0824b1aae3462037c04b077a00f432d806f027e05040178cf70efa047c088406d807a1a9c357862300960f542d7948900a6000423283bd0cb61acc32c806d0166361413c8089008209243df860b249602646ba811080db00f40259489077a196c03687bf249603b40378071027e00bc3be813a8113012c01e83d50b5e1a9c3578623000211941de865b0d6619640598d8504f2168c1248e09275e02646ba8d7b0bea35c2036c03d009652241de865b00da074410e80ed014a022402583bd007a37840958ddc814b012c1de803d014903b601d8d46814b375c5108d94811328846cd812b1b3d01b601e9489008204ec03681730112012c1de813b00e21c443b7870923b61ca46828d771b36050412582ef02d24bd45cc8d2d057e36fc70883411a4501b602583bd007a5224020813b00e21c248ed8dd718a636546b88d0104ae288497a814103c201b2044c04b077a00f4a44813b00e21c4c379870923b6196c32c81730256367c6bd8d0904ae288497a82ef028201b410e8c7d1ae9014e25e8000809702240258d5500be318c1e483d100a6122471a40899aaa017c63183cf0cb6012c0448489072e351a044c03d0d4e1abc044404b9aaa017c63183c9000200f431d86a70d5e18fc07684c90096022631187b128f5012e31d8d550cb218fc000805f18c60f2407684c90cb6315c1e780a5072e465c66d80f31fce2a0c0258088814b355402f8c630c7618fc00083c901da132422d83cf007a029466d8cd5085e1fb407e943b0afe041c66740a59aaa017c6318001079203b41e7863b0cb218fc264865b18ae3f9c541804b014a351a076c6590ff212f466e81491bed022601e865b0d661abc86b404b807a1acc357804b2355014e02f865b072e014a000c63b0c7e00042614053869e0f3c1e48e1e80031ac43538549021e0224076815902c21844029810508b2000432d8659106d000602f863b0cb218fc1dd84c70afe168400083cf0ff2052466d400181d2015c32c8e291b46396c01d80011c2e0b4417c82f7027e0d045cc416182b200f432d86b306de2ec49708097199e03fc6aa410f82b2017c076808908d600f432d86b31bca0f240878dd9072e0dbc07e94870912025c07f41059cae00f46f4815900be03b4044865b079e0f247158e3b072e10bc22c80fd2876102c65f8d81027604120acc63b0c7e130c1eb808880a7022402983d70321014e02f80ed0d62196c35386591c0615241e783c9046e37d46fb805302b1041626b819880db03a403640ed8c7618fc263808901da323c01e8c730d6619643578c59020a4d6469e8c5504a2319c1148d2706f6123c02f40ed82c231da044c08901da323a044c0ed007a1a9c35786230c7618fca44816d02ee39340be803d0cb2017c0c883d51bca395c7018e29088e0be4044803b05a2368c0c48e16832318ec31f84c2800f07f40034189831209640fe82de830f00f46c881fd1ba505de01e816d026e03b47c181770bf105f61e68e290f62130a0bbc14919c505ce01e8de118e61fd46ee416d8c7618fc26341538b3216ea09cc03d0f1d03b631d863f01da049426340ed807a054c09c948901da31ca0a9cd0919be04140b68d7902a505b60a48dfe82a700f4358865b0d6619643578d3d26b237fc6bd937b04a20bec0848d74827304e462e816d18b2047401e81490bf1) (q (ReplayFast.packedGroup 6 0xe401b8027016a00fc026828d103e456c980889d1695012600d8039004e02d40248051092206eca45812080930154024405180a62c440284055803600e402982ff092206ec0894053809600dc00d8039051a009c05a868f103e020c6488c0a80a3006c01c8027016a20bc7ee404d952a29b4a2d89d88097006c93480388093006c01c81c91695011e2d98b4a80734c945a8803918320aac89e803d8baa308a01cc083007100ee3328dbb00ba133c2d5805e807300e402e8a9b006e2d4401d8c19001202d433b8c22807700e402e8a9b0bba07148c0820f0ef100e654d8b510b4e107c60c4037806e00e42b58af3004e02d497e916b007a06ec40f81970f12081c01d404183aa124201eca95004e02d432f899125fa45ac93f881f044a1e2401dd113169500e601b801b15f2306451f86cb184500de01b8039003600fc608808315362be401d80b50b6a199c02f84cf15f20aa451f913b25ae06f43bc877b24f21c3439085a7095a0174560863304060f0c2c6403b81062a6c49a86730b4e308c02e8b510aae4f7c02285ed16b100e600d808315362be4a639325260e28fa01bc027016a197c3478083007e16d402f8037055206e201bcaf114c62bdc26d8c5a806b16cc4d7402fa31e0a7c181835c805b53345fe8f8b180d00a664694c90bba2a1a003c2bf045d00060008029005e001c000802d1da600d466786b3000200a401e86af0d4e010c01a82511aaa196c32c8d7500b203fa003c05f1aaa000401c8dff000e37dc1e083df1be9001e00080391bfe03dc01b805f000e11646fa83ef007a373c6b4800108263f2c0fc819b027e196c31d86410d661964357863f22ca1c5467d84c7025a17e46f881950e3209246d9822f043e0e24554403980be35541e283cb1bee001c6fa40379aaa000435886a70cb21fe463c8cd6805f00f435386af09e500b6014803d0d4e1abc311402980021abc3598d41005a196c0e8804714e218fc01e818b02de18ec26380011a821abc359802d0cb607440238a710352059c0a6803d031605bc0778deb09d600a431d864109520bac017402d805200b46a080010c7618fc1ed91e3000200f432d86b30cb21abc2f9811d04a2023a014c001007a1acc3578035168e00a201ad47f000100a6000804300023504014814d029600b401a803d199e33541148eec806b017c000865b0c76196431f8aa90712336c02487b5099100a60168d41000200f432d86b30cb21abca5d87b704a200a4047402f800201d46a0814b007a1acc3538659006e0b142a1402d9a820004016805f005e053426a8ce2805f000435886af29760864248402d805a141c04c8d410bda000435886a70052338c017939107c6153c4df402f9a8200040a580010c7618fca47402d801e000431d863f07b6130a014c001029a0472007cb7300bd001e000865b28c900161e5805e800300f435386af0002012c2d78007000a123c05540058002001c0ca802f009600f4358865b0c761acc35386590d5e18fc014862308b6124c24387190992001416883f705ee1e944858545014e24b4a6d87c11aea3cda002c03d18ee373c31d802f0c7e012c2648007001e0ef402b8e0b000a3f2a014c001000e012c2d78232800f001c00786410cb200a42108052805300f40038dd3001e364412b8c7b01d2061c02583bd0cb60d04149876d249620d40398d6d027e1df466c40078d6600f4353835b006a000429293750c2200b40258029001e00bc1de803d0c82196421094c305ee52246ff8dcf1a423f2c6fb8dfb088609640c08006806b18ec00786410cb200d49fa803d0d661a9c1ad40358d6600f4353835b00dd00b61f38001007a1a9c357862308d217b4007865b0d66196404c932310b247cc09d824914a229646ba85c880530004014802f0c7618fc08640298052012c01d802f07c900a6025803b00520104007813b005a0004046802f077a00f42498487009a184412980350dfa0874a2380e2806b003c09d802f00960ef401e807b007201a46ec8d7300da32ca014c04b005200b400783bd007a196c35992ad03a2536c10e803500a202145108cd08077012c01483dd0d62196c3578055001e04ec1c18029040e012c2d78001007a1a9c35783dd0c4617b4234803b0132068a01cc00f0276012c1de803d1bba366c6bb8cb704ae00e4036c229288d00b6014800f040e012c2d78001007a1ac432d86a70d5e00b41c183dd0c4617b423481a3013200ec09d805590b24ab421d89068077196c32c8a591dba2942016c04b0cb200bc00785af190e0ef400086b10d5e31fc016813b01a6324c2348611034610d46458099081a28ca016c03d0cb61acc95694db00a23162014c001031e1ac432d863f005217b4016803b0002141c01e86b30d5e319c124806c805b00b402a8070810b00f466a4055811a00040258493009a094c24380b1091e063c00783bd007a196c35986590d5e015412e813b014a1ee4056944713b6278c2688de480e31acc02585af00021abc01482330bda063c283803d010a0924038806d1ac901c6000818f014a01c404440a5807232e4667407184ae00f435986af0492003c09d804b2912056c2d783bd0002141c32d865900e21c248ed806d02a20a42044c00f0276012c1de8d911b0e09646af8039043e511a042c6b10cb618fc01dc93709ea45ca016c04b005e) (ReplayFast.packedGroup 6 0x27497e89f0800f001c072c5b5001d001e04e800713e1034e37480d30ba6461a071c505008d027604e856a81af17ac12886ad0611034e14688290e824a5c9738312819f139400b409d851a207c3e2915b013902fe2d986db018a135c00d85ad099e113c05f8a9f172e26e410094dd15f903268778015128208ec11140bf8b6630a205cc67329fa029e9f785a70ce61b74004869901f2526404685b51c4d00ce05c803316c60aac61680a7001a0ae4067877b17f61c74390872d073205ec25984190a7d029e06980bf00be029c5b182ab01922e94623868f0d32315c89e943f187614040aa830b01ad02fe05f813701c60bf425080d281c702fc069813700ba19ec5b180a7188e34c428390eb0ee642f496e8c42817f029c5b18c471612199c19080bf002e038c02e8a5103ba0ad2071cb63014e311c58483210556128495f8b8905f9032607180a78042498405c402181a6008440c80a6809b01348e0930a80d319cc1b9402198862d8c03480170042253c32e82ab02ca032428d893115520c2c03785e518ae141411081bb01b903261558069002e1a4445e876318e22c2402e830f0cd2155c45c878b09361d42034c94f0cba031c9ef86730d2e128429286870ec601a40648dda8043253c32e80c727be19cc34b85af0042005c25085250d0e01a4a5080c9800235ba010c94f0cba16bc02e8557163619cc36e84e10192008428384fd18e22d8c2f6830f055624041038b5d00de0a7428240c98cba0a8c06485d324c20554185829d0142062c10d40218aae2c6c61684e1129e4f7c339869100421b0c69987c70e9a011452885ed26be215c584828b1389038e5b18d17188d035e2f186eb008d0136116817b0e7a1c7489387a1057a08ac1a340338a66174c0698699006613fc5b190eb0ee61dec8ad923d0e3a1e7471893cd02b62e9462f8179009a089c55440d3802e50bc5b140cf85560ae43bd872d0e3a30b4a178175002e056c6b58507073214e2066cef321d6056c3b9870709ed02e68fb8b62816f17ac281804c816b2c4c5b68321189d00e62ca859f007102ce738849b0b3a005a058c0b1016602d410f90210792408a05ad05507922aca059c0b1079e0f0c559821f205102c605980b1043e3adc1e08eb481673a6c10f8eb2815f130405780b31d3608a473040b3816208a473283c11cc502c674e83c11d4102be05783cf0786392c81440af9e320f2481082291e2d02b60a68df881572d3c1f2805e8153164439188ef14de2e141e0851e8003000417240a780023692052c00111c9024e0008238811f00040c9408d800253a2044c0010c19021600081b080f700040a740738002350a038c001117d01be00093fc80db0004946406980020d0a033c00105ad016600090c880af00049774053800209c2028c0011c0101360008dfc809700041bc40498002185a023c0010d7500e60008656806f140400b403590962c2a014c2a906361dda00bc047002e031405a4017808e00fc01c80291832005c37280510b5a30543348a3903ba0aa408b80348053011c01a8029002e00e401b8a3f0dca019c4f680b50dae49aa01bc0290072070c01b804900ba4b2c92a4049889e00f62d7805e806f00d40148017008e1b9403385ad016a1a3c01b926b15e900de02380170dca00a422a8143157100d601480170072011c01b8b930dca2b2401f85ad171a2e3c22a8a108053011c01a803d03aa00a201ec0350b6600e40238a9b0bba013201ac039006e00d45c98053006e17545c84035807200d4025803c806b16cc0238049002e1b9401a80570b5a305457a85db0a322c445f54035808e012401a80579472175451e4035802e011c372803502362ae2024c0b500ce0d8c5f485d7182d00d602380170dca537c18b86651092451428392c1006a01442ed8ae2806b199418b82ab03ba039200bc0390092011c00b8035009200e402380170b72114202ac38900bd00e604c803900aa0a3405a928900962d2c146881f013202d43478c9080ab0a3440f915b006e43ac58e4039808e00fc01c4049a68a0122029c5b3171901462d98af28093012402f85b9009202dc01b8b931a2e2d42026c03f1831012e01f8046809304fc08e84c4808f014405a804d0096011c68b84a6808f014405a804b1a2e0854024804b00a202d468b804700a6017c50081c326c612fa029c5b90091011e68b804680a3012402685b30d7a019c05b8c0b135e28e42738046809b012c02485b3009a19bc57982a90b6628e42d68c150cd207740728311008d013602486e329ba01348ad879d0092019c05a804b1b8202d402593cd1571013689d80b9038627b2025c037009216cc5c68067016a1a3c5c885d503d240d2024c03700922e2c9348b92809300dc0248c11045e0a34026804b016901360678037045e0a3440f8c0f1816175444d821480974a2410a4049809249a45a84049855601248c087351052012c14680390b6a035a025c049009621e401ec03d1831012602480a90097169c02e804b016a1b7461185570ce606340058a9a8097537c18b866510921b248a285ef237d012602485a70132024c94480b4809300e414692890092136c05b4049851a20a43a088270e5a4a2429c8345016a141c28a4039806e001c2b58af2806f012c0268037003600e414680491526207c8ad8a3727960852026c0490036)))) (q (q (ReplayFast.packedGroup 6 0x3618f80d2800f1bac14f88a9000e003405b8489035a43848eb80a10952151a006d0e1010600341cb80610bca0c2c02f829f0dd600443118031032e09342dd8449126e1664873891080630a7c37585e50c4617b40418003040e3b740134011800e0c2c14f85e5092a24b419c868a800f0034003808300060c2c14f86eb0bca0044030839706c2011c28280310c4617b42dd85970942009c432808e8063004400686eb061617940418397000e01841b080470a0a1844a4c90e10c22003404185bb00221bac18585e5072e001c0308361008e141414f8031125a4ef430d84230066015c345403396a65282018c30b053e179419240118bca1bac1858031001a001c041829f0066004484a8859006a140400b86930376000c9188026806b011c34c921e802311fc18586eb0bca1094218806f008e1a649418011002e242c3b34031801a0c2c14f80830dd6179404b8031003e097444193b50e16188a003c30b0106179400383308067188c0a980aa801b009c041800306160a7c37585e500ea121c31185ed001a0a7401a80dc801b020c00186eb053e01d418585e5090e188c32487c90136036c76a846921c2045400b8065258200cc00682f90b86047416887dd227100ce03a809b053e1bac2f284870c46119c2348017240e00f4019409b853e1bac2f28075090e188c2d788a9129a438203ac075231e124c04d88a9049d026e14f830b0bca01d48c78493125a081c2d7808300062ad402e85ef021e0c7c06c40758b5e0c2c14f86eb0bca43840328075286e4ebc19f4075853e1bac032830b0106000c2f685e5109a1de417690eb227601b201ac20706d500ce03a8035006501d607084e11152197426f80751b62003203ac30100de22a414f8245090201d407d8504806b0384041800306160a7c2f2803501b100f624d86930106000c2d7805d0b620c7c03640358a16325a019c5af00b9009e04d803501d6009c68b803c8007000c019402180060082040c003010104860018326801b000c006411f800604f208dc00317050176001805c822f000c6ba411380064982030c00300c104460018cee821f000c632410d800630ea084c00302e1041e001934a820b000c98c41038006249207fc003117503f6001894481ef000c59340f580062bb2077c003151d03b60018b8681d7000c5d740e980062c4a072c00315a103860018a4881b3000c52e40d38006222a066c003154502d60018a7a8147000c558409f80062c0a04ec0031765026e0018b6c8133000c5a24087800629ca036c003158501a600188e880c7000c53440598006282a028c0031465010600189e2807b000c627403b8006286a01cc00313ed00d6001803516da00e400b8165105e3bca01cc0030d3200d4185802726961bac04185e50066011c2808c0524c2491a01ac00316da2abc0168155006607148c087790df63f8c6888389007a0172016c003005a4c645b682ab004e4d2c89e402d807e000c5b68027189e30dc0168b13016a199c274801709421404066402d800630dc01385e7005a2db462782ed0cf604dca17803b002e16d434c84a107fe140402f917b019a50fc187838300c650542d3830702ae507c30a402d80062db4001800d00060aac15c877b0e5a1c7401f8c37193250bc0ba91f70a72005c0ad838f2631009e0018b6d000600d45898027186e00bc0168baf0dc2169c2da805d00be19a42678a5903d6077400b87e1056900d6004802f800600bc00180330a6601e2017c027186d00b60018b6d0ce643aca17876922b6005c0ad879d21da14946508344804f000c5b685b7002e1b7c034400f800600240aa400780860fc4043400381ca02640038003001e009c0e88038804f02748c39292800f000c003809d112a1764533400783aa2a2a001c0990006003c0038027051a207c8ad82bd037600e2013c0990006027401a4007813a4a4a001c02701321794001800f045e123c185829f0059000e00a85e5004e0264001829f06be001c247802d8e4a16bc2f68c9f27220cfc283850319c1001e003825f005a12440cb909500b2122495480a317ae00ba001c0270006010201cc2af19a5000e04e8099000e06ec016848f0006461c04f81c080071ba48b5882524f20164001820504fe06b42f686ec805b06ec374916b104a49e404c80070cfa21640168059000616ec102827f035a17b42ff886d0f0500b68b5881f0fd600b41334027804e45ac40f87750429009e04c802709a208bc14f830b0dd617948b5881d217a0fd400b8699008e140424890e106161bac8c4827b239e13e2013d16b103a42f401c830f22be141c04c8027002e1a642f280150cf61284028808f04e601b2028c4a1053e330c94d4039804e005c34c84a121c219f4268809b07fe034c0288421036600e42b240d38bca1a6400a809b0a02011c4a084a10cf60ac415980d3159e05ac30780a301b21aa4036862104b9034e00a869922d6209c396809b0a0235ac56780470a0e183c051853708d61aa204fc09d10fa034c04f402d813a00b445581c0819721ec06580de804f13448a888270e5a33d2003d269004e001c146881f22b600fc2a04027800e02740708a04800f001c01380e901d6276c4f782151496137c190884f0f164fb452340eb807e040a074c00701d600fc007885101d103ae003809d04c2290a074c1090376) (q (ReplayFast.packedGroup 6 0xe9402f4025877e017a010c3c500bd007e1e7805e803301ac02f401789ae017a009c3c100bd0046267805e801f128400b400d8016044a004c0b313f1000600080190012003c00691550b750036008869700260224006830c8027003c02f8009018a1b7401c80c5003219d40068009001e1b7427e8e2100224434186807300be004c5458507061e007c348805f29ba0dd45cb8691021600d200fc691001a002436e8e2100224434186807315160c3c91d837513a5004e02e802700060444015400f8b7200340048003022e006402e800f036d00460068009002216e4013801300050046004867500321b7434b93df00220eec025801f1c420b243d685ba803f0044309801927be0eec251800d0012074c00f869700e2017c48986750dba16ec04294dd081e04648c2806701aa00cc20340118dba00f401d800d0cea002401080250422005c02f80c50082388400894dd081e00b40e883fb05a20b3c30f842d00621322008c00d001200640084041801200f400c802100be18442dd802d8dba00b201ec021004a0314282402b9b9a00aa01dc021004a005c02f80c50a0a003400480190076004602e80030102003c008403b8dba19d427e8611005b53741fd83c6804b19d407c402180321b7468580210faa1494a4c84ef06fe01ea010c0191a1602449ef80090cea1b74411932306a2109c00f85bb29ba4614055400d8ce60004005801900761a4401e805d0006175401694fd001a01041c59474801b002c001800d0a02244c2f283510042009406380a10bda4dec32389ac805b002c022803d000600ec91d81bb008e184430980d7014200b2023c045001600f400c85bb00161794243800d0179011606285e50dba1a5c00a80e2808302640a18050807b16e400585e50032031436e8697002a1b3467e8941024e08ec09790ef0a0900ee00580c50dba009c2dc805f007301e40138b61149e30ac27394dd138500d6253840712f230e44c9402b81de00ac04c402d802a250404a40218cea53f448980ca801b01a4013800d0005004e08b923a800300843358217004216e402f802d0002005c33585b300321b7434b815f14d600d404987db0072032401d84c9028e052c00983971c3a014c1ce804f1a7e2064311842d0091004e2d981d10066031400c85911b7a1304898857d03ae02c44ef89dd13a2276c24d85810b06133c009403b807600842d985b90cd60064049805f005a1a5c36e87db0072128c01e852913fd00f601085b90cd60064049802d0dba1f6c25b8131007700842dc866b0032024c01685b30d2e1b743ed8039019200d4535815f27be03140a692fb0d2e029401d4031893212d405484c1016200c201dc1d100be04d44d38d0d0776132405480af093200c201cc08d27a100d60168101004100b600d8020800300842dc80210d82000433580190dba1a5ca4c802d01f1000633586970002120a019c0bf0e4500c64f089db0fe22772016c08d1c4d00ae0e291810ef21dcc38d923d055608d2010c0190dba0084a2495030a990086010800b00320174010800705ee3f2c001802d005600be2ea8026805b0774036831f01d10086013801900ba155c36e8673004201640c68040804319cc00c805d0dba0084043806303ba19a40169327056900b633983730a4a005a010c01900ba155c01085e3037a00b407f806d1872152c07380e50bda09fc8fd804508b6437a016c01900ba1b7433493110ef21dcc386877f226a0c3c4a3935e8043006402e86dd0042014404c80f5005e0ca417b800701de4c443bc87730df61dfc0df885300060c3c0168673128e152a017c01915c90086010800b0b6a017c0628019070a00bc02e80270aae00c4070809f03062aec06681210cd207b48138231050e0a0436a85f11e1100c601085b500be009c25580170042002c05c402f8042002c2da805f018a009c01881bd005e0332018c021001616d402f8027018a0384017c4ab27be029c00b40218006176c0108117038600ae00380590072148c01d40218006176c00c805d25a6000c0158afb004100ae00185db003201742a8856d0df6445402c4021a30201b200cc0210dba17f400c85a7005617942d686230ec603142d793bd01e6030c0018269005e48ec0dd8122805707442d681170b5a16bc010805f072e04347e240198b5e17f436e949927be00642d385ad000600842e380170d26017c13f830f04d21c5c2048109022e44141c380308033017c01080c5003200ac04880c301a2125c6ef80170b5a169c07e80270206000c1cd84711a9d00862e3803504da00cc13487630b5a00f415080150b4e00844a088f701be118421b8b19004d00f62d685a70042045c91d8026806b00cc2f185c704d217f436e862308fe12342d685a70e32000c01386910baa154c01a824d022e48b201ac5e30dba17f42d382690c4616bc35c8035112e23da01ac5e30dba17f42d682690c4611fc2e3848d0e32009c2d38003006616bc196891305ee00d405d8077048e010418f8086806b178c36e85fd0b5a244c2e3832d05ee09dc134862308fe123438c85a7006600540e880771c9e0102019c5e30b8e09a42fe86dd0d2e022c2d385ad0006082c019834b0c4623dc218842500920cb413b827305ee009c2d284df212e005402040338116171c3b1826d01e21052018d0d501d90046349838906b1) (ReplayFast.packedGroup 5 0x293a003c02f003a17bc002805d03a2001a00ec5ef000a000c020840712f600bc3a289c2800b01642f78003003a00140208407005e270c00f8317094d007e7f58e8d068a007c20d879c800b17bc0188057006201640024031803a17bc01f801900b600c40ec8039074600bc00c85ef00c20c5c19781c30091018602585ef16c213240e18017093201540bf403f859a00fa00ec003230a01fc2f994bb29560074a83405b8062161400b8eac80630164001857f0bda005c7748edf27a2433473f40058afe00c4001942514aa04a400240598bde016402d800f00c1001e00c8aa7002e06f47a980071d4101860178b6100bb154402a94c480b700bc2f7805900b601242a881c323021de437d805d0add016e18783a880b30c3c02bc03f07522822029c4af13c100c600c80308047199434782a900ae15440258023063638fc0298cc48047015c011807d0bde00fa011c05900ae17bc02585510d1e008c16387e900ba0df401f40238aa207740ef800f00aa016c24e849f0552017c0e382d90eba067c15c8773247a444c011405fa9224a7a02ec00f00a9016695d80578bde015c0ee81a5005e012202bc057005e011202bc04b06360aa4332868f1c7e447c662858100a7049472e8507068a1e748db8499098d001e056800680730b4c00340038006001a012c039000d008602a8922800b00148479091004a422a002c005211a004c8444005800a008484340518002002200dc01b1265013e00d8e8a809b006c4e5400385e2000a025c66d0005012600d8ba2808f006c5d4404580362852021c01b1325010600d8994807f006c50c403d80362e8201dc01b159500e600d82f4806f006c50b4035803629e2019c01b174d008e00d89fa802b006c59140098006002452585b314a600cc20386e30b72537400880148013002451a802f006a294a004c0030b66000c0078a530066101c0048489004616b441680431a1602aa004c0030dca0e0c00440358bb60e2c3174033800616e402a8017287e2832018c0171da100be2d980028037006c001402d8b5a000a013c055018100564fc805514f9003e2dc8002801743940a240079126000e000800b000e041c001811e801b0ab40b1400b8016000404e868f00061a7439a90eb01ed002e000800b001a041c026400d800200b2005c001020e179400186c30d3a449c15e801502b9000e0018105001a000e005802f0005002e00585b5006600c401b80270bb2021c3ba8841001e169c02e400f8bde15fc00792dd1ac2141c08d88c7019d00c601a8031010d00d601985b5007e00c40668a830e0900ce00080a300631764013402d810e02d468b80a28057))) (q (ReplayFast.packedGroup 4 0xc585866903ba013c15a402380320004017801f001a271c005c02300150066006801922b61f1489d82b921d618dc256802900060092014c02f157900660028665005e003442086c9062e00640018e528033007c00c80258046129a00cc4a70017002c0078018803f0034028802f003d006e011801900150036006800f00b9003600d840700020024012800f000a19942a88055002e12cc3e487c30df61c3485e856f0b12162c0e3802b25ae0034364401b8002002400286650d1e000c6488841003500960078055004a3e8400286690aa21fdc4208589074639c40258499199a130a012c0550aa2000400481c300bd008e0078016803f011468b8a04802b012c6628d2b024a494a003c02d000e001400a8a4d187a001401e8b5f06360aa495a85bf0f0e1c0c3fe81f90f161d1c88f4015804a04fc0038005002a00dc154831b1c7e331488f8345140e1e743c481e6802b007c0028007002a17540238133000d0056099821d000a1af41548afb03861de43b986fb217a48f418e856d009a00542aa875f2a1a444a00fc005000e007c099803515f61de437d800f00aa252a00fc03713be07140144007800a001c00ec02d1609001e002802d13e62afc18f8b0c800b003c01785ef004600144fa805d160d001600780050bde1a3c017800700a6) (q (ReplayFast.packedGroup 3 0x6c0168a4c800f003400580030002004c89d80150ee6008485e8007240900560058005227639c43b98499217a1dfc01680151881004601689c0801b0064001800d000a00444dd4019801a00140058001002600b49338c408027001400e4011802200b40ea8c28801b002c0168001001a000c004c027000a002493389f2801b015408e80c11e92005c203400b801600340078026801b0014016803680170014016803c800b00bc005801f0032003489d87790ef61c3439080010066001400781dd0cd2004a005c019003e0034017803b0006002c02140138b16163c31984ad002612c200cc01f001a00bc00080190046) (ReplayFast.packedGroup 1 0x3c017800b000a001c0008003005a0022003c005001a0e5c08e8055004e101c00b8f7c800b001c0028011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36101 : (runProg 6 (evenMask 217) (s36101,get4 s36101 0) p36101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h78 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s36101 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,Z7490,(R u1 Z4 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5107 u84 84) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,Z5745,Z1919,Z1919⟩,⟨(R u120 Z2858 120),(R Z6552 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z194,(R Z4168 u84 84),(R (R Z7750 u28 28) u108 108),Z194⟩,⟨Z1183,Z5252,Z1183,Z1183⟩,⟨(R u120 Z2062 120),Z6000,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6747 u10 10),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4456 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1464,(R Z5490 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2382 126),Z6202,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),Z4805,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5601,Z1706,Z1706⟩,⟨Z2626,Z6390,Z2626,Z2626⟩,⟨Z3574,(R Z7158 u10 10),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7539,(R u65 Z25 65)⟩,⟨Z1079,(R Z5130 u84 84),Z1079,Z1079⟩,⟨Z1951,Z5831,Z1951,Z1951⟩,⟨(R u120 Z2924 120),Z6604,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z289,Z4248,Z7818,Z289⟩,⟨(R u120 Z1224 120),(R Z5294 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6050,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3197 126),(R Z6802 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4540 u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1566,(R Z5515 u93 93),Z1566,Z1566⟩,⟨Z2437,(R Z6254 u28 28),Z2437,Z2437⟩,⟨Z3385,(R Z7037 u10 10),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),(R Z4845 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u106 106),Z5638,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2649 116),Z6432,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3618,Z7307,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7601 u108 108),(R u1 Z45 1)⟩,⟨Z1116,(R Z5171 u84 84),Z1116,Z1116⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4371 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R (R Z5427 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2235 107),Z6092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3229,(R Z6835 u108 108),Z3229,Z3229⟩⟩,⟨⟨Z555,(R Z4660 u117 117),Z555,Z555⟩,⟨Z1606,(R Z5537 u93 93),Z1606,Z1606⟩,⟨Z2482,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2482,Z2482⟩,⟨Z3456,(R (R (R Z7074 u10 10) u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z878 26),Z4889,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1820,Z5680,Z1820,Z1820⟩,⟨Z2729,Z6472,Z2729,Z2729⟩,⟨Z3696,(R (R Z7399 u16 16) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R Z7701 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6723,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R (R Z4407 u93 93) u117 117),Z334,Z334⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨Z2295,(R Z6152 u10 10),Z2295,Z2295⟩,⟨(R u126 Z3294 126),Z6866,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4720 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1659,(R (R Z5573 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7107 u10 10),Z3524,Z3524⟩⟩,⟨⟨Z935,(R (R Z5069 u84 84) u117 117),Z935,Z935⟩,⟨(R u116 Z1860 116),(R Z5703 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6514,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3760,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3820,(R Z7497 u108 108),(R u1 Z12 1)⟩,⟨Z1032,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1032,Z1032⟩,⟨(R Z1923 u117 117),Z5752,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2869,(R Z6560 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),Z7771,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1196,Z5261,Z1196,Z1196⟩,⟨(R u120 Z2070 120),Z6008,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u116 Z3115 116),Z6768,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4470,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z5497,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2403,Z6214,Z2403,Z2403⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4820 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u42 Z1726 42),Z5607,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2634 u52 52),Z6404,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3591,Z7182,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7548 u108 108),(R u65 Z29 65)⟩,⟨Z1088,(R Z5136 u84 84),Z1088,Z1088⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z6614 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4316 u93 93),Z7824,Z296⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5301,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),Z6811,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4626,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1585,(R Z5520 u93 93),Z1585,Z1585⟩,⟨Z2441,Z6264,Z2441,Z2441⟩,⟨Z3422,(R Z7041 u10 10),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4854,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5643 u117 117),Z1788,Z1788⟩,⟨(R u116 Z2694 116),Z6440,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7613,(R u65 Z65 65)⟩,⟨Z1124,(R Z5176 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1987 7),(R Z5864 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6670,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4378 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1368,Z5435,Z1368,Z1368⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6108 u10 10),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R Z3233 u64 64),(R Z6842 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z575,Z4674,Z575,Z575⟩,⟨Z1633,(R Z5559 u93 93),Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6320 u16 16) u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3498,(R (R (R (R Z7078 u10 10) u16 16) u80 80) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z887,Z4896,Z887,Z887⟩,⟨Z1827,Z5686,Z1827,Z1827⟩,⟨Z2740,Z6484,Z2740,Z2740⟩,⟨Z3712,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z160,(R Z4123 u84 84),(R Z7714 u108 108),Z160⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z6733 u10 10) u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,Z5459,Z1392,Z1392⟩,⟨(R Z2318 u46 46),(R Z6168 u10 10),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6878 u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z625,(R (R Z4754 u84 84) u93 93),Z625,Z625⟩,⟨(R u1 Z1674 1),(R Z5579 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2579,(R Z6362 u28 28),Z2579,Z2579⟩,⟨Z3545,(R Z7123 u10 10),Z3545,Z3545⟩⟩,⟨⟨Z943,(R Z5089 u84 84),Z943,Z943⟩,⟨Z1873,Z5726,Z1873,Z1873⟩,⟨(R u126 Z2816 126),Z6522,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3775,(R (R Z7454 u16 16) u80 80),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7514,(R u1 Z16 1)⟩,⟨Z1049,(R Z5119 u84 84),Z1049,Z1049⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6578,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4200 u93 93),(R Z7787 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),Z5267,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2074,Z6020,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6788 u16 16) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z5502,Z1554,Z1554⟩,⟨Z2425,Z6224,Z2425,Z2425⟩,⟨Z3357,(R Z6995 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z4830,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R Z5628 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2640 116),Z6414,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3596,Z7204,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7577,(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R (R Z5144 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,(R Z5843 u117 117),Z1965,Z1965⟩,⟨(R u57 Z2944 57),Z6628,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R Z7845 u108 108),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z5312,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),Z6072,(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z6819 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4641,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1597,(R Z5526 u93 93),Z1597,Z1597⟩,⟨Z2451,(R Z6278 u108 108),Z2451,Z2451⟩,⟨Z3428,(R Z7054 u10 10),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),Z4878,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1793 107),(R Z5649 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2700 116),Z6452,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3649,Z7335,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R Z7633 u28 28),(R u65 Z69 65)⟩,⟨Z1128,(R Z5181 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z5899,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4394 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5441,Z1373,Z1373⟩,⟨(R u42 Z2254 42),(R Z6118 u10 10),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3258,(R Z6852 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4691,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1641,(R Z5564 u93 93),Z1641,Z1641⟩,⟨(R u57 Z2509 57),(R (R Z6330 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7088 u10 10),Z3505,Z3505⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z5691,Z1836,Z1836⟩,⟨Z2745,(R Z6496 u28 28),Z2745,Z2745⟩,⟨Z3735,(R (R Z7427 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4136 u84 84) u93 93),(R Z7735 u28 28),Z164⟩,⟨(R u71 Z1167 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨(R u121 Z3055 121),(R Z6737 u10 10),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4424,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,Z5481,Z1430,Z1430⟩,⟨Z2334,Z6178,Z2334,Z2334⟩,⟨Z3318,(R Z6895 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4766 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),(R Z5586 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u58 58),Z6370,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3551,(R (R Z7132 u10 10) u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z966 u84 84),(R Z5096 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨Z2837,(R Z6534 u28 28),Z2837,Z2837⟩,⟨Z3782,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z7522 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5123 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6588 u108 108),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4224,Z7802,(R u14 Z267 14)⟩,⟨(R u120 Z1212 120),(R Z5288 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,(R (R Z6042 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4508,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1558,(R Z5509 u93 93),Z1558,Z1558⟩,⟨(R u107 Z2432 107),Z6238,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3375,(R Z7012 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z811,Z4838,Z811,Z811⟩,⟨(R Z1760 u106 106),Z5633,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2645 116),Z6424,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3613,(R (R Z7295 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7588 u28 28),(R u1 Z38 1)⟩,⟨Z1105,(R Z5166 u84 84),Z1105,Z1105⟩,⟨Z1973,(R Z5849 u117 117),Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6638 u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z4362,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z5423 u93 93),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),Z6080,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),Z6828,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4648,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1602 u93 93),(R Z5531 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3451,(R (R (R Z7069 u10 10) u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z859,Z4883,Z859,Z859⟩,⟨(R u107 Z1808 107),Z5658,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6462,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3675,Z7340,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R Z7669 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z5958 u10 10),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6692 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4403 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨(R u42 Z2258 42),(R Z6134 u10 10),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3263,Z6862,Z3263,Z3263⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4704,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5568 u93 93) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2525 57),(R (R Z6338 u16 16) u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3517,(R (R Z7097 u10 10) u28 28),Z3517,Z3517⟩⟩,⟨⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨Z1851,Z5696,Z1851,Z1851⟩,⟨(R u62 Z2781 62),Z6506,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3741,(R (R Z7439 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z189,(R Z4148 u84 84),(R Z7742 u28 28),Z189⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z5992 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6741 u10 10),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4447,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5486,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2345,Z6192,Z2345,Z2345⟩,⟨Z3323,Z6921,Z3323,Z3323⟩⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),Z4778,(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),Z6380,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3568,(R Z7146 u10 10),Z3568,Z3568⟩⟩,⟨⟨Z971,(R Z5101 u84 84),Z971,Z971⟩,⟨Z1897,(R Z5739 u117 117),Z1897,Z1897⟩,⟨(R Z2849 u56 56),(R Z6544 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3787,(R (R Z7471 u16 16) u80 80),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7491 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5108 u84 84) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z5746,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2859 120),(R (R Z6554 u28 28) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4170 u84 84),(R Z7754 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R Z5254 u117 117),Z1187,Z1187⟩,⟨(R u120 Z2064 120),Z6002,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4462,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),Z5492,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2388 126),Z6208,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4813 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨Z2631,Z6392,Z2631,Z2631⟩,⟨Z3575,(R (R Z7173 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7542 u108 108),(R u65 Z26 65)⟩,⟨Z1082,(R Z5131 u84 84),Z1082,Z1082⟩,⟨Z1952,(R Z5833 u117 117),Z1952,Z1952⟩,⟨(R u120 Z2928 120),Z6606,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z292,Z4252,Z7820,Z292⟩,⟨(R u120 Z1228 120),Z5296,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6052,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4546,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1574,(R Z5516 u93 93),Z1574,Z1574⟩,⟨(R u107 Z2438 107),(R Z6256 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3386,(R (R (R Z7038 u10 10) u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),Z4847,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1765,(R Z5639 u117 117),Z1765,Z1765⟩,⟨Z2658,(R Z6434 u108 108),Z2658,Z2658⟩,⟨Z3619,Z7308,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7605,(R u65 Z62 65)⟩,⟨Z1119,(R Z5172 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z6658 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4372 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5429 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6098,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3230,(R Z6839 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z569 u10 10) u16 16) u28 28),Z4666,(R (R (R Z569 u10 10) u16 16) u28 28),(R (R (R Z569 u10 10) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5538 u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2488,Z2488⟩,⟨Z3458,(R (R (R Z7075 u10 10) u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z879 26),(R Z4890 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨Z2731,Z6476,Z2731,Z2731⟩,⟨Z3707,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,Z7705,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5214,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z5970 u16 16) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,⟨Z2310,(R (R Z6154 u10 10) u108 108),Z2310,Z2310⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6868,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4730,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1663 1),(R Z5575 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R Z7111 u10 10),Z3525,Z3525⟩⟩,⟨⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨(R u116 Z1863 116),(R Z5704 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6516,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3762,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7502 u28 28),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z5113 u84 84) u93 93),Z1044,Z1044⟩,⟨Z1924,Z5817,Z1924,Z1924⟩,⟨(R Z2877 u117 117),(R Z6566 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4184 u84 84),(R Z7772 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,Z5262,Z1199,Z1199⟩,⟨Z2071,Z6010,Z2071,Z2071⟩,⟨(R Z3120 u108 108),(R (R (R Z6783 u16 16) u28 28) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5498,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6216,Z2404,Z2404⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R Z4821 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u42 Z1729 42),Z5625,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2635 u52 52),Z6406,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3593,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z7557 u108 108),(R u65 Z30 65)⟩,⟨Z1089,(R Z5137 u84 84),Z1089,Z1089⟩,⟨Z1959,(R Z5839 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4320,(R Z7829 u108 108),(R Z297 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5302,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6062 u28 28),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6813,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4630,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1586,(R Z5521 u93 93),Z1586,Z1586⟩,⟨Z2443,Z6268,Z2443,Z2443⟩,⟨Z3424,(R Z7044 u10 10),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u43 43),Z5645,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2695 116),Z6446,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,Z7326,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3918 u93 93),(R Z7614 u108 108),(R u65 Z66 65)⟩,⟨Z1125,(R Z5177 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1990 7),(R Z5865 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4390 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R (R Z6110 u10 10) u16 16) u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6843 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z580,(R Z4680 u117 117),Z580,Z580⟩,⟨Z1634,(R Z5560 u93 93),Z1634,Z1634⟩,⟨(R Z2504 u80 80),(R (R Z6324 u16 16) u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3500,(R Z7082 u10 10),Z3500,Z3500⟩⟩,⟨⟨Z897,Z4897,Z897,Z897⟩,⟨Z1829,Z5687,Z1829,Z1829⟩,⟨Z2741,Z6490,Z2741,Z2741⟩,⟨Z3713,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R Z4124 u84 84),Z7715,Z161⟩,⟨(R u71 Z1161 71),Z5221,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u121 Z3045 121),(R Z6734 u10 10),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4419 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1393,(R Z5460 u117 117),Z1393,Z1393⟩,⟨(R Z2319 u46 46),Z6172,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6880 u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4761 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),(R Z5580 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6364 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3546,(R (R Z7124 u10 10) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z958,(R Z5090 u84 84),Z958,Z958⟩,⟨Z1876,Z5727,Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z6524,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7515,(R u1 Z17 1)⟩,⟨Z1050,(R Z5120 u84 84),Z1050,Z1050⟩,⟨Z1930,Z5822,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6580,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z247,Z4204,Z7797,Z247⟩,⟨(R Z1207 u56 56),Z5285,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2075 120),Z6026,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1555,(R Z5504 u117 117),Z1555,Z1555⟩,⟨(R Z2427 u43 43),Z6232,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3359,(R Z6996 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z4832,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z5630,Z1750,Z1750⟩,⟨(R u116 Z2642 116),Z6416,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3608,Z7232,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),(R Z5146 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4344,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R Z5418 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),Z6074,(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2162 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6821,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z525,Z4642,Z525,Z525⟩,⟨Z1598,(R Z5527 u93 93),Z1598,Z1598⟩,⟨Z2454,Z6284,Z2454,Z2454⟩,⟨Z3433,(R Z7055 u10 10),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z853 65),(R Z4879 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1796 107),Z5652,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6454 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3651,Z7336,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u93 93),Z7636,(R u65 Z70 65)⟩,⟨Z1129,(R Z5182 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5923,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6686,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4396 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5442,Z1375,Z1375⟩,⟨(R u42 Z2255 42),(R Z6124 u10 10),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3259,Z6856,Z3259,Z3259⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4696 u117 117),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1643,(R Z5565 u93 93),Z1643,Z1643⟩,⟨(R u57 Z2512 57),(R (R Z6332 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R (R Z7091 u10 10) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z913 u84 84),(R Z5060 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,Z5692,Z1845,Z1845⟩,⟨Z2772,Z6498,Z2772,Z2772⟩,⟨Z3737,(R (R (R Z7430 u16 16) u80 80) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z166,(R Z4138 u84 84),(R Z7736 u28 28),Z166⟩,⟨(R u71 Z1169 71),(R Z5233 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2045,Z5986,Z2045,Z2045⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6738 u10 10) u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4440,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1439,Z5482,Z1439,Z1439⟩,⟨Z2336,Z6180,Z2336,Z2336⟩,⟨Z3319,(R Z6896 u10 10),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),Z4772,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5587,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6374,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3563,(R Z7138 u10 10),Z3563,Z3563⟩⟩,⟨⟨(R Z967 u84 84),(R Z5097 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨Z2839,(R Z6536 u28 28),Z2839,Z2839⟩,⟨Z3783,(R (R Z7468 u16 16) u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7524 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5125 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1940,Z5827,Z1940,Z1940⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6592,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z270,Z4228,Z7803,Z270⟩,⟨(R u120 Z1217 120),Z5290,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6044 u16 16) u80 80),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u62 Z3181 62),Z6798,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4510,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1560,(R Z5510 u93 93),Z1560,Z1560⟩,⟨(R u107 Z2433 107),Z6244,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),Z4841,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5634 u117 117),Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z6426,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3614,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7591 u28 28),(R u1 Z39 1)⟩,⟨Z1108,(R Z5167 u84 84),Z1108,Z1108⟩,⟨Z1974,Z5852,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4364,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5424 u93 93),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u107 Z2232 107),Z6082,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3210 126),(R Z6829 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4650,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1603 u93 93),(R Z5534 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R (R (R Z7070 u10 10) u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z864,(R Z4885 u117 117),Z864,Z864⟩,⟨Z1814,(R Z5659 u117 117),Z1814,Z1814⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6464,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3677,Z7346,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5189 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z5960 u10 10),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6698 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4404 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,Z5448,Z1381,Z1381⟩,⟨Z2259,(R Z6138 u10 10),Z2259,Z2259⟩,⟨(R u126 Z3291 126),Z6863,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R Z1656 u80 80),(R Z5570 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7098 u10 10),Z3519,Z3519⟩⟩,⟨⟨Z919,(R Z5066 u84 84),Z919,Z919⟩,⟨(R u116 Z1854 116),Z5697,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2789 62),Z6508,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3754,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4160 u84 84),(R Z7743 u28 28),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z5994,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6742 u10 10),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4450,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5487,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2346,(R Z6194 u28 28),Z2346,Z2346⟩,⟨Z3325,Z6926,Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R Z4780 u117 117),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5593,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z6382,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3569,(R Z7147 u10 10),Z3569,Z3569⟩⟩,⟨⟨Z973,(R (R Z5102 u84 84) u93 93),Z973,Z973⟩,⟨Z1898,Z5741,Z1898,Z1898⟩,⟨(R Z2850 u56 56),(R Z6546 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3789,(R (R Z7473 u16 16) u80 80),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7493,(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5109 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5748 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2860 120),(R (R Z6556 u28 28) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4171 u84 84),(R Z7762 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z2067,Z6004,Z2067,Z2067⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6753,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4464,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z5494,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6210,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R Z4814 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u42 Z1723 42),(R Z5604 u117 117),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2632,Z6400,Z2632,Z2632⟩,⟨Z3579,Z7174,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7546,(R u65 Z27 65)⟩,⟨Z1083,(R Z5132 u84 84),Z1083,Z1083⟩,⟨Z1954,(R Z5834 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2938 57),Z6610,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4313 u93 93),Z7822,(R Z294 u78 78)⟩,⟨(R Z1229 u84 84),Z5298,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6054,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3199 126),Z6809,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨Z1579,(R (R Z5517 u93 93) u117 117),Z1579,Z1579⟩,⟨(R u107 Z2439 107),Z6260,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3388,(R Z7039 u10 10),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z830 1),Z4848,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1768,Z5641,Z1768,Z1768⟩,⟨Z2665,(R Z6436 u108 108),Z2665,Z2665⟩,⟨Z3620,Z7309,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7607,(R u65 Z63 65)⟩,⟨Z1121,(R Z5173 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5859 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6660 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4373 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5430 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6100,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3231,(R Z6840 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),Z4668,(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5540 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R (R Z6316 u16 16) u80 80),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3489,(R (R (R Z7076 u10 10) u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u26 Z882 26),Z4892,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1823,(R Z5683 u117 117),Z1823,Z1823⟩,⟨Z2735,(R Z6478 u108 108),Z2735,Z2735⟩,⟨Z3708,(R (R Z7403 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,(R Z7708 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R (R Z5972 u16 16) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z6727 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4414 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨Z2313,(R (R Z6156 u10 10) u108 108),Z2313,Z2313⟩,⟨(R u126 Z3302 126),(R Z6870 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4732,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1666 1),(R Z5576 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6358,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3530,(R Z7112 u10 10),Z3530,Z3530⟩⟩,⟨⟨Z940,(R Z5072 u84 84),Z940,Z940⟩,⟨(R Z1866 u108 108),Z5707,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6518 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3763,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7511,(R u1 Z14 1)⟩,⟨Z1046,(R (R Z5114 u84 84) u93 93),Z1046,Z1046⟩,⟨Z1925,Z5818,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6572,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4187 u84 84),Z7777,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R Z5264 u117 117),Z1203,Z1203⟩,⟨(R u120 Z2072 120),Z6012,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3124,(R (R Z6784 u16 16) u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5499 u117 117),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2409,(R Z6218 u108 108),Z2409,Z2409⟩,⟨Z3353,(R Z6993 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4822 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,Z5626,Z1735,Z1735⟩,⟨(R Z2637 u52 52),Z6408,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3594,(R (R Z7195 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7568 u28 28),(R u65 Z31 65)⟩,⟨Z1092,(R Z5140 u84 84),Z1092,Z1092⟩,⟨Z1961,Z5841,Z1961,Z1961⟩,⟨(R u57 Z2942 57),Z6620,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,Z7831,(R Z298 u78 78)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5305,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),Z6068,(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u10 10) 42) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),(R Z6814 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4632,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1588,(R Z5524 u93 93),Z1588,Z1588⟩,⟨(R u107 Z2444 107),Z6270,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3425,(R (R Z7049 u10 10) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),Z4876,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u43 43),Z5646,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6448,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3645,Z7332,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u84 84),(R Z7623 u108 108),(R u65 Z67 65)⟩,⟨Z1126,(R Z5178 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z5868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z6674 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨(R u107 Z2241 107),(R (R (R Z6112 u10 10) u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3235 u64 64),(R (R Z6844 u28 28) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z586,Z4686,Z586,Z586⟩,⟨Z1637,(R Z5561 u93 93),Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6326 u16 16) u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3501,(R Z7083 u10 10),Z3501,Z3501⟩⟩,⟨⟨Z909,(R Z4899 u117 117),Z909,Z909⟩,⟨Z1831,Z5688,Z1831,Z1831⟩,⟨Z2743,Z6492,Z2743,Z2743⟩,⟨Z3715,(R (R Z7416 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z162,(R Z4130 u84 84),Z7717,Z162⟩,⟨(R u71 Z1163 71),(R Z5227 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6735 u10 10),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4420 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1426,Z5462,Z1426,Z1426⟩,⟨(R Z2320 u46 46),(R (R Z6174 u16 16) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3306 126),(R (R (R Z6886 u10 10) u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4762 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1678 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6366,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3547,(R (R Z7129 u10 10) u28 28),Z3547,Z3547⟩⟩,⟨⟨Z961,(R Z5094 u84 84),Z961,Z961⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨Z2825,Z6530,Z2825,Z2825⟩,⟨Z3778,(R (R Z7458 u16 16) u80 80),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7517,(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),(R Z5121 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨(R u120 Z2914 120),Z6584,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z259,Z4206,Z7798,Z259⟩,⟨(R Z1208 u56 56),Z5286,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2076 120),Z6028,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6793,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4498 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,(R Z5505 u117 117),Z1556,Z1556⟩,⟨(R u107 Z2428 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3372,(R (R Z6997 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R Z4834 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5631,Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z6418,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3609,(R Z7283 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7581,Z35⟩,⟨(R Z1102 u30 30),(R Z5147 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1971,Z5846,Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4347,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5419 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),Z6076,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),Z6822,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4644,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1600 u93 93),(R (R Z5528 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2459,Z6292,Z2459,Z2459⟩,⟨Z3439,(R Z7057 u10 10),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z854 65),Z4881,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1799 107),Z5655,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3663,Z7337,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u93 93),Z7660,(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6688,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4399 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨(R u42 Z2256 42),(R Z6126 u10 10),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩,⟨⟨(R Z596 u108 108),Z4701,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1653 u80 80),(R Z5566 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2516 57),(R (R (R Z6334 u16 16) u80 80) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3509,(R Z7094 u10 10),Z3509,Z3509⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5061 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2777 62),Z6500,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3738,(R (R Z7436 u16 16) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z185,(R Z4139 u84 84),(R (R Z7737 u28 28) u108 108),Z185⟩,⟨(R u71 Z1171 71),(R Z5234 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z5988,Z2052,Z2052⟩,⟨(R u121 Z3057 121),(R Z6739 u10 10),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4443,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5483,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2342,Z6188,Z2342,Z2342⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),Z4776,(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z6376,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3564,(R (R Z7141 u10 10) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5098 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5734 u117 117),Z1894,Z1894⟩,⟨Z2842,(R Z6538 u28 28),Z2842,Z2842⟩,⟨Z3784,(R (R Z7469 u16 16) u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7526 u28 28),(R u65 Z22 65)⟩,⟨Z1076,(R Z5126 u84 84),Z1076,Z1076⟩,⟨Z1943,(R Z5828 u117 117),Z1943,Z1943⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6600,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z285,Z4230,(R Z7808 u108 108),Z285⟩,⟨Z1222,Z5291,Z1222,Z1222⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6046,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6799,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4512,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1562,(R Z5513 u93 93),Z1562,Z1562⟩,⟨(R u107 Z2434 107),Z6246,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3382,(R Z7018 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),Z4842,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),Z5636,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2647 116),Z6428,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3615,(R (R Z7300 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7592 u28 28),(R u1 Z41 1)⟩,⟨Z1110,(R (R Z5168 u84 84) u117 117),Z1110,Z1110⟩,⟨Z1975,(R Z5853 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6644,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4368,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5425 u93 93),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),Z6084,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z6831,Z3211,Z3211⟩⟩,⟨⟨Z540,Z4654,Z540,Z540⟩,⟨Z1604,(R Z5535 u93 93),Z1604,Z1604⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6304 u16 16) u80 80),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3454,(R (R (R (R Z7072 u10 10) u16 16) u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u26 Z875 26),Z4887,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨Z2722,Z6468,Z2722,Z2722⟩,⟨Z3689,Z7347,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5192 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5962,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,(R Z6700 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4405 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2260,(R Z6142 u10 10),Z2260,Z2260⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6864,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4716 u117 117),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1657 u80 80),(R Z5571 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2541 121),(R (R Z6348 u16 16) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z7101 u10 10),Z3521,Z3521⟩⟩,⟨⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨(R u116 Z1856 116),Z5700,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2790 62),Z6510,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3756,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4162 u84 84),(R (R Z7744 u28 28) u108 108),(R Z191 u84 84)⟩,⟨Z1177,Z5247,Z1177,Z1177⟩,⟨Z2058,Z5996,Z2058,Z2058⟩,⟨Z3071,(R Z6743 u10 10),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4452,Z387,Z387⟩,⟨Z1459,Z5488,Z1459,Z1459⟩,⟨Z2347,(R Z6196 u28 28),Z2347,Z2347⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5594 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6384,Z2611,Z2611⟩,⟨Z3570,(R (R Z7148 u10 10) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z976,(R (R Z5103 u84 84) u93 93),Z976,Z976⟩,⟨Z1899,Z5742,Z1899,Z1899⟩,⟨(R u120 Z2856 120),(R Z6548 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3801,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,Z7494,(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5110 u84 84) u93 93),Z1023,Z1023⟩,⟨(R Z1922 u117 117),(R Z5749 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2868,(R Z6558 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4176 u84 84) u117 117),Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,Z5260,Z1194,Z1194⟩,⟨(R u120 Z2068 120),Z6006,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u116 Z3106 116),(R Z6760 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4468,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z5495 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3341,Z6953,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4815 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,Z5606,Z1724,Z1724⟩,⟨Z2633,Z6402,Z2633,Z2633⟩,⟨Z3589,Z7176,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7547,(R u65 Z28 65)⟩,⟨Z1086,(R (R Z5134 u84 84) u117 117),Z1086,Z1086⟩,⟨Z1955,Z5837,Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6612,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4315 u93 93),(R Z7823 u108 108),(R Z295 u78 78)⟩,⟨Z1235,(R Z5299 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6810,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z514,Z4624,Z514,Z514⟩,⟨Z1584,(R Z5519 u93 93),Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z6262,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3390,(R Z7040 u10 10),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),Z4852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),Z5642,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6438,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7608 u108 108),(R u65 Z64 65)⟩,⟨Z1123,(R (R Z5174 u84 84) u117 117),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z5862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6664,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4374 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z5432,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6102 u10 10),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3232 u64 64),(R Z6841 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z574,Z4672,Z574,Z574⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5541 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z6318 u16 16) u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3495,(R (R (R Z7077 u10 10) u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z884 26),Z4893,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨Z2738,(R Z6480 u108 108),Z2738,Z2738⟩,⟨Z3710,(R (R Z7404 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4048,Z7712,Z141⟩,⟨(R u7 Z1149 7),(R Z5218 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z5974,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z6732 u10 10),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4415 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R Z2316 u46 46),(R Z6158 u10 10),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3303 126),(R Z6874 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z615,(R Z4751 u84 84),Z615,Z615⟩,⟨(R u1 Z1672 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6360,Z2560,Z2560⟩,⟨Z3531,(R (R Z7114 u10 10) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z942,(R (R Z5088 u84 84) u93 93),Z942,Z942⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z6520 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3764,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7512 u28 28),(R u1 Z15 1)⟩,⟨Z1047,(R Z5115 u84 84),Z1047,Z1047⟩,⟨Z1927,(R Z5819 u117 117),Z1927,Z1927⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6576,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,(R Z7778 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),Z5266,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2073 120),(R Z6014 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6786 u16 16) u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4488,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2411,Z6222,Z2411,Z2411⟩,⟨Z3355,(R Z6994 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R Z4824 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,Z5627,Z1739,Z1739⟩,⟨(R Z2638 u52 52),(R Z6412 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3595,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7572,(R u65 Z32 65)⟩,⟨Z1095,(R Z5142 u84 84),Z1095,Z1095⟩,⟨Z1963,Z5842,Z1963,Z1963⟩,⟨(R u57 Z2943 57),Z6626,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4340,Z7834,(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),(R Z5308 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 (R Z2160 u10 10) 42) u58 58),Z6070,(R (R u42 (R Z2160 u10 10) 42) u58 58),(R (R u42 (R Z2160 u10 10) 42) u58 58)⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1589,(R Z5525 u93 93),Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z6272,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3427,(R (R (R Z7053 u10 10) u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),Z4877,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),(R Z5648 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6450,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3647,(R Z7333 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R Z7629 u108 108),(R u65 Z68 65)⟩,⟨Z1127,(R (R Z5179 u84 84) u117 117),Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z5871 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6676 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5439 u117 117),Z1372,Z1372⟩,⟨(R u42 Z2253 42),(R Z6114 u10 10),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3257,(R Z6847 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z593 u80 80),Z4688,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1639,(R (R Z5562 u93 93) u117 117),Z1639,Z1639⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6328 u16 16) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3503,(R Z7084 u10 10),Z3503,Z3503⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5058 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R Z5689 u117 117),Z1833,Z1833⟩,⟨Z2744,(R Z6494 u28 28),Z2744,Z2744⟩,⟨Z3733,(R (R (R Z7419 u16 16) u80 80) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4134 u84 84) u93 93),(R Z7733 u28 28),Z163⟩,⟨(R u71 Z1165 71),(R Z5229 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z5982,Z2035,Z2035⟩,⟨(R u121 Z3048 121),(R Z6736 u10 10),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,Z5463,Z1427,Z1427⟩,⟨Z2330,(R (R Z6176 u16 16) u80 80),Z2330,Z2330⟩,⟨Z3317,(R Z6893 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4764 u84 84) u117 117),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6368,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3550,(R (R Z7130 u10 10) u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z964 u84 84),(R Z5095 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨Z2836,Z6532,Z2836,Z2836⟩,⟨Z3780,(R (R Z7461 u16 16) u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R Z7518 u108 108),(R u65 Z19 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5122 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1934,(R Z5824 u117 117),Z1934,Z1934⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6586 u108 108),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4212,(R Z7799 u108 108),(R u14 Z264 14)⟩,⟨Z1210,Z5287,Z1210,Z1210⟩,⟨Z2078,Z6036,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6795,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨Z1557,Z5508,Z1557,Z1557⟩,⟨Z2430,(R (R Z6236 u16 16) u80 80),Z2430,Z2430⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨(R Z754 u80 80),Z4836,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1759 u106 106),Z5632,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2644 116),Z6420,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3610,(R (R Z7294 u16 16) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R Z7584 u108 108),(R u1 Z36 1)⟩,⟨Z1103,(R Z5165 u84 84),Z1103,Z1103⟩,⟨Z1972,(R Z5848 u117 117),Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4356 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5420 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z6078,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3208 126),(R Z6825 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4646,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1601 u93 93),(R Z5530 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6294 u16 16) u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3443,(R (R (R Z7068 u10 10) u16 16) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z4882,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z5657,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2706 116),Z6460,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3665,Z7338,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3996 u93 93),(R Z7663 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5185 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5956,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R Z6690 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4402 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1377,Z5446,Z1377,Z1377⟩,⟨(R u42 Z2257 42),(R (R Z6130 u10 10) u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3261,(R Z6859 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4702,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1654,(R Z5567 u93 93),Z1654,Z1654⟩,⟨(R u57 Z2518 57),(R (R (R Z6336 u16 16) u80 80) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z7096 u10 10),Z3512,Z3512⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5062 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),(R Z5694 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2780 62),Z6502,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3739,(R (R Z7437 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4142 u84 84),(R Z7741 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1172 71),Z5241,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z5990 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6740 u10 10),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4446,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5484 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,Z6190,Z2344,Z2344⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z4777,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),Z6378,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3566,(R Z7145 u10 10),Z3566,Z3566⟩⟩,⟨⟨Z969,(R Z5100 u84 84),Z969,Z969⟩,⟨Z1895,Z5737,Z1895,Z1895⟩,⟨(R Z2848 u56 56),(R Z6542 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3786,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7530 u28 28),(R u65 Z23 65)⟩,⟨Z1077,(R Z5127 u84 84),Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z5830,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6602,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z286,(R Z4240 u117 117),(R Z7814 u108 108),Z286⟩,⟨(R u120 Z1223 120),Z5292,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6048,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 Z3195 126),Z6801,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4532,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1563,(R Z5514 u93 93),Z1563,Z1563⟩,⟨Z2435,Z6248,Z2435,Z2435⟩,⟨Z3384,Z7026,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),Z4843,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),Z5637,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2648 116),Z6430,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3616,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨Z1114,(R Z5170 u84 84),Z1114,Z1114⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4370 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z6090,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3228,Z6832,Z3228,Z3228⟩⟩,⟨⟨Z546,(R Z4659 u117 117),Z546,Z546⟩,⟨(R Z1605 u93 93),(R Z5536 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6308 u16 16) u80 80),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3455,(R (R (R Z7073 u10 10) u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z877,Z4888,Z877,Z877⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨Z2723,Z6470,Z2723,Z2723⟩,⟨Z3691,Z7377,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R Z7696 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6708,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4406 u93 93) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,(R Z5450 u117 117),Z1386,Z1386⟩,⟨Z2261,(R Z6150 u10 10),Z2261,Z2261⟩,⟨(R u126 Z3293 126),(R Z6865 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4719 u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1658 u80 80),(R Z5572 u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2542 121),Z6350,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R (R Z7103 u10 10) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z932,(R Z5068 u84 84),Z932,Z932⟩,⟨Z1857,Z5701,Z1857,Z1857⟩,⟨(R u62 Z2792 62),Z6512,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3759,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4166 u84 84),(R Z7749 u28 28),(R Z192 u84 84)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨(R u120 Z2059 120),Z5998,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6744 u10 10) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨(R u126 Z2377 126),Z6200,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,(R (R Z6935 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),Z4802,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5596,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6386 u108 108),Z2613,Z2613⟩,⟨Z3572,(R Z7153 u10 10),Z3572,Z3572⟩⟩,⟨⟨Z982,(R (R Z5104 u84 84) u93 93),Z982,Z982⟩,⟨Z1902,(R Z5743 u117 117),Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z6550 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3803,(R (R (R Z7479 u16 16) u80 80) u108 108),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36101 ok36101)
